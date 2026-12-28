/* Shared QIR runtime for ORC and standalone programs. Wire zero is the low bit. */
#include <complex.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef double complex Z;
typedef void *Handle;
static const double PI = 3.14159265358979323846;
static size_t size, width, slots, draws, available, measured, written, outputs;
#ifdef LLVQM_AOT
static double next_sample(void);
static bool json_output;
#endif
static Z *state;
static size_t *order;
static unsigned char *results, *bits;
/* In a verified terminal batch the QIR calls record their actual wire,
   slot and output mappings. The state remains at the first measurement. */
static bool terminal;
static size_t *wire_masks, *projections;
static const char *boolean(bool x) {return x ? "true" : "false";}

#if defined(LLVQM_CONTROL) || defined(LLVQM_AOT)
/* SplitMix64 as in LLVQM.Control.seeded, including UInt64 wraparound. */
static uint64_t mix64(uint64_t x) {
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

static double seeded_draw(uint64_t key, uint64_t index) {
    uint64_t word = mix64(key + (index + 1) * UINT64_C(0x9e3779b97f4a7c15));
    return (double)(word >> 11) / 9007199254740992.0;
}
#endif

#ifdef LLVQM_OBSERVE
/* Local diagnostic sessions only. Entry probes follow the actual ORC edges. */
static size_t observations;
static const char *separator(void) {return observations++ ? "," : "";}
void llvqm_enter(uint64_t block) {
    printf("%s{\"kind\":\"enter\",\"block\":%zu,\"draws\":%zu}",
           separator(), (size_t)block, draws);
}
#endif

static void fail(const char *s) {
#ifdef LLVQM_AOT
    fprintf(stderr, "qlink: %s\n", s);
#else
    fprintf(stderr, "qJIT: %s\n", s);
#endif
    exit(2);
}
#ifdef LLVQM_CONTROL
static double next_draw(void);
static void trace_draw(double sample, double p1, bool bit);
#else
static void need_draws(size_t need) {
    fprintf(stderr, "qJIT: need at least %zu draws on this path, got %zu\n", need, available);
    exit(2);
}
#endif
static size_t mask(Handle q) {
    if ((uintptr_t)q >= width) fail("invalid wire");
    return (size_t)1 << (uintptr_t)q;
}
static size_t slot(Handle r) {
    if ((uintptr_t)r >= slots) fail("invalid measurement");
    return (uintptr_t)r;
}
void __quantum__rt__initialize(Handle unused) {
    (void)unused;
#if !defined(LLVQM_CONTROL) && !defined(LLVQM_AOT)
    if (!terminal && scanf("%zu", &available) != 1) fail("missing draw count");
#endif
    draws = measured = written = outputs = 0;
    memset(state, 0, size * sizeof(Z));
    memset(results, 0, slots);
    state[0] = 1;
#ifdef LLVQM_OBSERVE
    observations = 0;
    printf("{\"events\":[");
#endif
}
static void matrix(Handle q, size_t ctrl, Z a, Z b, Z c, Z d) {
    const size_t bit = mask(q);
    for (size_t i = 0; i < size; i++) {
        if ((i & ctrl) != ctrl || (i & bit)) continue;
        Z lo = state[i], hi = state[i|bit];
        state[i] = a*lo + b*hi;
        state[i|bit] = c*lo + d*hi;
    }
}
static void swap(Handle x, Handle y, size_t ctrl) {
    const size_t a = mask(x), b = mask(y);
    for (size_t i=0; i<size; ++i) {
        if ((i & ctrl) != ctrl || !(i & a) || (i & b)) continue;
        size_t j = i ^ a ^ b;
        Z tmp = state[i]; state[i] = state[j]; state[j] = tmp;
    }
}
#define G(name) __quantum__qis__##name##__body
#define PAIR(name,cname,...) \
    void G(name)(Handle q) {matrix(q,0,__VA_ARGS__);} \
    void G(cname)(Handle w,Handle q) {matrix(q,mask(w),__VA_ARGS__);}
#define ROT(name,cname,...) \
    void G(name)(double t,Handle q) {matrix(q,0,__VA_ARGS__);} \
    void G(cname)(double t,Handle w,Handle q) {matrix(q,mask(w),__VA_ARGS__);}
#define K 0.7071067811865475244
PAIR(x,cnot,0,1,1,0)
PAIR(h,ch,K,K,K,-K)
PAIR(y,cy,0,-I,I,0)
PAIR(z,cz,1,0,0,-1)
ROT(rx,crx,cos(t/2),-I*sin(t/2),-I*sin(t/2),cos(t/2))
ROT(ry,cry,cos(t/2),-sin(t/2),sin(t/2),cos(t/2))
ROT(rz,crz,cexp(-I*t/2),0,0,cexp(I*t/2))
ROT(p,cp,1,0,0,cexp(I*t))
void G(id)(Handle q) {(void)q;}
void G(ccx)(Handle a,Handle b,Handle q) {matrix(q,mask(a)|mask(b),0,1,1,0);}
void G(swap)(Handle a,Handle b) {swap(a,b,0);}
void G(cswap)(Handle c,Handle a,Handle b) {swap(a,b,mask(c));}
void G(s)(Handle q) {matrix(q,0,1,0,0,I);}
void __quantum__qis__s__adj(Handle q) {matrix(q,0,1,0,0,-I);}
void G(t)(Handle q) {G(p)(PI/4,q);}
void __quantum__qis__t__adj(Handle q) {G(p)(-PI/4,q);}
void G(sx)(Handle q) {matrix(q,0,(1+I)/2,(1-I)/2,(1-I)/2,(1+I)/2);}
void G(gphase)(double t) {
    for (size_t j=0; j<size; j++) state[j] *= cexp(I*t);
}
static void u(double t,double p,double l,Z factor,size_t ctrl,Handle q) {
    /* Match Lean's uGate. Adding angles first can lose a rotation or overflow. */
    const double c = cos(t/2), s = sin(t/2);
    const Z phi = cexp(I*p), lambda = cexp(I*l);
    matrix(q,ctrl,c*factor,-s*(factor*lambda),s*(factor*phi),c*(factor*phi*lambda));
}
void G(u)(double t,double p,double l,Handle q) {u(t,p,l,1,0,q);}
void G(u3)(double t,double p,double l,Handle q) {
    const Z factor = cexp(-I*(t/2)) * cexp(-I*(p/2)) * cexp(-I*(l/2));
    u(t,p,l,factor,0,q);
}
void G(cu)(double t,double p,double l,double g,Handle w,Handle q) {
    u(t,p,l,cexp(I*g),mask(w),q);
}
static bool measure(Handle q, Handle r, bool reset) {
#ifdef LLVQM_CONTROL
    double sample = next_draw();
#elif defined(LLVQM_AOT)
    double sample = next_sample();
#else
    double sample;
    if (draws >= available) need_draws(draws + 1);
    if (scanf("%lf", &sample) != 1 || !(sample >= 0 && sample < 1))
        fail("invalid draw, expected a number in [0,1)");
#endif
    ++draws;
    size_t bit = mask(q);
    double p[2] = {0,0};
    for (size_t j=0; j<size; ++j) p[!!(j & bit)] += creal(state[j]*conj(state[j]));
    bool one = sample * (p[0]+p[1]) < p[1];
    if (!(p[one]>0)) fail("zero state");
#ifdef LLVQM_OBSERVE
    printf("%s{\"kind\":\"%s\",\"draws\":%zu,\"wire\":%zu,\"bit\":%s,"
           "\"p1\":%.17g,\"sample\":%.17g,\"slot\":",
           separator(), reset ? "reset" : "measure", draws-1, (size_t)(uintptr_t)q,
           boolean(one), p[1]/(p[0]+p[1]), sample);
    if (reset) printf("null}");
    else printf("%zu}", slot(r));
#else
    (void)r;
    (void)reset;
#endif
#ifdef LLVQM_CONTROL
    trace_draw(sample, p[1]/(p[0]+p[1]), one);
#endif
    double factor = 1/sqrt(p[one]);
    for (size_t j=0; j<size; ++j) state[j] = (!!(j & bit) == one) ? state[j]*factor : 0;
    return one;
}
void G(mz)(Handle q,Handle r) {
    size_t i = slot(r);
#ifdef LLVQM_CONTROL
    /* A loop reuses its static result slot. The SSA read captures the
       current outcome before control can revisit the measurement. */
    results[i] = 1 + measure(q,r,false);
#else
    if (measured >= slots) fail("too many measurements");
    if (terminal) wire_masks[measured] = mask(q);
    else results[i] = 1 + measure(q,r,false);
    order[measured++] = i;
#endif
}
void G(reset)(Handle q) {if(measure(q,NULL,true)) G(x)(q);}
bool __quantum__rt__read_result(Handle r) {
    unsigned value=results[slot(r)];
    if (!value) fail("uninitialized read");
#ifdef LLVQM_OBSERVE
    /* The generated entry allocates the output array before reading outputs. */
    if (!bits) printf("%s{\"kind\":\"branch\",\"slot\":%zu,\"bit\":%s,\"draws\":%zu}",
                      separator(), slot(r), boolean(value==2), draws);
#endif
    return value==2;
}
void __quantum__rt__array_record_output(int64_t n,Handle label) {
    (void)label;
    if (n < 0 || bits) fail("invalid output array");
    outputs = (size_t)n;
    bits = malloc(outputs + 1);
    if (!bits) fail("allocation failed");
    if (terminal) {
        projections = calloc(outputs + 1, sizeof(size_t));
        if (!projections) fail("allocation failed");
    }
}
void __quantum__rt__bool_record_output(bool value,Handle label) {
    (void)label;
    if (written >= outputs) fail("too many output bits");
    bits[written++] = value;
}
void __quantum__rt__result_record_output(Handle r,Handle label) {
    if (terminal) {
        if (written >= outputs) fail("too many output bits");
        projections[written++] = slot(r) + 1;
    } else __quantum__rt__bool_record_output(__quantum__rt__read_result(r),label);
}
#ifndef LLVQM_CONTROL
/* Write only completed shots. Each measurement slot is unique in checked IR. */
static void write_result(void) {
    if (!bits || written != outputs) fail("incomplete output");
#ifdef LLVQM_AOT
    if (!json_output) {
        for (size_t i = 0; i < outputs; ++i) putchar(bits[i] ? '1' : '0');
        putchar('\n');
        return;
    }
#endif
#ifdef LLVQM_OBSERVE
    printf("],");
#else
    printf("{");
#endif
    printf("\"measurements\":[");
    for (size_t i = 0; i < measured; ++i) {
        size_t r = order[i];
        printf("%s[%zu,%s]", i ? "," : "", r, boolean(results[r] == 2));
    }
    printf("],\"draws\":%zu,\"bits\":[", draws);
    for (size_t i = 0; i < outputs; ++i) printf("%s%s", i ? "," : "", boolean(bits[i]));
    puts("]}");
}

static void discard_unused(void) {
    for (size_t i = draws; i < available; ++i) {
        double unused;
        if (scanf("%lf", &unused) != 1) fail("missing draw");
    }
}

/* A group is the set of shots sharing an outcome prefix. Its support
   is disjoint from every other group. Visit basis indices in their original
   order and renormalize at each draw, exactly as in scalar measure(). */
typedef struct { uint32_t index, group; } Active;
typedef struct { double weight, scale; uint32_t next; } Branch;
typedef union { double sample; unsigned char value; } Draw;

static void sample_terminal(size_t shots) {
    if (shots > UINT32_MAX || (measured && shots > SIZE_MAX / measured))
        fail("terminal batch too large");
    Draw *data = calloc(measured ? shots * measured : 1, sizeof(Draw));
    uint32_t *groups = calloc(shots, sizeof(uint32_t));
    Branch *branches = calloc(2 * shots, sizeof(Branch));
    if (!data || !groups || !branches) fail("allocation failed");
    draws = measured;
    for (size_t s = 0; s < shots; ++s) {
        if (scanf("%zu", &available) != 1) fail("missing draw count");
        if (available < measured) need_draws(measured);
        for (size_t d = 0; d < measured; ++d) {
            double u;
            if (scanf("%lf", &u) != 1 || !(u >= 0 && u < 1))
                fail("invalid draw, expected a number in [0,1)");
            data[s * measured + d].sample = u;
        }
        discard_unused();
    }

    size_t active = 0;
    if (measured)
        for (size_t j = 0; j < size; ++j) active += state[j] != 0;
    Active *basis = malloc((active + 1) * sizeof(Active));
    if (!basis) fail("allocation failed");
    if (active)
        for (size_t j = 0, i = 0; j < size; ++j)
            if (state[j] != 0) basis[i++] = (Active){(uint32_t)j, 0};
    size_t count = 1;
    for (size_t d = 0; d < measured; ++d) {
        size_t bit = wire_masks[d];
        memset(branches, 0, 2 * count * sizeof(Branch));
        for (size_t i = 0; i < active; ++i) {
            size_t j = basis[i].index;
            branches[2 * (size_t)basis[i].group + !!(j & bit)].weight += creal(state[j]*conj(state[j]));
        }
        count = 0;
        for (size_t s = 0; s < shots; ++s) {
            Branch *pair = branches + 2 * (size_t)groups[s];
            Draw *draw = &data[s * measured + d];
            bool one = draw->sample * (pair[0].weight + pair[1].weight) < pair[1].weight;
            Branch *child = &pair[one];
            if (!(child->weight > 0)) fail("zero state");
            if (!child->next) {
                child->next = (uint32_t)++count;
                child->scale = 1 / sqrt(child->weight);
            }
            groups[s] = child->next - 1;
            draw->value = 1 + one;
        }
        size_t keep = 0;
        for (size_t i = 0; i < active; ++i) {
            size_t j = basis[i].index;
            Branch child = branches[2 * (size_t)basis[i].group + !!(j & bit)];
            if (!child.next) continue;
            state[j] *= child.scale;
            basis[keep++] = (Active){(uint32_t)j, child.next - 1};
        }
        active = keep;
    }
    for (size_t s = 0; s < shots; ++s) {
        for (size_t d = 0; d < measured; ++d)
            results[order[d]] = data[s * measured + d].value;
        for (size_t j = 0; j < outputs; ++j)
            if (projections[j]) {
                unsigned value = results[projections[j] - 1];
                if (!value) fail("uninitialized read");
                bits[j] = value == 2;
            }
        write_result();
    }
    free(basis);
    free(branches);
    free(groups);
    free(data);
}

static int32_t run_shots(int64_t (*shot)(void), size_t shots) {
    if (width > 24 || slots > 1000000)
        fail("resource limit exceeded");
    size = (size_t)1 << width;
    state = malloc(size * sizeof(Z));
    results = malloc(slots + 1);
    order = malloc((slots + 1) * sizeof(size_t));
    if (!state || !results || !order) fail("allocation failed");
#ifdef LLVQM_TERMINAL
    terminal = shots > 1;
#endif
    if (terminal) {
        wire_masks = malloc((slots + 1) * sizeof(size_t));
        if (!wire_masks) fail("allocation failed");
        if (shot() != 0) fail("shot failed");
        sample_terminal(shots);
        free(projections);
        free(wire_masks);
        free(bits);
        bits = NULL;
    } else for (size_t i = 0; i < shots; ++i) {
        if (shot() != 0) fail("shot failed");
#ifndef LLVQM_AOT
        discard_unused();
#endif
        write_result();
        free(bits);
        bits = NULL;
    }
    free(order);
    free(results);
    free(state);
    return 0;
}

#ifndef LLVQM_AOT
int32_t llvqm_run(int64_t (*shot)(void)) {
    size_t shots;
    if (scanf("%zu%zu%zu", &width, &slots, &shots) != 3) fail("resource limit exceeded");
    return run_shots(shot, shots);
}
#endif
#endif
