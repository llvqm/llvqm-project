/* QIR runtime for LLVQM's LLVM ORC backend. Wire zero is the low bit. */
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
static Z *state;
static size_t *order;
static unsigned char *results, *bits;
static const char *boolean(bool x) {return x ? "true" : "false";}

#ifdef LLVQM_OBSERVE
/* Local diagnostic sessions only. Entry probes follow the actual ORC edges. */
static size_t observations;
static const char *separator(void) {return observations++ ? "," : "";}
void llvqm_enter(uint64_t block) {
    printf("%s{\"kind\":\"enter\",\"block\":%zu,\"draws\":%zu}",
           separator(), (size_t)block, draws);
}
#endif

static void fail(const char *s) { fprintf(stderr, "qJIT: %s\n", s); exit(2); }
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
    if (scanf("%zu", &available) != 1) fail("missing draw count");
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
    double sample;
    if (draws >= available || scanf("%lf", &sample) != 1 || !(sample >= 0 && sample < 1))
        fail("invalid draw");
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
    double factor = 1/sqrt(p[one]);
    for (size_t j=0; j<size; ++j) state[j] = (!!(j & bit) == one) ? state[j]*factor : 0;
    return one;
}
void G(mz)(Handle q,Handle r) {
    size_t i = slot(r);
    bool b = measure(q,r,false);
    results[i] = 1+b;
    if (measured >= slots) fail("too many measurements");
    order[measured++] = i;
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
}
void __quantum__rt__bool_record_output(bool value,Handle label) {
    (void)label;
    if (written >= outputs) fail("too many output bits");
    bits[written++] = value;
}
void __quantum__rt__result_record_output(Handle r,Handle label) {
    __quantum__rt__bool_record_output(__quantum__rt__read_result(r),label);
}
/* Write only completed shots. Each measurement slot is unique in checked IR. */
static void finish(void) {
    if (!bits || written != outputs) fail("incomplete output");
    /* Discard draws for untaken branches before reading the next shot. */
    for (size_t i = draws; i < available; ++i) {
        double unused;
        if (scanf("%lf", &unused) != 1) fail("missing draw");
    }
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
    free(bits);
    bits = NULL;
}

int32_t llvqm_run(int64_t (*shot)(void)) {
    size_t shots;
    if (scanf("%zu%zu%zu", &width, &slots, &shots) != 3 || width > 24 || slots > 1000000)
        fail("resource limit exceeded");
    size = (size_t)1 << width;
    state = malloc(size * sizeof(Z));
    results = malloc(slots + 1);
    order = malloc((slots + 1) * sizeof(size_t));
    if (!state || !results || !order) fail("allocation failed");
    for (size_t i = 0; i < shots; ++i) {
        if (shot() != 0) fail("shot failed");
        finish();
    }
    free(order);
    free(results);
    free(state);
    return 0;
}
