/* QIR runtime for LLVQM's LLVM ORC backend. Wire zero is the low bit. */
#include <complex.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef double complex Z;
typedef void *Handle;
static const double PI = 3.14159265358979323846;
static size_t size, width, slots, draws, printed;
static Z *state;
static unsigned char *results;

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
    if (scanf("%zu%zu", &width, &slots) != 2 || width > 24 || slots > 1000000)
        fail("resource limit exceeded");
    size = (size_t)1 << width;
    state = calloc(size, sizeof(Z));
    results = calloc(slots + 1, 1);
    if (!state || !results) fail("allocation failed");
    state[0] = 1;
    printf("{\"measurements\":[");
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
static bool measure(Handle q) {
    double sample;
    if (scanf("%lf", &sample) != 1 || !(sample >= 0 && sample < 1)) fail("invalid draw");
    ++draws;
    size_t bit = mask(q);
    double p[2] = {0,0};
    for (size_t j=0; j<size; ++j) p[!!(j & bit)] += creal(state[j]*conj(state[j]));
    bool one = sample * (p[0]+p[1]) < p[1];
    if (!(p[one]>0)) fail("zero state");
    double factor = 1/sqrt(p[one]);
    for (size_t j=0; j<size; ++j) state[j] = (!!(j & bit) == one) ? state[j]*factor : 0;
    return one;
}
static const char *boolean(bool x) {return x ? "true" : "false";}
void G(mz)(Handle q,Handle r) {
    size_t i = slot(r);
    bool b = measure(q);
    results[i] = 1+b;
    printf("%s[%zu,%s]",printed++ ? "," : "", i, boolean(b));
}
void G(reset)(Handle q) {if(measure(q)) G(x)(q);}
bool __quantum__rt__read_result(Handle r) {
    unsigned value=results[slot(r)];
    if (!value) fail("uninitialized read");
    return value==2;
}
void __quantum__rt__array_record_output(int64_t n,Handle label) {
    (void)n; (void)label;
    printf("],\"draws\":%zu,\"bits\":[", draws);
    printed=0;
}
void __quantum__rt__bool_record_output(bool value,Handle label) {
    (void)label;
    printf("%s%s",printed++ ? "," : "",boolean(value));
}
void __quantum__rt__result_record_output(Handle r,Handle label) {
    __quantum__rt__bool_record_output(__quantum__rt__read_result(r),label);
}
__attribute__((destructor)) static void finish(void) {
    if (state) { puts("]}"); free(state); free(results); }
}
