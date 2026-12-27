/* Appended to runtime.c for interactive LLQIR 2 sessions only. A tick runs
   on the ORC stack, after phi selection and before the next logical step.
   Pausing here keeps the frame, amplitudes and sample cursor together. */
#include <inttypes.h>
#include <setjmp.h>

static size_t block, instruction, steps, budget, trace_limit;
static uint64_t key;
static double *samples;
static bool replay;
static jmp_buf invalid_draw;

/* Match LLVQM.Control.seeded, including UInt64 wraparound. */
static uint64_t mix64(uint64_t x) {
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

static double next_draw(void) {
    if (replay) {
        if (draws >= available || !(samples[draws] >= 0 && samples[draws] < 1))
            longjmp(invalid_draw, 1);
        return samples[draws];
    }
    uint64_t word = mix64(key + (draws + 1) * UINT64_C(0x9e3779b97f4a7c15));
    return (double)(word >> 11) / 9007199254740992.0;
}

/* Only the prefix requested by the caller crosses the pipe. Static event
   fields and original block identifiers come from the checked plan. */
static void trace_draw(double sample, double p1, bool bit) {
    if (steps <= trace_limit)
        printf("[\"draw\",%.17g,%.17g,%s]\n", sample, p1, boolean(bit));
}

void llvqm_branch(bool bit) {
    if (steps <= trace_limit) printf("[\"branch\",%s]\n", boolean(bit));
}

static void snapshot(void) {
    size_t offset, limit;
    if (scanf("%zu%zu", &offset, &limit) != 2 || offset >= size) fail("invalid window");
    size_t count = limit < size - offset ? limit : size - offset;
    printf("{\"offset\":%zu,\"amplitudeCount\":%zu,\"truncated\":%s,"
           "\"draws\":%zu,\"amplitudes\":[", offset, size, boolean(count < size), draws);
    for (size_t i = 0; i < count; ++i) {
        Z z = state[offset + i];
        printf("%s[%.17g,%.17g]", i ? "," : "", creal(z), cimag(z));
    }
    puts("]}");
    fflush(stdout);
}

static void respond(const char *status) {
    printf("{\"status\":\"%s\",\"steps\":%zu,\"draws\":%zu", status, steps, draws);
    if (bits) {
        if (written != outputs) fail("incomplete output");
        printf(",\"bits\":[");
        for (size_t i = 0; i < written; ++i) printf("%s%s", i ? "," : "", boolean(bits[i]));
        printf("]");
    } else {
        printf(",\"block\":%zu,\"instruction\":%zu", block, instruction);
    }
    puts("}");
    fflush(stdout);
}

/* At a stop, snapshots are read-only. A paused shot accepts only advance
   and a finished shot only restart. EOF discards the live continuation. */
static bool command(char expected) {
    char c;
    while (scanf(" %c", &c) == 1) {
        if (c == expected) return true;
        if (c != 's') fail("invalid command");
        snapshot();
    }
    return false;
}

void llvqm_tick(uint64_t b, uint64_t i) {
    block = b;
    instruction = i;
    if (!budget) {
        respond("running");
        if (!command('a')) exit(0);
        if (scanf("%zu", &budget) != 1 || !budget) fail("invalid step count");
    }
    if (steps < trace_limit)
        printf("[\"step\",%zu,%zu,%zu]\n", block, instruction, draws);
    --budget;
    ++steps;
}

static void run_row(int64_t (*shot)(void)) {
    uint64_t seed, id;
    unsigned mode;
    if (scanf("%" SCNu64 "%" SCNu64 "%u%zu", &seed, &id, &mode, &available) != 4)
        fail("invalid shot");
    key = mix64(seed + id * UINT64_C(0xd1342543de82ef95));
    replay = mode != 0;
    if (available) {
        samples = calloc(available, sizeof(double));
        if (!samples) fail("allocation failed");
        for (size_t i = 0; i < available; ++i)
            if (scanf("%lf", &samples[i]) != 1) fail("invalid sample");
    }
    steps = budget = 0;
    /* Invalid draws stop before collapse, even on reset. The generated
       frame has no resources to release. All shot data lives in C. */
    if (setjmp(invalid_draw)) {
        respond("invalid");
    } else if (shot()) {
        respond("failed");
    } else {
        if (!bits) fail("missing output");
        respond("returned");
    }
    free(bits);
    bits = NULL;
    free(samples);
    samples = NULL;
}

int32_t llvqm_run(int64_t (*shot)(void)) {
    if (scanf("%zu%zu%zu", &width, &slots, &trace_limit) != 3 ||
        width > 24 || slots > 1000000) fail("resource limit exceeded");
    size = (size_t)1 << width;
    state = malloc(size * sizeof(Z));
    results = malloc(slots + 1);
    if (!state || !results) fail("allocation failed");
    while (command('r')) run_row(shot);
    free(results);
    free(state);
    return 0;
}
