/* Compiled together with runtime.c and the linker-generated circuit driver. */
#include <errno.h>
#include <limits.h>
#include <time.h>

static const char *samples;
/* One stream per invocation, even when the per-shot draw count resets. */
static uint64_t sample_key, sample_index;
static double read_sample(const char **cursor) {
    char *end;
    double value = strtod(*cursor, &end);
    if (end == *cursor || !(value >= 0 && value < 1) ||
        (*end && (*end != ',' || !end[1])))
        fail("expected comma-separated samples in [0,1)");
    *cursor = *end ? end + 1 : end;
    return value;
}

static double next_sample(void) {
    if (!samples) return seeded_draw(sample_key, sample_index++);
    if (!*samples) fail("not enough samples for this measurement path");
    return read_sample(&samples);
}

static unsigned number(const char *s) {
    char *end;
    errno = 0;
    unsigned long n = strtoul(s, &end, 10);
    if (*s < '0' || *s > '9' || *end || errno || n > UINT_MAX)
        fail("expected an unsigned integer");
    return (unsigned)n;
}

static int finish_output(int status) {
    if (fflush(stdout) == EOF || ferror(stdout)) {
        fprintf(stderr, "qlink: cannot write to standard output\n");
        return 1;
    }
    return status;
}

static int run_program(int argc, char **argv, int64_t (*shot)(void),
                       size_t qubits, size_t results) {
    unsigned shots = 1;
    struct timespec now = {0};
    timespec_get(&now, TIME_UTC);
    unsigned seed = (unsigned)(now.tv_sec ^ now.tv_nsec);
    bool seeded = false;
    for (int i = 1; i < argc; ++i) {
        if (!strcmp(argv[i], "--json")) json_output = true;
        else if (!strcmp(argv[i], "--shots") && i+1 < argc) shots = number(argv[++i]);
        else if (!strcmp(argv[i], "--seed") && i+1 < argc) {
            seed = number(argv[++i]);
            seeded = true;
        } else if (!strcmp(argv[i], "--samples") && i+1 < argc) {
            samples = argv[++i];
            const char *p = samples;
            while (*p) read_sample(&p);
        } else {
            bool help = !strcmp(argv[i], "--help") || !strcmp(argv[i], "-h");
            fprintf(help ? stdout : stderr,
                    "usage: %s [--shots N] [--seed N | --samples X,Y,...] [--json]\n", argv[0]);
            return help ? finish_output(0) : 2;
        }
    }
    if (!shots) fail("--shots must be positive");
    if (samples && (shots != 1 || seeded)) fail("--samples requires one shot and no --seed");
    sample_key = mix64(seed);
    sample_index = 0;
    width = qubits;
    slots = results;
    return finish_output(run_shots(shot, shots));
}
