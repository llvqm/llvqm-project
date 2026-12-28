/*
 * The installed driver sends its two inventories on stdin. Check the real
 * installed trees, including modes and unexpected files, before elaboration.
 * Also provide SHA-256 to the object and IR codecs. Never load inspected code.
 */
#define _DARWIN_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <poll.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#include <zlib.h>

#ifdef __APPLE__
#include <CommonCrypto/CommonDigest.h>
#include <libproc.h>
typedef CC_SHA256_CTX Hash;
static int begin(Hash *h) { return CC_SHA256_Init(h); }
static int update(Hash *h, const void *p, size_t n) {
    return n <= UINT32_MAX && CC_SHA256_Update(h, p, (CC_LONG)n);
}
static int finish(Hash *h, unsigned char *out) { return CC_SHA256_Final(out, h); }
#else
#include <openssl/evp.h>
typedef EVP_MD_CTX *Hash;
static int begin(Hash *h) {
    *h = EVP_MD_CTX_new();
    return *h && EVP_DigestInit_ex(*h, EVP_sha256(), NULL);
}
static int update(Hash *h, const void *p, size_t n) {
    return EVP_DigestUpdate(*h, p, n);
}
static int finish(Hash *h, unsigned char *out) {
    unsigned int len = 0;
    int ok = EVP_DigestFinal_ex(*h, out, &len);
    EVP_MD_CTX_free(*h);
    return ok && len == 32;
}
#endif

#ifndef LLVQM_LEAN_ID
#define LLVQM_LEAN_ID ""
#endif
#ifndef LLVQM_COMPONENT_ID
#define LLVQM_COMPONENT_ID ""
#endif
#ifndef LLVQM_BUILD_ID
#define LLVQM_BUILD_ID ""
#endif

static void require(int ok, const char *why, const char *file) {
    if (!ok) {
        fprintf(stderr, "llvqm-inventory: %s%s%s\n", why, file ? ": " : "", file ? file : "");
        exit(EXIT_FAILURE);
    }
}

static bool hex_digest(Hash *h, char out[65]) {
    unsigned char digest[32];
    const char digits[] = "0123456789abcdef";
    if (!finish(h, digest)) return false;
    for (size_t i = 0; i < sizeof(digest); i++) {
        out[2*i] = digits[digest[i] >> 4];
        out[2*i+1] = digits[digest[i] & 15];
    }
    out[64] = '\0';
    return true;
}

static bool hash_fd(int fd, char out[65]) {
    unsigned char buf[131072];
    Hash hash;
    if (!begin(&hash)) return false;
    bool ok = true;
    for (;;) {
        ssize_t n = read(fd, buf, sizeof(buf));
        if (n < 0 && errno == EINTR) continue;
        if (n == 0) break;
        if (n < 0 || !update(&hash, buf, (size_t)n)) {
            ok = false;
            break;
        }
    }
    return hex_digest(&hash, out) && ok;
}

/* The checkout may cache a large, unmodified toolchain. This key never
 * enters a portable ABI identity. Installed files are always checked. */
static void stamp_file(Hash *hash, const char *path) {
    struct stat st;
    require(stat(path, &st) == 0 && S_ISREG(st.st_mode), "cannot stat file", path);
#ifdef __APPLE__
    const struct timespec m = st.st_mtimespec, c = st.st_ctimespec;
#else
    const struct timespec m = st.st_mtim, c = st.st_ctim;
#endif
    uint64_t fields[] = {st.st_dev, st.st_ino, st.st_size, m.tv_sec, m.tv_nsec, c.tv_sec, c.tv_nsec};
    require(update(hash, path, strlen(path) + 1) && update(hash, fields, sizeof(fields)),
            "cannot stamp file", path);
}

/* Older ZIP producers can deflate individual members. Decode one raw
 * stream bounded by its declared size and leave directory handling to Lean. */
static void inflate_member(const char *size) {
    char *end;
    errno = 0;
    unsigned long long limit = strtoull(size, &end, 10);
    require(!errno && *size && !*end && limit <= UINT32_MAX, "invalid member size", NULL);
    z_stream z = {0};
    unsigned char in[65536], out[65536];
    require(inflateInit2(&z, -MAX_WBITS) == Z_OK, "cannot initialize zlib", NULL);
    for (;;) {
        if (!z.avail_in && !feof(stdin)) {
            z.next_in = in;
            z.avail_in = (uInt)fread(in, 1, sizeof(in), stdin);
            require(!ferror(stdin), "cannot read deflated member", NULL);
        }
        z.next_out = out;
        z.avail_out = sizeof(out);
        int status = inflate(&z, Z_NO_FLUSH);
        require((status == Z_OK || status == Z_STREAM_END) && z.total_out <= limit,
                "invalid deflated member", NULL);
        size_t n = sizeof(out) - z.avail_out;
        require(fwrite(out, 1, n, stdout) == n, "cannot write member", NULL);
        if (status == Z_STREAM_END) break;
    }
    require(z.total_out == limit && !z.avail_in && getc(stdin) == EOF && !ferror(stdin),
            "incorrect ZIP member length", NULL);
    require(inflateEnd(&z) == Z_OK, "cannot finish zlib stream", NULL);
}

static int open_directory(int dir, const char *name) {
    int fd = openat(dir, name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    require(fd >= 0, "missing or redirected directory", name);
    return fd;
}

/* A standalone toolchain and the descriptor itself are handled separately.
 * Do not skip those names in nested directories or in the shared SDK. */
static size_t file_count(int fd, int top, bool embedded) {
    int copy = dup(fd);
    DIR *dir = copy < 0 ? NULL : fdopendir(copy);
    require(dir != NULL, "cannot inspect directory", NULL);
    size_t count = 0;
    for (;;) {
        errno = 0;
        struct dirent *entry = readdir(dir);
        if (!entry) {
            require(errno == 0, "directory read failed", NULL);
            break;
        }
        const char *name = entry->d_name;
        if (strcmp(name, ".") == 0 || strcmp(name, "..") == 0) continue;
        struct stat st;
        require(fstatat(fd, name, &st, AT_SYMLINK_NOFOLLOW) == 0, "missing entry", name);
        if (top && strcmp(name, "lean") == 0) {
            require(!embedded && S_ISDIR(st.st_mode), "duplicate or invalid toolchain", name);
            continue;
        }
        if (S_ISDIR(st.st_mode)) {
            int sub = open_directory(fd, name);
            count += file_count(sub, 0, embedded);
            close(sub);
        } else {
            require(S_ISREG(st.st_mode) && st.st_nlink == 1, "expected a regular, unlinked file", name);
            if (!(top && strcmp(name, "BUNDLE.json") == 0)) count++;
        }
    }
    closedir(dir);
    return count;
}

static bool relative(const char *path) {
    for (;;) {
        size_t n = strcspn(path, "/");
        if (n == 0 || (n == 1 && path[0] == '.') ||
            (n == 2 && path[0] == '.' && path[1] == '.')) return false;
        if (path[n] == '\0') return true;
        path += n + 1;
    }
}

struct entry {
    char *name;
    const char *expected;
    const char *error;
};

static const char *verify_file(int dir, const struct entry *entry) {
    int fd = openat(dir, entry->name, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
    struct stat st;
    if (fd < 0) return "cannot open installed file";
    if (fstat(fd, &st) || !S_ISREG(st.st_mode) || st.st_nlink != 1) {
        close(fd);
        return "missing or redirected file";
    }
    char value[65], actual[128];
    bool ok = hash_fd(fd, value);
    close(fd);
    if (!ok) return "cannot hash installed file";
    snprintf(actual, sizeof actual, "%u\t%" PRIdMAX "\t%s", (unsigned)(st.st_mode & 07777),
             (intmax_t)st.st_size, value);
    return strcmp(actual, entry->expected) ? "installed mode, size or SHA-256 differs" : NULL;
}

/* The ordered inventory hash and diagnostics stay on the main thread.
 * Each worker only reads files and writes its own results. Always recompute
 * every content digest, even when file sizes and timestamps are unchanged. */
struct work {
    int dir;
    size_t count;
    struct entry *entries;
    atomic_size_t next;
};

static void *check_files(void *arg) {
    struct work *work = arg;
    for (;;) {
        size_t i = atomic_fetch_add_explicit(&work->next, 1, memory_order_relaxed);
        if (i >= work->count) return NULL;
        struct entry *entry = &work->entries[i];
        entry->error = verify_file(work->dir, entry);
    }
}

static void verify_entries(int dir, struct entry *entries, size_t count) {
    struct work work = {.dir = dir, .count = count, .entries = entries};
    atomic_init(&work.next, 0);
    long cpus = sysconf(_SC_NPROCESSORS_ONLN);
    pthread_t workers[3];
    size_t n = 0;
    while (count >= 16 && (long)n + 1 < cpus && n < sizeof(workers)/sizeof(*workers)) {
        if (pthread_create(&workers[n], NULL, check_files, &work)) break;
        n++;
    }
    check_files(&work);
    for (size_t i = 0; i < n; ++i)
        require(pthread_join(workers[i], NULL) == 0, "cannot join inventory worker", NULL);
    for (size_t i = 0; i < count; ++i) {
        require(!entries[i].error, entries[i].error, entries[i].name);
        free(entries[i].name);
    }
    free(entries);
}

static void verify_table(int dir, size_t count, bool common, char digest[65]) {
    Hash hash, core;
    require(count && begin(&hash), "empty or invalid inventory", NULL);
    require(begin(&core), "SHA-256 initialization failed", NULL);
    struct entry *entries = calloc(count, sizeof(*entries));
    require(entries != NULL, "cannot allocate inventory", NULL);
    for (size_t i = 0; i < count; i++) {
        char *line = NULL;
        size_t capacity = 0;
        ssize_t n = getline(&line, &capacity, stdin);
        require(n > 1 && n < 16384 && line[n-1] == '\n' && strlen(line) == (size_t)n,
                "inventory file count differs", NULL);
        require(update(&hash, line, (size_t)n), "cannot hash inventory", NULL);
        line[n-1] = '\0';
        if (!common && strncmp(line, "bin/llvqm-inventory\t", sizeof("bin/llvqm-inventory\t")-1)) {
            line[n-1] = '\n';
            require(update(&core, line, (size_t)n), "cannot hash component", NULL);
            line[n-1] = '\0';
        }
        char *tab = strchr(line, '\t');
        require(tab != NULL, "invalid inventory line", NULL);
        *tab++ = '\0';
        require(relative(line) && !strpbrk(line, "\r\n\\") &&
                (common || (strcmp(line, "BUNDLE.json") && strncmp(line, "lean/", 5))),
                "invalid relative name", line);
        require(!i || strcmp(entries[i-1].name, line) < 0, "unsorted or repeated path", line);
        entries[i].name = line;
        entries[i].expected = tab;
    }
    require(hex_digest(&hash, digest), "SHA-256 finalization failed", NULL);
    if (common)
        require(!strcmp(digest, LLVQM_LEAN_ID), "unapproved Lean build or inventory", NULL);
    char payload[65];
    require(hex_digest(&core, payload), "SHA-256 finalization failed", NULL);
    if (!common) require(!strcmp(payload, LLVQM_COMPONENT_ID), "unapproved component inventory", NULL);
    verify_entries(dir, entries, count);
}

static void verify(const char *root, const char *layout, const char *id) {
    require(strlen(LLVQM_BUILD_ID) == 64 && !strcmp(id, LLVQM_BUILD_ID),
            "unapproved backend identity", NULL);
    bool embedded = !strcmp(layout, "embedded");
    require(embedded || !strcmp(layout, "standalone"), "invalid installation layout", NULL);
    int base = open_directory(AT_FDCWD, root);
    int lean = open_directory(base, embedded ? "../../lean" : "lean");
    size_t files = file_count(base, 1, embedded);
    size_t shared = file_count(lean, 0, false);
    char sdk[65], component[65];
    verify_table(lean, shared, true, sdk);
    verify_table(base, files, false, component);
    require(getc(stdin) == EOF && !ferror(stdin), "inventory file count differs", NULL);
    puts(sdk);
    puts(component);
    puts(LLVQM_BUILD_ID);
    close(lean);
    close(base);
}

/* Optional build metrics. Only visit the invoking process and its live
 * descendants. Exclude this observer, and report an unavailable sample
 * instead of a partial tree when the OS denies access. */
enum { MAX_PROCESSES = 4096 };
static bool sample_process(pid_t pid, uint64_t *total, pid_t *tree, int *end) {
#ifdef __APPLE__
    struct proc_taskinfo info;
    if (proc_pidinfo(pid, PROC_PIDTASKINFO, 0, &info, sizeof(info)) != sizeof(info))
        return errno == ESRCH;
    *total += info.pti_resident_size;
    int room = MAX_PROCESSES - *end;
    if (!room) return false;
    /* The buffer size is in bytes. The return value is a PID count. */
    int count = proc_listchildpids(pid, tree + *end, room * sizeof(pid_t));
    if (count < 0 || count >= room) return false;
    *end += count;
#else
    char path[128];
    snprintf(path, sizeof(path), "/proc/%d/statm", (int)pid);
    FILE *statm = fopen(path, "r");
    if (!statm) return errno == ENOENT;
    uint64_t pages;
    int got = fscanf(statm, "%*u %" SCNu64, &pages);
    fclose(statm);
    long size = sysconf(_SC_PAGESIZE);
    if (got != 1 || size <= 0) return false;
    *total += pages * (uint64_t)size;
    snprintf(path, sizeof(path), "/proc/%d/task", (int)pid);
    DIR *tasks = opendir(path);
    if (!tasks) return errno == ENOENT;
    bool ok = true;
    struct dirent *entry;
    while (ok && (entry = readdir(tasks))) {
        if (entry->d_name[0] == '.') continue;
        int len = snprintf(path, sizeof(path), "/proc/%d/task/%s/children", (int)pid, entry->d_name);
        if (len < 0 || (size_t)len >= sizeof(path)) { ok = false; break; }
        FILE *children = fopen(path, "r");
        if (!children) { ok = errno == ENOENT; continue; }
        int child;
        while (fscanf(children, "%d", &child) == 1) {
            if (*end == MAX_PROCESSES) { ok = false; break; }
            tree[(*end)++] = child;
        }
        if (ferror(children)) ok = false;
        fclose(children);
    }
    closedir(tasks);
    if (!ok) return false;
#endif
    return true;
}

static void observe_memory(void) {
    const pid_t root = getppid(), self = getpid();
    struct pollfd stop = { .fd = STDIN_FILENO, .events = POLLIN };
    uint64_t peak = 0;
    bool ready = false;
    do {
        if (root <= 1 || getppid() != root) return;
        pid_t tree[MAX_PROCESSES] = { root };
        int end = 1;
        uint64_t total = 0;
        bool seen = false;
        for (int i = 0; i < end; ++i) {
            if (tree[i] == self) { seen = true; continue; }
            if (!sample_process(tree[i], &total, tree, &end)) return;
        }
        if (!seen || !total) return;
        if (total > peak) peak = total;
        if (!ready) {
            int n;
            do { n = poll(&stop, 1, 20); } while (n < 0 && errno == EINTR);
            if (n < 0) return;
            ready = n != 0;
        } else break;
    } while (true);
    printf("%" PRIu64 "\n", peak);
}

int main(int argc, char **argv) {
    if (argc == 5 && !strcmp(argv[1], "verify")) {
        verify(argv[2], argv[3], argv[4]);
    } else if (argc == 3 && !strcmp(argv[1], "inflate")) {
        inflate_member(argv[2]);
    } else if (argc == 2 && !strcmp(argv[1], "memory")) {
        observe_memory();
    } else if (argc == 2 && !strcmp(argv[1], "sha256")) {
        char out[65];
        require(hash_fd(STDIN_FILENO, out), "cannot hash stdin", NULL);
        puts(out);
    } else if (argc == 2 && (!strcmp(argv[1], "files") || !strcmp(argv[1], "stamp"))) {
        bool stamp = !strcmp(argv[1], "stamp");
        Hash hash;
        if (stamp) require(begin(&hash), "cannot initialize inventory stamp", NULL);
        char *path = NULL;
        size_t capacity = 0;
        ssize_t n;
        while ((n = getdelim(&path, &capacity, '\0', stdin)) > 0) {
            require(n > 1 && path[n-1] == '\0', "expected NUL-terminated paths", NULL);
            if (stamp) {
                stamp_file(&hash, path);
                continue;
            }
            int fd = open(path, O_RDONLY | O_CLOEXEC);
            struct stat st;
            require(fd >= 0 && fstat(fd, &st) == 0 && S_ISREG(st.st_mode), "cannot open file", path);
            char out[65];
            require(hash_fd(fd, out), "cannot hash file", path);
            close(fd);
            puts(out);
        }
        free(path);
        require(!ferror(stdin), "error reading file list", NULL);
        if (stamp) {
            char out[65];
            require(hex_digest(&hash, out), "SHA-256 finalization failed", NULL);
            puts(out);
        }
    } else {
        require(0, "expected verify, sha256, files, stamp, memory or inflate", NULL);
    }
    require(fflush(stdout) == 0, "cannot write digest", NULL);
    return 0;
}
