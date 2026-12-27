# Comparing four build tasks with GNU GCC

The [runner](../ci/check_gcc.py) measures the same four tasks with GNU C and
LLC 2. The [original parity loop](../examples/parity-v2.llc) becomes a library
with a separate client. Both libraries decrement a counter and flip a bit.
Only the client selects the entry point. The input domain for the comparison
is the two nonnegative integers 6 and 7. The C clients accept one decimal
digit. LLC 2 takes a named `Nat` port.

| Task | Starting state | Required stdout for 6, 7 | Successfully compiled | GCC commands / edits | LLVQM commands / edits |
| --- | --- | --- | --- | ---: | ---: |
| Initial | Source files only | `0`, `1` | Main, Parity | 4 / 0 | 4 / 0 |
| Change | Successful initial build | `1`, `0` | Main | 4 / 1 | 4 / 1 |
| Repair | Broken Main and a previously built library object | Diagnosis, then `0`, `1` | Main | 5 / 1 | 5 / 1 |
| Reuse | New client and a supplied archive | `0`, `1` | Reuse | 4 / 0 | 4 / 0 |

## Run all four tasks

Use Python 3.12 and the [native link dependencies](HostLink.md) from a built
checkout or extracted source distribution. Run the following from the project
root. Choose a new output path for each measurement.

```sh
lake build
lake build LLVQM:static
export LLVQM_PYTHON="$(command -v python3)"
export PATH="$PWD/bin:$PATH"
python3 -B ci/check_gcc.py --trials 5 -o parity-results.json
python3 -B ci/check_gcc.py --check parity-results.json
```

Select an explicit driver with `--gcc /opt/homebrew/bin/gcc-16` or the
`LLVQM_GCC` environment variable. On macOS the default search tries
versioned names such as `gcc-16` in descending order before `gcc`. The
runner checks the GNU banner, full version and predefined macros. A Clang
driver installed as `gcc` fails these checks. Each record identifies the
driver and archiver paths and digests. It includes the GNU target, Lean
version, LLVQM kernel digest and SDK profile.

The first command in the comparison runs five trials per task and tool,
for 40 scheduled attempts. The second grades the recorded steps and prints
the same Markdown table offline. It needs the script and unchanged fixtures.
Exit 0 means all attempts passed. Exit 1 indicates a failed task or invalid
record. Exit 3 means measurements are missing with no observed failure.
A missing compiler leaves its attempts unmeasured. An unexpected diagnostic,
timeout or wrong answer fails the task. If the initial build fails, the
other tasks for that driver and trial lack a validated library and are
counted as missing. Failed and missing attempts stay in the denominator.

## Standard procedure

Each column counts driver invocations and the two application runs, including
the expected failing compilation in Repair. One replacement in the client
counts as one edit. Preparing directories, copying inputs, preparing the
archive, recording hashes and grading are outside these counts. Use the
selected GNU driver wherever the steps say `gcc`. The commands use `-v`
to record compilation inputs and internal tools. Both drivers use their
default optimization settings.

### Initial

In separate empty working directories place [Main.c](../examples/gcc/Main.c),
[Parity.c](../examples/gcc/Parity.c) and [Parity.h](../examples/gcc/Parity.h)
for C, and [Main.llc](../examples/gcc/Main.llc) and
[Parity.llc](../examples/gcc/Parity.llc) for LLC 2.

```sh
gcc -v -c Main.c Parity.c
gcc -v Main.o Parity.o -o app
./app 6
./app 7
```

```sh
llvqm -v -c Main.llc Parity.llc
llvqm -v Main.oq Parity.oq -o app
./app --inputs '{"n":"6"}'
./app --inputs '{"n":"7"}'
```

### Change

Edit only the client. Replace `result` with `!result` in the C `printf`
argument or the LLC 2 `return` statement. Keep the original declaration.
In each directory run the corresponding sequence.

```sh
gcc -v -c Main.c
gcc -v Main.o Parity.o -o app
./app 6
./app 7
```

```sh
llvqm -v -c Main.llc -I.
llvqm -v Main.oq Parity.oq -o app
./app --inputs '{"n":"6"}'
./app --inputs '{"n":"7"}'
```

### Repair

Start in fresh directories with the **original** clients, except for
`reslut` in place of `result` at the same edit site. Supply only `Parity.o`
and `Parity.h` for C, or `Parity.oq` for LLC 2. Compile once with the first
command from Change. Expect an undeclared `reslut` at `Main.c:8:20` or an
unknown identifier at `Main.llc:6:10`. Correct that one use. Run the complete
four-command sequence from Change. Both results must match Initial.

### Reuse

The supplier runs `ar rcs libparity.a Parity.o` or
`qar rcs libparity.aq Parity.oq` on the original library object before the
task. Deliver the archive and the C header where applicable. Start with
[Reuse.c](../examples/gcc/Reuse.c) or [Reuse.llc](../examples/gcc/Reuse.llc)
and those delivered files only. The earlier work directories, including the
implementation sources and loose objects, are gone.

```sh
gcc -v -c Reuse.c
gcc -v Reuse.o -L. -lparity -o app
./app 6
./app 7
```

```sh
llvqm -v -c Reuse.llc -L. -lparity
llvqm -v Reuse.oq -L. -lparity -o app
./app --inputs '{"n":"6"}'
./app --inputs '{"n":"7"}'
```

## Reading the measurements

- Each driver starts each trial with a fresh directory. Trials run serially.
  GCC goes first on odd trials and LLVQM on even ones. The SDK is already
  built, `CCACHE_DISABLE=1` is set and OS caches remain warm across tasks.
  Commands inherit the configured target toolchains and use the C locale.
- For each task, sum wall-clock nanoseconds from immediately before each
  command until exit and output collection using Python's `perf_counter_ns`.
  The 300-second timeout applies per command. Exclude preparation, automated
  edits and grading. The table reports median milliseconds over successful
  attempts only. `Link median ms` measures just the link command in those
  same attempts, including entry selection, checks and executable creation.
  It is computed directly from the recorded link steps, independently of
  the median for the whole task. Raw step timings, exit codes and output
  live in `records`.
- `procedure` lists commands, edits and expected answers. `results` gives
  the counts and individual grades. The compile trace distinguishes
  `compiled` and `rejected` inputs. `internal` counts recognized commands
  printed by the drivers, such as `cc1`, `as`, `collect2`, `lean`, `leanc`
  and LLVQM checker calls. It cannot see all descendants of those tools.
  The separate `setup` entry records the supplier's archive command.
- The checker compares fixture digests and the files present before and
  after each task. It also checks the protected library object's or
  archive's digest, inode, size and modification time, the source names in
  the verbose trace, the diagnostic location and both exact output lines.

This comparison measures automated builds and counts a specified sequence of
operations. Developer completion rates, hands-on time, diagnosis time and
actual trial-and-error interactions remain unmeasured. These timings cannot
establish usability parity. The [LLVM developer study](UX.md), quantum
circuit results and release assessment have their own methods.
