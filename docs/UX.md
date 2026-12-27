# Comparing developer tasks with LLVM

See the [separate GNU GCC comparison](GCC.md) for the four automated tasks in issue 166.

**On hold for v0.1.0.** The proposed 12-developer comparison is suspended.
A replacement method remains undecided. The original protocol below is kept
for reference. CI continues to check the fixtures, graders and thresholds.
These checks cannot establish a usability result. Compiler throughput, formal
verification and device checks are assessed separately.

## Set up a session

Recruit 12 quantum circuit developers. Assign anonymous numbers 1–12 in enrollment
order. Each developer attempts each task once with each tool. Cycle through the
six permutations of repair, replay and reduce twice. Within each permutation
give the first participant LLVM first and the second LLVQM first. Reverse that
order on the middle task. Provide fresh copies of the same inputs and a clean
working directory for each attempt. Give both groups equal practice on separate
examples and access to the corresponding manuals. Keep answer files and prior
attempts out of the working directory.

Use Ubuntu 24.04, Python 3.12 and the same released LLVM toolchain for both
tools. Record the candidate SHA, archive SHA-256, LLVM and Clang versions,
machine, OS, Python version and input SHA-256s before timing. Keep the LLVM 18
compatibility job separate. Set `LLVM_BIN` to the directory containing the
LLVM tools and prepend it to `PATH`. From the extracted root, run:

```sh
lake build
python3 ci/check_ux.py prepare .lake/ux
clang -std=c11 -O2 -fPIC -shared native/runtime.c -lm -o .lake/ux/runtime.so
```

The moderator starts a monotonic clock when the task and its files become
available and stops it at the first successful grade. Include diagnosis, edits,
failed attempts, execution and grading. The limit is 600 seconds per attempt.
Time out an unfinished attempt and record null. If a session is missing,
interrupted by equipment failure or lacks a comparable environment, leave
the row out and hold the decision pending a replacement paired session.

## Tasks

1. **Repair** the undefined branch in `repair.ll`. Verify the edited file
   with `llvm-as` or `bin/llvqm verify`. Grade it with
   `python3 ci/check_ux.py repair PATH`. A different, syntactically valid
   branch fails the graph comparison.
2. **Replay** the six sample sequences in [paths.json](../tests/ux/paths.json)
   on `replay.ll`. Provide only the sample columns to participants. Use
   `bin/llvqm run PATH --jit --json --samples-file .lake/ux/samples.txt` or
   `lli --jit-kind=orc --entry-function=llvqm_batch --dlopen=.lake/ux/runtime.so .lake/ux/driver.ll < .lake/ux/samples.txt`.
   The driver adds the LLVQM batch entry to the same validated QIR. Use only
   the prepared driver. Both routes use the same C simulator. Collect one JSON
   record per line and run `python3 ci/check_ux.py replay PATH`. Public bits,
   ordered measurement IDs and values, and draw counts must all match.
   Keep the fixtures from the same checkout as the compiled example.
   Sharing the final readout of a conditional changes internal measurement
   IDs in the adaptive example, while preserving all six public results.
3. **Reduce** `reduce.ll` while retaining a specific simulated fault. Removing
   X on wire 0 must change measurement 0 and the single public bit from 1 to 0
   for the draw 0.25. The two-qubit allocation stays fixed. Both tools use
   `python3 ci/check_ux.py interesting --counter=COUNTER PATH`, a fresh counter
   per attempt, one worker and at most 128 predicate calls including failures.
   The final grade `python3 ci/check_ux.py reduce PATH` also requires fewer
   quantum instructions. A parser error, a different mismatch or no change fails.

For LLVQM the moderator can run
`bin/llvqm reduce .lake/ux/reduce.ll --mode ux -o .lake/ux`. Each investigation
uses a fresh `trials.counter` and invokes the same `interesting` grader once per
trial. Grade the resulting `reduced.ll` separately with
`python3 ci/check_ux.py reduce PATH`.

A reproducible LLVM reduction for the moderator follows.

```sh
llvm-reduce -j 1 --delta-passes=instructions --max-pass-iterations=1 \
  --test="$(command -v python3)" --test-arg=ci/check_ux.py \
  --test-arg=interesting --test-arg=--counter=.lake/ux/trials \
  .lake/ux/reduce.ll -o .lake/ux/reduced.ll
python3 ci/check_ux.py reduce .lake/ux/reduced.ll
```

## Score the original protocol

Use a JSON array of 36 records. Each record has `participant` (1–12), `task`
(`repair`, `replay`, or `reduce`), `llvm_ms` and `llvqm_ms` (positive integer
milliseconds through 600000, or null for a failed attempt). Retain the private
timing log separately. Publish only anonymized aggregates and the environment
and candidate identifiers.

Run `python3 ci/check_ux.py score observations.json`. A missing row or a task
without paired completions yields unverified (3). Invalid or duplicate records
are errors. For each task compare completion counts over all 12 participants,
then compute the two medians over the same participants who completed both
attempts. LLVQM must maintain or increase each completion count. Its medians
must be at most 80% of LLVM's on at least two tasks and at most 100% on the
other. A completed comparison returns 0 for pass and 1 for fail. Reassess
the tested candidate whenever its archive changes.
