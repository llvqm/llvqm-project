# Parallel builds with CMake and Ninja

Start in a checkout after `lake build`. Use the same Lean toolchain and
[LLVM installation](Guide.md) for all jobs. Put LLVQM's `bin` on `PATH`.
The [Make example](Guide.md#incremental-builds-with-make) remains available
through `make -C examples/qlink -j2`.

Both examples build `bell` and `read`. [Bell](../examples/qlink/Bell.llq)
imports [Prepare](../examples/qlink/Prepare.llq). The independent
[Read](../examples/qlink/Read.llq) can compile alongside Prepare.
Bell compiles against `Prepare.oq` and links against its copy in
`libpair.aq`. Read links directly through `--entry outputPair`.

## CMake

Use CMake 3.21 or newer and Ninja. The
[CMake project](../examples/qlink/CMakeLists.txt) locates `llvqm`, `qar`
and Python 3 during configuration. Set `-DLLVQM=/path/to/llvqm` and
`-DQAR=/path/to/qar` to select explicit paths.

```sh
export PATH="$PWD/bin:$PATH"
cmake -S examples/qlink -B .lake/pair -G Ninja
cmake --build .lake/pair -j3
.lake/pair/bell --samples .25,.75
.lake/pair/read --samples .25,.75
cmake --build .lake/pair -j3
```

The two programs print `11` and `00`. The last build has no work.
CMake runs `llvqm -M` at configuration time. `CMAKE_CONFIGURE_DEPENDS`
refreshes the graph after changes to a source or the list of archive
members. Each custom command that compiles or links supplies `-MD -MF`
and passes the resulting file to `DEPFILE`.

## Direct Ninja

Use Ninja 1.10 or newer and Python 3.9 or newer. No CMake step is needed
for the [handwritten build file](../examples/qlink/build.ninja).

```sh
export PATH="$PWD/bin:$PATH"
ninja -C examples/qlink -j3
examples/qlink/.lake/ninja/bell --samples .25,.75
examples/qlink/.lake/ninja/read --samples .25,.75
ninja -C examples/qlink -j3
ninja -C examples/qlink -t deps
```

The outputs match the CMake example. The first step runs `llvqm -M` and
translates the import rules into `.lake/ninja/imports.dd`. Ninja loads
these `dyndep` edges **before** it starts the compilers. Subsequent
compiles and links also pass their actual inputs to Ninja via `-MD -MF`
and `deps = gcc`. Ninja stores these dependencies in its own database
and can remove the temporary depfiles.

## Check which jobs rerun

Repeat the build after each change in a copy of the example. The table
lists the rebuilt products. A source change can also trigger a fresh
header scan.

| Change | Recompile | Recreate archive | Relink |
| --- | --- | --- | --- |
| Clean build | Prepare, Bell, Read | yes | bell, read |
| No change | none | no | neither |
| Edit Bell | Bell | no | bell |
| Change the definition of `prepare` | Prepare, Bell | yes | bell |
| Add or remove `import Read` in Bell | Bell | no | bell |
| Remove the unused Read from `members.txt` | none | yes | bell |
| Change `link.rsp`, for example to `-O1 -fhost-lto` | none | no | bell, read |

`qar rcs` updates existing members and keeps unlisted ones. The
[helper](../examples/qlink/graph.py) creates a fresh archive from
[members.txt](../examples/qlink/members.txt) and replaces the published
file only after success. A link depends on the whole archive. An edit
to an unused member can therefore relink Bell while its object remains
valid. The [integration tests](../tests/test_build_systems.py) check
the generated objects and archive against a clean build.

These examples scan a fixed list of simple module filenames from the
source directory. Source and build directories may contain spaces.
For a different project, update the scanned source list, the rules and
the archive members together. After changing the compiler or SDK, use
a clean build directory. LLVQM checks the [ABI](ABI.md) when it reads
an object.

## Response files

Use `@FILE` to insert arguments at that position. The driver expands
them before command and option parsing, including `-###`, `-v`, `qlink`
and `qar`. This example keeps the entry expression as one argument.

```sh
export PATH="$PWD/bin:$PATH"
mkdir -p .lake/pair
printf '%s\n' 'examples/qlink/Read.llq examples/qlink/Prepare.llq' \
  '--entry "readPair prepare"' > ".lake/pair/my flags.rsp"
llvqm -### -S -O1 "@.lake/pair/my flags.rsp" -O2 -o .lake/pair/result.llqir
llvqm -v   -S -O1 "@.lake/pair/my flags.rsp" -O2 -o .lake/pair/result.llqir
llvqm run .lake/pair/result.llqir --samples .25,.75
```

The last level wins and the run prints `11`. Write UTF-8, use whitespace
to separate arguments, and use single quotes, double quotes or backslashes
to protect spaces. `#` is literal. There is no shell evaluation, variable
substitution or wildcard expansion. Nested `@FILE` paths, like all other
relative paths, start at the command's working directory. Use `@@name`
for a literal `@name`. Missing files, recursive includes and unmatched
quotes are diagnosed before compiling.

Declare a **persistent** file such as [link.rsp](../examples/qlink/link.rsp)
and any nested files as explicit prerequisites in the external build
system. LLVQM does not automatically include response files in its
depfiles. This lets Ninja remove a successful command's `rspfile`
without forcing another compile on every invocation.
