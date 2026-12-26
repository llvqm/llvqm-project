# Offline circuit reports

Generate a single HTML file with an ordinary build.

```sh
bin/llvqm build examples/bell.llq --target all --samples .25,.25 --report bell.html --json > bell.json
bin/llvqm verify-build bell.json
```

Open `bell.html` locally. It has no external scripts, fonts or network dependency.
The display uses English or Japanese according to browser language. A language
button switches labels in place. An optimizer rule without its own Japanese
sentence gets a general one. Device decisions, diagnostics, hashes and
candidate ranks come from the saved build. The switch between candidates changes
the inspected proposal. Only the winner's artifact appears under the device decision.
Expand the file details for its hash, readback and rounding summary. It includes
the number of angles checked, the number with nonzero error bounds and the
maximum absolute error bound in each unit. The build JSON retains every
rounding record. Use that JSON for rechecks.
Known diagnostics have Japanese explanations with the original message in a
disclosure. Pass history shows changed blocks and instruction counts in the
edited ranges. Full rewrite records and hashes remain in the build JSON.
The status of a [circuit family](Guide.md) carries the note that it was
recorded at build time, because `verify-build` does not check it.
The exact transformation theorem, constraint checks and file checks have separate
indicators. A dash means the check is pending or unavailable.

## Trace a branch

```sh
bin/llvqm build examples/adaptive.llq --target all --budget 4 --jit \
  --samples .25,.25,.25 --path-samples .75,.25,.75,.25 --path-samples .25,.75,.25,.75 \
  --report adaptive.html --json > adaptive.json
```

This intentionally exits 1. H2 passes and keeps its bitcode. The other two
profiles reject feedback features. The device summary reads **Partial success**
(**一部成功**), with 1 / 3 devices checked and exit code 1. Simulation or other
processing errors appear separately. The report shows the original checks on the
full circuit when switching between paths `000`, `100` and `111`.
Only the first sample list participates in the optional build comparison.
Additional paths replay the original logical input for inspection.
Without simulation or additional draws you can inspect the static blocks.

Path buttons group the public bits in the order and widths of the IR output
registers. For example, registers named `Bell` and `XX` with two bits each can
display `Bell: 11 | XX: 01`. A single default `out` register keeps the compact
bit string. A diagram label such as `M=1` is the sampled measurement value.
Public outputs can differ from these intermediate measurements.

Tab to an output or measurement and press Enter or Space. Selecting a gate,
measurement or diagnostic takes you to its source position, including the
probability and draw when available. Sparse source excerpts show only mapped
lines. The diagram displays up to 24 wires and 80 operations at a time.
Large circuits keep their original metrics and the event list.
Open the path details to see draws, branch decisions and the replay command.

```sh
bin/llvqm debug examples/adaptive.llq --samples .25,.75,.25,.75 --json > path.json
bin/llvqm report adaptive.json --debug path.json --path-samples .75,.25,.75,.25 -o replay.html
```

The standalone viewer also exits with the saved build's status. Extra debug
records must have the same checked input and bindings. They are replayed locally.
Changing a viewed path never resubmits a circuit or recompiles a device file.
Use `verify-build` with the original build JSON to recheck actual bytes.

```python
import llvqm

result = llvqm.build("examples/bell.llq", targets="all", samples=[.25,.25],
                     report="bell.html", report_paths=[[.75,.75]])
html = llvqm.render_report(result)
llvqm.write_report(result, "another.html", paths=[[.75,.75]])
```

HTML and JSON can include source excerpts, file paths, parameter values and
measurement data. Review these before sharing. Source text is embedded as escaped
data, and the page constructs text nodes without evaluating input.
An HTML snapshot is a view of its supplied data. Trust the original build and
hashes when making a release decision.

## Optional browser test

Install `playwright-core@1.62.1` in an isolated test directory. Set `NODE_PATH`
to its `node_modules` and `CHROME_BIN` to a local Chromium or Chrome executable.
With the full build dependencies installed, run the following from the source root.

```sh
folder="$(mktemp -d)"
python3.12 tests/browser_reports.py "$folder"
node tests/report_browser.cjs "$folder"
```

The suite checks keyboard navigation, source jumps, named and default outputs,
measurement values, candidate selection and English and Japanese messages.
It covers successful, mixed, failed and unverified device checks and a
separate simulation error. Pages run offline at widths down to 320 pixels.
To check just the three-path example, run `node tests/report_browser.cjs adaptive.html`.
