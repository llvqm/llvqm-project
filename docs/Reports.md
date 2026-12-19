# Offline circuit reports

Generate a single HTML file with an ordinary build.

```sh
bin/llvqm build examples/bell.llq --target all --samples .25,.25 --report bell.html --json > bell.json
bin/llvqm verify-build bell.json
```

Open `bell.html` locally. It has no external scripts, fonts or network dependency.
The display uses English or Japanese according to browser language. A language
button switches labels in place. Device decisions, diagnostics, hashes and
candidate ranks come from the saved build. The switch between candidates changes
the inspected proposal. Only the winner's artifact appears under the device decision.
Expand the file details for its hash, readback and angle rounding records.
The exact transformation theorem, constraint checks and file checks have separate
indicators. A dash means the check is pending or unavailable.

## Trace a branch

```sh
bin/llvqm build examples/adaptive.llq --target all --budget 4 --jit \
  --samples .25,.25,.25 --path-samples .75,.25,.75,.25 --path-samples .25,.75,.25,.75 \
  --report adaptive.html --json > adaptive.json
```

This intentionally exits 1. H2 passes and keeps its bitcode. The other two
profiles reject feedback features. The report shows the original checks on the
full circuit when switching between paths `000`, `100` and `111`.
Only the first sample list participates in the optional build comparison.
Additional paths replay the original logical input for inspection.
Without simulation or additional draws you can inspect the static blocks.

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

With the three-path `adaptive.html` above, install `playwright-core@1.62.1`
in an isolated test directory. Set `NODE_PATH` to its `node_modules` and
`CHROME_BIN` to a local Chromium or Chrome executable. Run
`node tests/report_browser.cjs adaptive.html`. It tests keyboard navigation,
source jumps, path isolation, candidate selection, English and Japanese,
a 320-pixel viewport, and the absence of remote requests while offline.
