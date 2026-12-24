# Contributing

- Start at [docs/CHECKLIST.md](docs/CHECKLIST.md) and follow its "How to work on this" section: update
  the document that describes a change in the same commit, and send new to-do items to the project
  lead through the coordination issue rather than adding them to the checklist.
- Work on a branch or a fork and open a pull request against `main`.
- Every module must build with `tools/build.py` (or Lake) on the pinned toolchain and
  dependencies, with no `sorry`, no new `axiom`, no `native_decide`, and no axioms beyond
  `propext`, `Classical.choice` and `Quot.sound`.
- Put new modules in `src/` with the file name equal to the module name, and regenerate the
  `globs` list in `lakefile.toml` with `python3 tools/build.py --lake-globs`.
- Do not edit `src/ShrincsGolf.lean`, `src/ShrincsGolf/` or `src/ShrincsGolfCandidate/`: they
  are unchanged copies of shrincs.golf files at the pinned commit. Update them only together with
  the VCVio and riscv-zkvm pins in `lakefile.toml` and `lake-manifest.json`.
- Generated Lean files must be reproducible: commit the generator under `generators/`, keep its
  small inputs under `data/` (or document large ones in `data/README.md`), and name both in the
  module header.
- Write plain commit messages without attribution footers or co-author trailers.
