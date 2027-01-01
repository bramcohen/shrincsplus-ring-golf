# Checking one build

From the checkout with the pinned Lean toolchain, run

```sh
python3 -I -B tools/leaf_report.py docs/lean/checklist.toml .build
```

Use a trusted, fresh output tree with module paths relative to its root.
Include that run's logs. Set LEAN_PATH for external dependencies only.
The tool imports each available module once in a temporary Lean file.
It resolves each suffix uniquely among that module's own constants and
calls Lean's axiom collector, the operation behind `#print axioms`.

The tab-separated columns are leaf ID, status, module, requested name and
evidence. Missing artifacts, missing declarations and explicit import
probes are import-only. Ambiguity, Lean errors, failed jobs and unexpected
axioms fail. A dependency on sorryAx gives sorry. Fast-deps or enabled
debug.byAsSorry markers in the build logs veto compiled status throughout
the tree, even for clean declarations. Keep the logs because a proof term
unaffected by this option cannot reveal the compiler flags. Log extensions
are .log, .txt, .out, .err, .json and .jsonl.

Exit status is zero only for an all-compiled report. This checks declaration
presence and axiom dependencies. It does not certify the statement, the
revision of the artifact, independent review or the competition gates.

## Checking recorded names

From the repository root with the recorded Git history available, run
`python3 -I -B tools/leaf_report.py --check-names docs/lean/checklist.toml`.
This reads Git objects without switching branches. It skips unwritten leaves
and prints leaf ID, SHA, module, requested name and reason for each mismatch
or unavailable revision. Any such row gives a nonzero exit.

This is a lexical check of conventional single-line declaration headers
and namespace scopes, ignoring comments and strings. Generated declarations,
structure projections and unusual syntax may require manual review. A name
match alone gives no build credit.

## Module timings

Add `--timings PATH` pointing to the same job's buildq log directory
with build.out, MANIFEST.tsv and module .trace and .log files. This appends
measured process CPU (user plus system) and wall seconds from GNU or host
time output. A dash means unavailable. Measurements require matching trace
receipts, build state and no reported failure or probe. The same module
may appear on several leaves. Count it once. These are whole Lean process
measurements, including startup and imports, not isolated proof costs or
a two-worker schedule estimate.
