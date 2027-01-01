# Checking one build

From the checkout with the pinned Lean toolchain, run

```sh
python3 -I -B tools/leaf_report.py docs/lean/checklist.toml .build
```

Use a trusted, fresh output tree with module paths relative to its root.
Include that run's logs. Importing an artifact executes Lean code. Only
probe immutable outputs and dependencies from builders you trust. Install
the pinned compiler with elan beforehand. Pass each approved external
library directory with --library. The probe ignores ambient LEAN_PATH.
The report and job summary reject symlinks and special files in the
selected trees, including transitive artifacts. Do not modify these trees
while the checks run.
The tool imports each available module once in a temporary Lean file.
It resolves each suffix uniquely among that module's own constants and
calls Lean's axiom collector, the operation behind `#print axioms`.

The tab-separated columns are leaf ID, status, module, requested name,
evidence and the recorded checklist SHA. Missing artifacts, missing declarations and explicit import
probes are import-only. Ambiguity, Lean errors, failed jobs and unexpected
axioms fail. A dependency on sorryAx gives sorry. Fast-deps or enabled
debug.byAsSorry or debug.skipKernelTC markers in the build logs veto compiled status throughout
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

## Proposing job fields

Save the report to a TSV file outside the build tree. Run
`python3 -I -B tools/checklist_mark.py docs/lean/checklist.toml report.tsv --job JOB --log build.out`.
Review the diff. Only `--write` changes the checklist. Use the same job's
complete log including flags and confirm its revision covers the recorded
sources. The report echoes the checklist SHA, not an artifact digest.
Only written, clean compiled rows with empty jobs qualify. A changed
checklist identity, fast-deps marker or missing log stops the proposal.
No review fields change. Regenerate the Markdown after applying edits.

## Planning probes

Run `python3 -I -B tools/probe_plan.py BRANCH BASE` from the repository root.
Both revisions are read from Git. Deleted modules are listed separately
because the branch cannot compile them. Among changed modules, every one
outside the import closure of all other changed modules must be probed.
Those roots suffice by transitivity, so the set is minimal for changed-only
probe candidates. The planner greedily picks the most newly covered changes
per slot with deterministic ties, grouping up to 40 roots per job. This
does not optimize wall time. Use a clone with the source blobs available.

## Queue lint

Use `python3 -I -B tools/qlint.py Module.Name OtherModule` before submission.
It also accepts explicit Lean paths or a whitespace-separated list on
standard input. Every matching occurrence, including in comments and strings,
is reported with file, line and column. Missing files fail the check.

## Checking imports at a revision

Run `lake env python3 -I -B tools/probe_plan.py --check-imports BRANCH`
after building the pinned external packages. The scan reads all source
headers from the selected Git tree using the build driver's parser.
Imports must resolve to that tree, the Lean installation or an external
.olean on LEAN_PATH. Keep other checkouts and caches off LEAN_PATH.
The usual local .build and Lake project output directories are excluded.
Each unresolved pair is printed as importing module and missing name.
An unbuilt dependency or an excluded generated table also appears here.

## Memory

`python3 -I -B tools/job_summary.py JOB_DIRECTORY` scans module .log files
for GNU time maximum RSS in KiB or macOS time maximum RSS in bytes.
It reports measured peaks over 8 GiB as watch and over 11 GiB as over.
Missing measurements are unknown. Unknown and over return nonzero.
These per-process maxima do not certify the aggregate memory gate.

## Bundle audits

Run `python3 -I -B tools/bundle_audit.py pins docs/lean/checklist.toml [TIP]`
after fetching. The default is origin/bramcohen/bundle-0101e. Each changed
or unavailable recorded source prints the leaf, module, SHA and Git blob
comparison or revision error. Unwritten leaves are skipped. Matching the
source alone does not validate its imports.

`provenance BUNDLE BASE OWNER...` prints changed Lean paths whose blob at the same path matches no owner tip. Deletions require an owner tip without the path.

`dag CHECKLIST` reports missing references, cycle members, groups with no reachable leaves and assembly leaves that fail to reach sibling leaves through transitive premises. Groups are expanded through their children.

`lake [TIP]` compares tracked src modules with the src libraries in lakefile.toml at the same revision. Exact names, roots, inclusive .* and descendants-only .+ are checked. The default revision is HEAD.

`duplicates TIP ROOT...` walks the tracked import closure. It groups matching Git blobs and sources with the same digest after stripping comments and whitespace outside strings. Byte counts are measured raw file sizes, not potential savings. Review normalized matches manually since spacing affects Lean syntax. Missing local imports are listed as incomplete.

## Certificate root

Add `--closure REV MODULE FULL_NAME` to the build report to require
a clean tracked source scan by check_axiom_closure.py and a separate
compiled declaration check for the fully qualified certificate name.
Source hits or missing imports fail the check. The root result goes to
stderr and affects the exit code. Check the exit code before using a report.
The root declaration's type and premise closure still require independent review.

## Finished job summary

`python3 -I -B tools/job_summary.py JOB_DIRECTORY --summary` writes summary.md
in the current directory. Give a path after --summary to change it. Run
outside the job tree with read-only job inputs. The command combines the
leaf report, trace-matched process timings and measured module RSS. Use
--artifacts for a separate module tree and --checklist for a specific
checklist. It never submits work. A partial report returns nonzero.

## Replay inventory

Use `python3 -I -B tools/replay_notes.py --check --jobs 4` for parallel
read-only manifest and citation validation. The default stays serial.
Errors surface in manifest order. Parallel script execution is disabled.

To use a completed Markdown job summary instead of TSV, run
`python3 -I -B tools/checklist_mark.py docs/lean/checklist.toml --summary summary.md --job JOB --log build.out`.
Only the checklist leaf table emitted by job_summary.py is accepted.
The same job-log and checklist identity checks apply. Inspect the diff
before applying edits.

## Applying a reviewed proposal

For a write, supply `--write --receipt RECEIPT.json --artifacts BUILD`.
The receipt must come from the trusted builder through an authenticated
channel. It attests that the report was produced against exactly the
listed artifacts, revision, compiler settings and job log. A receipt
submitted alongside untrusted inputs cannot establish that trust. Without
such evidence, use the default dry run only.

The JSON fields are `job`, `revision` (full Git commit), `toolchain`
(contents of lean-toolchain without the newline), `debug.byAsSorry` and
`debug.skipKernelTC` (both Boolean false), `log_sha256`, `report_sha256`
and `oleans` (a map from module name to SHA-256 of its .olean file).
Use lowercase hex digests of the original bytes, including any trailing
newlines. The report digest covers either the TSV file or summary.md as
supplied. The updater compares source blobs at the recorded SHA and
build revision. It does not check whether all imported sources stayed
the same. Keep the checklist and all inputs in trusted directories.
