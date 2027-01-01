# Reader reference costs for unwritten Lean

W21.92 is calibration only. Incremental charge zero in all
three columns. Do not charge these modules again.

## Which rate to use

Match the proof operation before matching the section number.
Each group has four purposively chosen modules. Use the
ratio of totals for a comparable mix. Individual rates vary
with the size of a file sharing one launch. One paper step
may require several Lean theorems or only a term in another
proof. Estimate declarations first. The byte and theorem
rates predict the same CPU quantity, so use one at a time.

* Assembly fits §1.1 and §1.7 supplier composition and
  §5.1–3 or §4.7 record wiring. Route is a long combined
  file. Without it the three smaller interfaces cost
  31.08/11 = 2.825 CPU s per theorem and 31.08/12.313 =
  2.524 per KB. Use that case when estimating isolated files.
* Cache fits §2.2 local saved state, scan, update and list
  order proofs. Its 1.25–1.59 GB RSS is distinct from the
  heavier reader context. For physical cache transfer in a
  large environment use Compare. The clipped zero in Cache
  cannot price new proofs. Keep full cost for these files.
* Law fits §4.1–3 coordinate laws, exterior conditioning,
  fibre and expectation identities and §9.1 mass transport.
  A single conditional law may require the whole module.
* Count fits §4.4 live fee arithmetic, §5.4–5 collision
  counts and service charges and §9.5 probe budgets.
  Use Law for distributional premises of those arguments.
* Read fits §4.5 issued lookups, §5.6–8 common ticket
  decoding and verifier fields, §8.2–5 reached agreement,
  ring fields and paid visits. Use Count for numerical
  payment bounds and Assembly for the resulting interface.
* Compare fits §2.4–5, §9.2–4 and §9.6–7 when transferring
  equality of physical fields, comparing headers or joining
  local gates. Repeated sampling arguments belong in Law.

## Observed class totals

RSS is the largest per-process maximum in bytes. It does
not forecast simultaneous resident memory. Clipped CPU is
the sum of max(user−3,0) + max(sys−6.40,0) per module for
comparison with models that price launches separately.
It is a sensitivity, with no measured marginal time.
Full CPU includes launches and uses user plus system.

| Class | Theorems | Defs | Raw B | B/theorem | CPU s | Clipped s | RSS B |
|---|---:|---:|---:|---:|---:|---:|---:|
| Assembly | 31 | 26 | 31059 | 1001.9 | 43.32 | 5.72 | 7013138432 |
| Cache | 17 | 8 | 10597 | 623.4 | 9.37 | 0 | 1583038464 |
| Compare | 18 | 14 | 11451 | 636.2 | 39.37 | 2.41 | 7012646912 |
| Count | 26 | 13 | 14752 | 567.4 | 43.88 | 6.28 | 7043678208 |
| Law | 11 | 11 | 11144 | 1013.1 | 40.39 | 3.55 | 6953287680 |
| Read | 20 | 11 | 13839 | 692.0 | 42.36 | 4.76 | 7034503168 |
| All | 123 | 83 | 92842 | 754.8 | 218.69 | 22.72 | 7043678208 |

## Rate spread

Each entry gives pooled / minimum / median / maximum.
The last three use one rate per module. KB means 1000
source bytes with comments and whitespace included.

| Class | CPU s/theorem | CPU s/KB | Clipped s/theorem | Clipped s/KB |
|---|---:|---:|---:|---:|
| Assembly | 1.397 / 0.612 / 2.730 / 3.483 | 1.395 / 0.653 / 2.383 / 2.918 | 0.185 / 0.142 / 0.224 / 0.350 | 0.184 / 0.151 / 0.217 / 0.256 |
| Cache | 0.551 / 0.314 / 0.568 / 1.450 | 0.884 / 0.651 / 0.950 / 1.097 | 0.000 / 0.000 / 0.000 / 0.000 | 0.000 / 0.000 / 0.000 / 0.000 |
| Compare | 2.187 / 1.513 / 2.142 / 4.835 | 3.438 / 2.436 / 3.805 / 5.338 | 0.134 / 0.053 / 0.154 / 0.195 | 0.210 / 0.086 / 0.204 / 0.409 |
| Count | 1.688 / 0.654 / 3.025 / 5.990 | 2.975 / 1.644 / 3.749 / 5.398 | 0.242 / 0.101 / 0.283 / 1.290 | 0.426 / 0.246 / 0.425 / 0.954 |
| Law | 3.672 / 1.960 / 4.519 / 8.800 | 3.624 / 2.795 / 3.742 / 4.477 | 0.323 / 0.060 / 0.340 / 0.625 | 0.319 / 0.019 / 0.329 / 0.699 |
| Read | 2.118 / 0.820 / 3.324 / 9.860 | 3.061 / 1.342 / 4.845 / 5.946 | 0.238 / 0.037 / 0.414 / 0.797 | 0.344 / 0.060 / 0.395 / 1.205 |
| All | 1.778 / 0.314 / 2.594 / 9.860 | 2.356 / 0.651 / 2.857 / 5.946 | 0.185 / 0.000 / 0.184 / 1.290 | 0.245 / 0.000 / 0.250 / 1.205 |

## Timed sample

Prefix each suffix with Uniform2752Reader. The queue job
timestamp and module locate the evidence. Require state
build in MANIFEST.tsv, matching source SHA-256, an olean
and a single time record with RSS in the module log.
Exclude error and sorry logs. Count explicit theorem and
lemma declarations together, def separately, including
private and noncomputable forms. Structures and generated
declarations are excluded. Each KB includes all source.
This sample measures existing modules across seven jobs,
without any claim of independent build conditions.

| Class | Suffix | Job | Raw B | Thm | Def | User s | Sys s | RSS B | CPU s/thm | CPU s/KB |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Assembly | RiskApply | 20261230T032918 | 4115 | 3 | 0 | 3.61 | 6.84 | 6944030720 | 3.483 | 2.539 |
| Assembly | RiskRestore | 20261230T032918 | 4768 | 5 | 2 | 3.59 | 7.03 | 6967853056 | 2.124 | 2.227 |
| Assembly | RiskStages | 20261230T032918 | 3430 | 3 | 7 | 3.44 | 6.57 | 6956515328 | 3.337 | 2.918 |
| Assembly | Route | 20261230T032918 | 18746 | 20 | 17 | 5.01 | 7.23 | 7013138432 | 0.612 | 0.653 |
| Cache | IssueCache | 20261230T011552 | 1923 | 3 | 3 | 0.80 | 1.31 | 1247395840 | 0.703 | 1.097 |
| Cache | IssueChain | 20261230T011552 | 3317 | 5 | 0 | 0.86 | 1.30 | 1256800256 | 0.432 | 0.651 |
| Cache | IssueLoop | 20261230T011552 | 2726 | 2 | 0 | 1.14 | 1.76 | 1583038464 | 1.450 | 1.064 |
| Cache | IssueStrip | 20261230T011552 | 2631 | 7 | 5 | 0.93 | 1.27 | 1260830720 | 0.314 | 0.836 |
| Compare | MatchProduct | 20261230T171115 | 1977 | 2 | 0 | 3.25 | 6.42 | 6946193408 | 4.835 | 4.891 |
| Compare | PhysicalGates | 20261230T005403 | 3839 | 6 | 7 | 3.44 | 7.00 | 7012646912 | 1.740 | 2.719 |
| Compare | PhysicalLower | 20261230T005403 | 1907 | 4 | 2 | 3.69 | 6.49 | 6942949376 | 2.545 | 5.338 |
| Compare | PhysicalUpper | 20261230T005403 | 3728 | 6 | 5 | 3.32 | 5.76 | 6474989568 | 1.513 | 2.436 |
| Count | MarkerService | 20261230T014650 | 2703 | 2 | 2 | 3.87 | 8.11 | 6934691840 | 5.990 | 4.432 |
| Count | Nonce | 20261230T171115 | 6757 | 17 | 4 | 4.06 | 7.05 | 7043678208 | 0.654 | 1.644 |
| Count | RiskCount | 20261230T032918 | 1958 | 4 | 4 | 3.65 | 6.92 | 6952894464 | 2.642 | 5.398 |
| Count | RiskException | 20261230T032918 | 3334 | 3 | 3 | 3.41 | 6.81 | 6958317568 | 3.407 | 3.065 |
| Law | CoordinateLaw | 20261230T032918 | 2488 | 3 | 3 | 3.74 | 7.40 | 6944751616 | 3.713 | 4.477 |
| Law | FibreLaw | 20261230T171115 | 3148 | 1 | 4 | 3.06 | 5.74 | 6953287680 | 8.800 | 2.795 |
| Law | JointMean | 20261230T171115 | 2561 | 2 | 2 | 3.80 | 6.85 | 6945734656 | 5.325 | 4.159 |
| Law | TagLaw | 20261230T013308 | 2947 | 5 | 2 | 3.50 | 6.30 | 6489161728 | 1.960 | 3.325 |
| Read | Agreement | 20261230T171115 | 1680 | 1 | 0 | 3.43 | 6.43 | 6940426240 | 9.860 | 5.869 |
| Read | DeepRead | 20261230T171115 | 2845 | 4 | 0 | 3.72 | 7.15 | 7034503168 | 2.718 | 3.821 |
| Read | MarkerQuery | 20261230T014650 | 1983 | 3 | 1 | 3.95 | 7.84 | 6954188800 | 3.930 | 5.946 |
| Read | Ticket | 20261230T032701 | 7331 | 12 | 10 | 3.41 | 6.43 | 6948634624 | 0.820 | 1.342 |

Run python3 -I -B docs/reduction/scripts/ReaderCalibration2752.py
to reproduce the tables from the adjacent TSV. Supply the
queue builds directory as the first argument to verify
all raw records against the manifests, sources and logs.
Minified sizes await the per-module table.

## Matched-source layout baseline

This extends W21.92, still zero incremental charges. Of
the 24 timed sources, 14 had byte-identical counterparts
in the minifier input snapshot. The other ten were
IssueCache, IssueChain, IssueLoop, IssueStrip, MatchProduct,
Nonce, FibreLaw, JointMean, Agreement and DeepRead.
To have one consistent denominator across the whole sample,
apply the same five text passes to the original queue bytes
for all 24. Use the SHA-256 column above via the adjacent
ReaderCalibration2752.tsv to identify the sources.

For reproduction copy those modules to a fresh input
directory, retaining their Lean filenames. The project
minify.py used here has SHA-256
2bf34e5ebaa19eed11206193847747573b8d4241601cea2081c4e07341f3cd75.
Use the following invocation with paths substituted.

~~~sh
python3 -I -B minify.py input output --passes comments,docs,trail,blank,indent --stats ReaderCalibrationLayout2752.tsv
~~~

The original 92842 B become 87318 after removing docs,
86963 after blank lines and 85197 after indentation.
No other passes are included. Per-module sizes at each
step are in scripts/ReaderCalibrationLayout2752.tsv.
Run the adjacent Python script to regenerate this table.

| Class | Raw B | Layout B | Ratio | Layout B/thm | CPU s/layout KB | File min / median / max |
|---|---:|---:|---:|---:|---:|---|
| Assembly | 31059 | 28770 | 0.9263 | 928.1 | 1.506 | 0.707 / 2.577 / 3.094 |
| Cache | 10597 | 9399 | 0.8869 | 552.9 | 0.997 | 0.710 / 1.084 / 1.269 |
| Compare | 11451 | 10361 | 0.9048 | 575.6 | 3.800 | 2.640 / 4.256 / 6.067 |
| Count | 14752 | 13550 | 0.9185 | 521.2 | 3.238 | 1.720 / 4.174 / 6.414 |
| Law | 11144 | 10245 | 0.9193 | 931.4 | 3.942 | 3.002 / 4.117 / 4.835 |
| Read | 13839 | 12872 | 0.9301 | 643.6 | 3.291 | 1.432 / 5.279 / 6.461 |
| All | 92842 | 85197 | 0.9177 | 692.7 | 2.567 | 0.707 / 3.048 / 6.461 |

These figures reuse observed CPU for the original build.
Only the size denominator changes. No validation of the
transformed sources or claim of CPU savings is implied.
Keep this five-pass reference separate from any project
table including additional passes.

## Project table reconciliation

The per-module inventory has 10195 rows and SHA-256
58ecbfc97fa9346e151b6eecd47fb97c04f60606f3b00b5c9b37a741b2d75c71.
No row has a Reader or Uniform2752Reader prefix. Thus
none of the 24 timed files has an observed project pruning
ratio. Presence in the input source directory alone does
not establish membership in this closure. Missing files
cannot receive a zero size. For requested live proof units
take the pre-layout size equal to the measured input size,
then use the matched five passes above.

For a separate comparison take all 1102 Uniform2752 modules
with positive bytes after dead declaration removal and
rewiring. Compare only the five subsequent passes. The
first column below is the input to comment removal.

| Cohort | Input B | Comments | Docs | Trail | Blank | Indent |
|---|---:|---:|---:|---:|---:|---:|
| 24 measured | 92842 | 92842 | 87318 | 87318 | 86963 | 85197 |
| 1102 survivors | 16085570 | 16075988 | 15193978 | 15193486 | 15174636 | 14759387 |

The project comparison fraction 14759387/16085570 gives
85188 B on the measured input after rounding. This close
aggregate match gives no individual guarantee. Keep the
direct 85197 B, 692.7 B per theorem or 364.1 B per header
for the 234 FullScope headers in W21.95. Original timing
per layout KB remains 2.567 s. No additional discount is
applied to the trimmed FullScope proxy.

Run python3 -I -B docs/reduction/scripts/ReaderPerModule2752.py
with permodule.tsv to check membership and both pass totals.
This completes the size restatement for W21.92, at zero
additional charge.

## Inventory refresh for W21.92 and W21.99

ReaderPerModule2752.py also accepts the later inventory with SHA-256
2dc76993f1a6d0f5b3996d65f1b9aef3df63cda49fa9963b770cce7d545ef1ae.
It checks all 30 measured names against the same 10195-module scope.
None occurs. The 1102 surviving Uniform2752 files now have the
following pass totals in the order above.

| Cohort | Input B | Comments | Docs | Trail | Blank | Indent |
|---|---:|---:|---:|---:|---:|---:|
| 1102 survivors | 16068460 | 16058878 | 15176868 | 15176376 | 15157526 | 14742277 |
| 30 measured | 148672 | 148444 | 140104 | 140068 | 139610 | 136727 |

Every control total fell by 17110 B. The original comparison
on 92842 B now rounds to 85179 B. The direct 24-file measurement
is unchanged at 85197 B. This is an inventory check with no
change to either census row.

Recompute the layout table with scripts/ReaderCalibrationLayout2752.py.

## Individual reports in the historical samples

For W21.92 and W21.99 run scripts/ReaderSampleLogs2752.py with
python3 -I -B and the queue builds directory. This matches
manifest digests, source bytes, trace files and nonempty oleans
for all 30 selected observations. SHA-256 over the concatenated
binary SHA-256 log digests in original then extra TSV order is
ee4015b304ab129d73b45cbcab0e27877db5667b861cca4f31f1627e141d8f36.

The original 24 files have 123 theorems and no individual report
commands. The six added files have 33 theorems, 30 commands and
30 matching reports using only standard axioms. The three extra
declarations without individual commands are ringQuery_val,
hit_live and deleted_background in ReaderMiddleGate2752. The
ReaderReleaseTrace2752 observation is the successful 015944
version. Earlier failed versions are outside this sample.
These records support historical timing. They supply no
individual axiom report for the remaining 126 theorems.
