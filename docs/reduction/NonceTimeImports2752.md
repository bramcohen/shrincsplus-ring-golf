# System time and import frontiers across 12075 modules

| ID | Stage | Owner | Risk | Evidence | Δ μG | Δ B | Δ CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.I1 | 2 | astra-w22 | medium | Preserve reach | 0 | 0 credited | 0 |
| W22.I2 | 2 | astra-w22 | high | Recorded references | 0 | 0 credited | 0 credited |

I1 is exact for reach in the recorded graph. I2 is an alternative
screen for testing. Neither establishes semantic sufficiency of
a changed Lean file. Withdraw the schedule feasibility assumptions
of T20 and T21 following WholePressure2752 at 2f5b3b400. The
partitions are used here only to count loads.

## Direct results

The TSV generator below gives every module's old direct set,
minimal direct set preserving full existing reach, an alternative
candidate using recorded references, transitive counts, known
bytes and bytes avoided. All names are project-local. Keep
external imports, explicit import modifiers and original relative
order separately. Sorted sets in the report are not header text.

* I1 takes 24976 edges to 21712. Every closure stays identical,
  so exactly zero transitive olean bytes disappear. Simple header
  accounting falls from 890403 to 790057 B before bundling.
* I2 takes 24976 edges to 22319. Among 2152 matched archives,
  1102 qualify for the recorded-reference rule and 771 closures
  shrink. 31 had different direct sets and 1019 had an empty
  or inconsistent local demand. These and all unsampled modules
  preserve full reach. Simple headers cost 810893 B. Do not add
  either header saving to bundle or minifier credits.
* 8861 of 12075 names have a size proxy. All 2152 matched names
  use their minimum CPU record's olean size. For 6709 others
  use the first same-name archived object in sorted job order.
  These are different revisions in some cases. Missing sizes
  are marked with a dash and contribute no bytes to known sums.
  Of 18996249 old transitive occurrences 16674780 have sizes.
  Of 625437 removed occurrences 423226 have sizes. Known bytes
  removed sum to 543840687744 across separate launches, of which
  14195974928 use the matched subset. These count repeated
  mappings and are neither RSS nor physical disk I/O.
* On WF364's fixed partition, only B164 loses any transitive
  bundles. Known bytes go from 2329595811280 to 2329594596824.
  Just 1214456 B disappear, 760296 from matched names. With
  projected-byte slopes below, this is about 0.00027–0.00086
  CPU seconds. There is no material bundled credit. Mixing
  unrelated chains in one file can restore almost every load.
  The next useful design is to partition by required imports.

## Why the sets are minimal under the stated constraints

Work in topological order with dependencies first. For a required
set D choose its latest member, remove that member and everything
reachable from it, then repeat until empty. A selected member
cannot be covered by an earlier one. No later member of D can
cover it either, since every skipped later member is itself
covered by an earlier selection in this algorithm. Thus each
selection is mandatory among subsets of D covering D. Together
they suffice. In I1 use the direct predecessors as D. Induction
shows preserved reach, and any predecessor not covered by
another predecessor must be directly imported to preserve reach
without introducing new ancestors.

For I2 take the project names of constant references in archived
ilean metadata, excluding the current module. Require agreement
of direct project imports and nonempty demand contained in the
old closure. Otherwise require the entire old closure. Apply the
same rule using the already reduced ancestors of each candidate.
This guarantees coverage of the specified names without adding
old nonancestors. It may add a direct import when a retained
client needs an old ancestor no longer forwarded by an edited
parent. All new edges expand to old paths. Hence a previously
ordered partition remains acyclic. Recompute bundled reach
after contraction. The calculation compares sums of member
sizes, since rebuilt bundled oleans do not exist.

The minimality claim for I2 is relative to the recorded demand
and choices from that demand. Lean can use instances, tactics,
attributes, syntax, notation or generated declarations absent
from the reference list. The archive also predates edits. A
different intermediate module could cover two references with
one import while adding many unwanted ancestors. No exact
semantic minimum follows. Require queued client builds and
kernel replay before adopting any pruning.

## What the system counters say

Use the 5872 matched records of NonceTimeRepeat2752 at 840261128.
The median is 3.68 user and 6.80 system seconds, with 6510075904
resident bytes, 476976.5 page reclaims, 436 page faults and
185201.5 involuntary switches. Block input operations are zero
throughout. This does not exclude file-backed page-ins. There
is no count of mmap calls or time spent in them. Do not equate
mapping lengths, minor faults or RSS with time spent reading.

For each predictor fit system seconds by least squares with an
intercept. The entries below are R². Within a group subtract its
mean from both coordinates before fitting the common slope.

| Predictor | All | Within group | Group |
|---|---:|---:|---|
| Page reclaims | 0.0025 | 0.0153 | module and trace |
| Page faults | 0.0056 | 0.0122 | module and trace |
| Involuntary switches | 0.4506 | 0.0759 | module and trace |
| Direct count | 0.00245 | 0.00423 | job |
| Transitive count | 0.03301 | 0.02387 | job |
| Known transitive GiB | 0.01463 | 0.01580 | job |

There are 1233 repeated module-trace groups containing 3549
records. Holding the trace fixed, the first three predictors
together give R² 0.0904. The median system cost at minimum
versus maximum total CPU within these groups is 6.28 vs 7.37 s.
Scheduling effects are plausible. These are associations, and
longer runs also permit more switches. Fault counts alone do
not explain much variation. No claim that page mapping is cheap
follows from low variation around a common baseline.

The last three predictors use the projected graph, not archived
exact transitive imports. Their joint within-job R² is 0.0292.
The byte slope in seconds per GiB is −0.528 pooled, +0.759
within jobs or +0.240 controlling also for both counts within
jobs. Applying the two positive slopes to the unbundled I2
difference would give about 122–385 seconds. The sign reversal
and the bundle result both argue against banking this. Keep
system CPU in the two-worker budget.

## Reproduction

1. Use the repeated-record text of NonceTimeRepeat2752, written
   from its report variable with LF, SHA256
   `b00ec0388dada517020a444ceda50b4d42dbaec354d688f616c6cea4b92f298f`.
   Run `python3 -I -B docs/reduction/scripts/NonceTimeCounters2752.py repeated BUILDS > metrics`.
2. Run `python3 -I -B docs/reduction/scripts/NonceTimeImports2752.py JOBS MANIFEST BUILDS --shard WT_SCRIPTS add.tsv metrics imports22.tsv Fresh.364.tsv`
   with NonceTimeSpan inputs and a fresh output path. The report
   SHA256 is `2eae5e1e7d0109952dc58d2c02c4b8261f21b049b215a877b225f06f6e6ffab0`.
3. Run `python3 -I -B docs/reduction/scripts/NonceTimeFit2752.py metrics imports22.tsv`
   with NumPy. These are static archive and graph calculations.
   No Lean command, dependency probe or build was run.
