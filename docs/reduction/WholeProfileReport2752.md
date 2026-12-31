# Estimating checking work from WB360 profiles

Use the three single-target jobs at `476ba3f8dbcbc04c7524d234b3771dd2a982f54b`.
From the census branch run

```
python3 -I -B docs/reduction/scripts/WholeProfileReport2752.py JOB003 JOB032 JOB009
```

Supply directories in that order. The report uses WholePilotReport2752.py
to check the profiled source hashes, job status, output files, process
statistics and standard axiom reports. The latter go to stderr. The table
goes to stdout. For inspection only, pass `--logs` and one or more module
log files instead. This bypasses validation. Use `--self-test` for parser
fixtures. No queue observations enter this note.

## What the columns measure

The [Lean 4.33.1 timer](https://github.com/leanprover/lean4/blob/v4.33.1/src/library/time_task.cpp#L52-L75)
adds every timed event to its category, subtracting nested inclusive
time from the parent on the same thread. The threshold affects individual
reports only. Read one cumulative footer per module, converting ms to s.
[Formatting](https://github.com/leanprover/lean4/blob/v4.33.1/src/util/timeit.cpp)
rounds to three significant digits. Aggregation occurs before rounding.
There is no attribution to the original files within a bundle.

K is exclusive type checking time from the declaration addition path
(Lean/AddDecl.lean around line 184). E is exclusive elaboration time.
Other profiled categories, including any blocked time, remain separate.
K/(K+E) compares those two categories alone. For example K=1, E=1 and
another 8 seconds of work give a half for that ratio but only a tenth
for the share of a ten-second body. Using a half to price replay there
would overcharge by a factor of five.

For comparison to plain jobs, C = max(0,user−3) + max(0,sys−6.40)
is a startup-adjusted CPU proxy. K/C divides an elapsed timer by CPU
seconds. It can exceed one under contention or poor startup subtraction.
Report NA for a zero denominator. Do not infer CPU by adding elapsed
timers across workers. Compare matched plain and profiled C, wall and
peak observations before accepting any proxy. Rerun materially perturbed
or anomalous pairs. The experiment does not time the comparator.

## From three jobs to a sensitivity calculation

Partition the retained closure once. Separate mandatory singletons,
missing or failed certificates (including C and E replacements), and
new glue from ordinary bundles. For ordinary bundles use member counts
as an explicit matching assumption. Assign to the nearest of 17, 40,
72 members, breaking ties toward the smaller count. Keep the body CPU
of each group B_i from the same scheduling model, excluding all launches.
For one-worker pilots with comparable clocks use r_i = K_i/C_i on the
profiled job. Assume the fraction transfers to plain work within group i.
Then ordinary checking seconds are estimated by Σ B_i r_i. Repeat with
all ordinary work at the lowest and highest observed ratio. These are
scenarios, not statistical bounds. Report group weights and unmatched
body CPU. If a group lacks a usable measurement keep its term unknown.

For each excluded class j with body H_j add H_j q_j, using its own
profile or independent sensitivities q_j = 0, 0.5, 1. A missing body
cost stays symbolic. The resulting K estimates one checking pass.

## Single kernel pass in the packaged submission

The lead's 05:53 UTC instruction on 31 December moves the kernel pass
to the comparator at packaging. All development builds retain kernel
checking and axiom probes. For each group with development body CPU B
and estimated checking CPU K, model packaged build body as B−K. Model
the comparator body as K/ρ CPU seconds for relative checking speed ρ,
plus its own fixed and per-declaration overhead. Use only calibrated
CPU equivalents here. An elapsed timer above B invalidates that proxy.
Do not use the elaboration category alone for B−K, which also covers
unprofiled work. Measure any packaging-dependent changes separately.

At equal speed (B−K)+K=B. For example B=100 and K=30 means 70
build seconds and 30 replay seconds before overhead. Charging the
whole 100 plus another 30 double counts the pass. Different effective
parallelism still matters. With separate serial phases, build body
parallelism u and comparator parallelism v, elapsed body time is
(B−K)/u + K/(ρv). Against B/u the difference is K(1/(ρv)−1/u).
In particular u=2, v=ρ=1 costs K/2 extra elapsed seconds despite
no increase in body CPU. Add build launches, export, comparator
loading and traversal once. The three pilots cannot identify ρ,
u, v or heavy fractions. Reprice any earlier two-pass assumption
using this split before claiming a wall budget.

## Follow-up jobs

For the four jobs from `1ff9d29b20e154cc76bd17e7d32741b153efe380` use

```
python3 -I -B docs/reduction/scripts/WholeBatchReport2752.py CONTRACT GUARD SHAPE WALK
```

Arguments are job directories in that order. Use a dash to inspect
a partial batch. Missing or invalid rows make the command exit
unsuccessfully but leave valid rows visible. The same validation
applies, including nonempty olean and exact probe counts. Body and
RSS deltas are observation minus prediction. A separate flag marks
RSS at or above the decimal 10 GB threshold. The last three columns
are absolute elapsed K errors against zero, half and all of clipped
CPU. None is a direct comparator measurement. See WholeBatch2752
on the batch branch for transfer assumptions and their alternatives.
