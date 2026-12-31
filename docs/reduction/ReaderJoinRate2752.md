# How many supporting declarations fit a reader estimate?

W21.94 tests the paper formula in FullScope2752 at 077168a8b.
Use the same 87 stage 5 rows as W21.93. Temporarily price
them as if unwritten, retaining the size labels and parents.
Keep the normal written-file charges untouched. This is a
test of a forecast with zero incremental accounting.

## Formula replay

FullScope class R prices an S declaration at 504 B and an M
at 781 B. Round each join to half with even ties. In Measure
there are 22 leaves and 20 joins, all S. In Installed there
are 22 S leaves, 21 S joins, one M leaf and one M join.
Therefore the estimates are 22·504 + 20·252 and
22·504 + 21·252 + 781 + 390 respectively.

Use the five layout passes of W21.92 on the exact 36 cited
Lean files from 113930c70. Count all explicit theorem, def,
abbrev and structure headers, including private theorems.
There are no additional lemma, instance, inductive or class
headers in this sample. The 36 files contain 114 theorems,
67 defs, 8 abbreviations and 14 structures. Cite a declaration
as named only when matched by the W21.93 theorem rule.

| Family | Units | Forecast B | Layout B | Declarations | Named | Layout B/decl | Forecast fraction |
|---|---:|---:|---:|---:|---:|---:|---:|
| Measure | 32 | 16128 | 42138 | 113 | 22 | 372.90 | 38.27% |
| Installed | 34 | 17551 | 72923 | 90 | 17 | 810.26 | 24.07% |
| Both | 66 | 33679 | 115061 | 203 | 39 | 566.80 | 29.27% |

## Support sensitivity

Let b be forecast bytes, L layout bytes, d declarations,
n named and x the fraction of unnamed declarations needed
as new support. Under equal mean bytes per declaration the
forecast covers the work exactly when

    (n + x(d − n)) L ≤ bd.

All three groups have d > n and L > 0. Subtract nL and
divide by (d − n)L. The maximum x is 23.35% for Measure,
6.39% for Installed and 12.45% pooled. The pooled fraction
implicitly allows cross-subsidy. A separate class estimate
for Installed is useful when new support is substantial.
At x = 1/4 the pooled case requires 80 declarations at
115061/203 bytes each, about 45344 B, or 11665 B above
the forecast. This difference is illustrative only.

This model makes equal cost and equal support assumptions.
Cited files include unused alternatives and code needed by
other rows. Existing support may already be charged. Support
outside the 36 modules is omitted. Actual formula inputs
use a lexical trimming proxy whereas layout retains some
indentation. Do not charge the entire difference to the
unwritten work. In particular no CPU multiplier follows.

Run python3 -I -B docs/reduction/scripts/ReaderJoinRate2752.py
to check the rows and headers against the pinned sources.
The adjacent TSV records per-pass sizes. Regenerate as
in ReaderCalibration2752 using the 36 filenames from this
TSV at 113930c70.
