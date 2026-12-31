# Vary the number of digits with the top of the sweep

Use the mixed 60 lanes of Uniform2754WorkerThreeD1Schedule2752.
Keep D, w, units, price and the sets of anchors. Vary **S**,
the number of blocks in one sweep. Apply the sparse read
lemma of AreaSweepSuffix2752. The variable grouping here
replaces its fixed-width grouping.

## Proof interface

Write N=2049−L and B=ceil(N/D). Partition [0,B) into contiguous
nonempty intervals [u,t). For each interval use

    S′=t−u,  Y0=uD,  top=min(tD,N)−1.

Every actual y<N has exactly one group with u≤⌊y/D⌋<t. Set
b=⌊y/D⌋−u. Then b<S′, Y0≤y≤top<Y0+S′D and
Y0+bD=D⌊y/D⌋. The two sides can use the same partition.
Select F and val by the containing interval as in AreaSweepSuffix.
The group of D⌊y/D⌋ is the group of y. Hence the sideAt
proof with this selection yields exactly

    FwdOK (areaFee s.m s.L s.h s.p s.Q s.I s.E (y/s.D*s.D))
      (tab (y/s.D*s.D)) s.g y s.scale ∧
    fwdOut (tab (y/s.D*s.D)) s.scale y = val y.

The tab at this anchor is Sw.F of the group sweep and digit b.
Here s is the lane template with the real side gap already set.
Use outIdx with index top−y. In goodMk supply positivity of S′,
D·(⌊2048/D⌋+S′+1)≤4098 and top<2048. The remaining bounds
and staticOK are independent of S′. Keep every group check
and the final bill comparison. In particular none of the
resource constraints below is used to justify arithmetic.

For a fixed anchor, the scalar recurrence through a stop y is
independent of group width. Induct on e≤y using the seed and
all earlier scalar rows. The read sums therefore coincide,
the distance for this digit is the same and so are units,
coefficient rounding and the scalar fee. Thus regrouping
preserves the scalar output wherever both checks pass.

## Search and model

Use S₀=17 for the short and 20 for the long lanes. Limit S′ to
2S₀ and n·max(S₀,S′) to 2048 S₀ with n=top+1. This bounds
row count and row times digit count separately at the original
maxima, sufficient for the affine memory proxy in AreaBlocks.
It gives no guarantee on actual peak memory or per-row temporaries.

Define C(0)=0. At t>0 minimize C(u) plus the two-side cost
for [u,t) over every admissible u<t. The optimal substructure
holds because each sweep starts at row zero and uses no state
from earlier groups. The original end-aligned grouping is
feasible. For each group charge in μs

    2n · 180000000/29056
    + 2n · max(0,S′−S₀) · slope
    − 55 · omittedReads(n).

Keep no speed credit for S′ below baseline. The slope of 150
μs per additional digit and row allows margin over the observed
(11.4−9.4) s / (1280·15) in AreaBlocks. The second scenario
doubles it and reoptimizes. Both extrapolate beyond the sample.

Run `python3 -I -B docs/reduction/scripts/AreaVariableWidth2752.py`.
Output SHA256
`594dfcc617c8bb7d04b74c73e04c5539d9257ecf261517ea74ab9c79a4c760aa`.

| Model | Sweeps | Rows | Omitted reads | Worker s |
|---|---:|---:|---:|---:|
| Fixed S after alignment | 1464 | 1545924 | 10702694 | 8988.249 |
| Slope 150 | 1000 | 1215380 | 8503610 | 8127.551 |
| Slope 300 | 1312 | 1418020 | 9886398 | 8914.857 |

G6.2 neutral 0 μG, +12000 B beyond AreaSweepSuffix for
interval selection and bounds, −860.697 s in the first
model or −73.392 s using the second schedule. High resource
risk. No additional source credit from fewer checks. Measure
an early wide sweep and the final full-height sweep separately
before adoption.
