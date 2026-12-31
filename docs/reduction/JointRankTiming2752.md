# Before a profile generator (6.2.2.13)

Run python3 -I -B docs/reduction/scripts/JointParallelRanks2752.py.
The sha256 covers stdout. All 16064 loss counts agree exactly with
the scalar reference on the four real books, including repeated
words. Counts are in target run order, 134,180,375,315 runs.

## Kernel proxy

An isolated small synthetic Lean file used n=2025, z=(2^(16n)−1)/65537
with natural division, and targets 1297*(j+1), starting j at zero.
Build four columns and U as in JointParallelRanks. Iterate over
columns, appending the existing intersections AND the new less mask
to the existing list, starting with [U]. Map remainder mod 65535.
The loss-only test sums all sixteen entries and then all targets.
The full test instead sums, for each target, sixteen required masks
and five starts, the two terms A+B from JointWordLaw. It uses
List.range, map, foldl and getD on the sixteen counts. For each
sample check that this scalar sum is positive with decide +kernel
and profiler true. This forces natural arithmetic but is not a
proof of the production generator or a measurement of Core.masks.

| Targets | Kernel type checking | Proxy per 1004 |
|---:|---:|---:|
| 32 losses only | 106 ms | 3.33 s |
| 4 full | 150 ms | 37.65 s |
| 8 full | 305 ms | 38.28 s |
| 16 full | 655 ms | 41.10 s |
| 32 full | 1350 ms | 42.36 s |

One process with 32 loss-only and 8,16,32 full samples peaked at
683933696 resident bytes. The separate loss-only sample peaked at
443088896. Take 38–43 kernel seconds for one full expansion as a
planning estimate, excluding run grouping, profile coalescing,
matrix arithmetic, equality proofs and cache effects. Charging
an expansion per support key would be much worse. Scalar profile
assembly dominates the estimate. Avoid any production generator
until a sharing or cheaper evaluation strategy is chosen.
