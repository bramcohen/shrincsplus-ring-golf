# Wider Late with regenerated witnesses

Use [LateLeastFrame2752](LateLeastFrame2752.md) for the common bank
and the 22 high direct loads, and [LateLeastPlan2752](LateLeastPlan2752.md)
for the weighted projection. Keep the physical lemmas and the current
incomplete proof. No assumption removes the shared Heavy/Late/low
dependencies. In particular retain satDirect and pooled_split.

## RT-14b inventory

Source 23bac364036feb0ddd7edc2f722462835f25f7e6 with packer
9827e241a3f2d25f0b2534c849b8c5f6a145e379. I reproduced 52430094
R4 and 45097338 R1 bytes for the reduced certificate and Images2752,
with the four RT-14b declaration roots. For per-module sizes use
the S2 command of SizeCombined2752 with venue mode and stop after
load_stage_sources on stage_r1, before make_plan. Export the JSON
object mapping m to len(bodies[m]) for m in bodies. Pass its path
to python3 -I -B docs/reduction/scripts/LateLeastPrice2752.py.
The old families are counted only where their data or declarations
would be replaced. Global R1 names are frozen for this estimate.

| Family | Modules | R1 body bytes |
|---|---:|---:|
| LateDirectFrames | 22 | 1522259 |
| LateDirectTables | 1 | 581792 |
| LateWeightedShareR | 50 | 576644 |
| ChainLateProofDpSharedCheck | 24 | 107942 |
| ChainLateProofDpSharedRows | 1 | 63457 |
| Combined | 98 | 2852094 |

These are alternative prices inside the 5345481 R1 body bytes
of Wider Late. They replace the previous fraction-of-family estimate.
Do not stack this with RP-2, a frame cut, directed mantissas, shared
recipes or pending changes to the same rows. The smaller low callers,
proof files for the 22 high loads, Six prices, exact prefix lemmas,
rank trees and the incomplete provider are retained. Count no
additional primary or shared bytes for them.

## Risk and trade

Use the consolidated screen of #629 comment 8296159457, treating
42286924/45097338 as a marginal packed ratio only for planning.
Subtract 0.40/0.60/0.80 decimal MB **packed** for all replacement
source, including the layout and all declarations. These are cost
scenarios, not measurements. For example the midpoint could allocate
0.10 MB to layout and constants, 0.20 MB to native generation,
0.15 MB to staged checks and dispatch, and 0.15 MB to the remaining
price and proof glue. A requirement to keep a large old supplier
must be charged separately. For the coarser rows assume removal of
38 packed bytes per retired stage and 220 per retired group from
the allowance. If a generic fold removes those wrappers for every
variant, give the coarser schedules zero incremental byte credit.

| Plans | Packed saving low / middle / high, B | Local μG change from the projection allowance | Late μG upper, rounded up |
|---:|---|---:|---:|
| 50 | 1874354 / 2074354 / 2274354 | −0.4544 | 1142.056 |
| 40 | 1889246 / 2089246 / 2289246 | +27.1323 | 1169.643 |
| 32 | 1901494 / 2101494 / 2301494 | +81.6762 | 1224.187 |

Prefer 50. The gross model is 2674354 packed bytes, with 1972928
in frames and bank alone. The latter two schedules save only 14892
and 27140 additional modeled bytes and use the same slack as other
late and retained trades. Even before tightening the joint allowance,
50 stays under the existing late charge. Book zero outer increase
for 50. The 24-plan variant needs +606.8653 local μG and exceeds
the proposed coupled allocation. Do not include it in the plan.

Lean risk is high. The central dependency is the ability to emit
literal arrays without adding unfolding to the checked kernel path.
Use only the existing proof boundary and the original thresholds.
If only the projection regenerator works, its gross ceiling is
the difference of the two gross amounts above, before its own costs.
Retaining either original data provider invalidates the corresponding
credit. Later compaction of these same inputs requires repricing.
No packed reduction, security adjustment or kernel fit is claimed
as validated here.
