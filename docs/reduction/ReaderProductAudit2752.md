# Audit of the five Product papers

Reviewed ProductSupport, ProductQuota, ProductGuard, ProductMerge and
ProductLeaf at cf3e2ef1b60bfa375fdc3030d7e8b01b438633d8. The four
Lean sources ending in ProductStore, ProductPairsV2, ProductCellCommon
and ChainCompactMixRoute agree with main cee444f0a. The verdicts concern
the stated mathematical implications. The finite checks are independent
diagnostics. No Lean build, physical comparison or new saving is claimed.

| Claim | Verdict | Reason or restriction |
|---|---|---|
| Support, room_le and projected | Pass | The cap gives room for the remainder. The four new counts sum to k+x+y+t+l because exits do not underflow. The live bound and total give the two center bounds. |
| Support, date restrictions | Pass | At date 0 both x and h vanish, and at date 1 h vanishes. The successors at 3 and 11 are unrestricted within the cap. At dates 4 through 10 the selected endpoint is exactly zero or all remaining room. |
| Support, rank_unique | Pass | With residual budget n, digit a occupies a half-open interval starting at skip(d+1,n,a) of length C(n−a+d,d). Pascal gives the next start or the final upper bound. The four disjoint digit intervals recover k,x,y,h in sequence, then cancellation recovers w. |
| Quota, fraction and quota_ok | Pass | For nonnegative rationals the numerator survives conversion to Nat. Each denominator is positive. Each filter in checkQuotaRow finds one fraction, and analyticQuotaU_nonneg has exactly the stated q and width bounds. |
| Quota, quota_seen | Pass | The only s dependence in tauIdx factors through max(1,⌊s/2⌋). Applying this to twice its value fixes it. On the supported domain use 2≤q and s≤q to bound the table index. rawOffersExact takes the indicated minimum before mixing and discards zero numerators. |
| Quota, early and early_cost | Pass as an inequality | Zero is absorbing. At positive r the first clamp of r+v only lowers the argument. The final clamp is monotone. AntiLane reverses this order on bounded lanes, then nonnegative edge weights preserve the bound. At (48,1,−1) the two indices are 47 and 48. |
| Guard, mass and arrival_mass | Pass | Every old coefficient contributes 79872 times itself, including bucket four. Multiplication over the three replicate lists gives the claimed exponent. |
| Guard, same_blocked and flat_guard | Pass | Successive natural subtractions combine into subtraction of a sum. Support gives w≤n, so h+w+(n−w)=n+h. With five equal reads the numerator is z times the mass. The denominator is that same positive mass times 2^204. Cancellation works before rounding. |
| Guard, counts | Pass on the forty cells | For c≥3 sum C(c−k+3,3) over k=0,…,3 and add min(c,8)−3. For smaller caps omit k>c and use zero large keys. At c=2 the literal four-term sum using truncated Nat subtraction counts an impossible k=3 row. The grid starts at c=6. |
| Merge, least common integer page | Pass for the specified recurrence | For each nonempty fiber the maximum of its rounded offers is necessary and sufficient lane by lane. Nonnegative coefficients make the update monotone in the children, so backward induction preserves minimality. Each offer must retain its own detailed inputs. |
| Merge, packed calculation | Pass under the range checks | The zero lane bounds individual lanes initially and through nonnegative sums, clipping and maximum. The accumulator bound includes the bias. The maximum selector and padding checks are detailed below. |
| Merge, proof scope | Conditional | Positive-root closure must contain every read and the edge tables must be complete. The script uses the early quota clamp. Its least-page conclusion is relative to that fixed update. The stopped lemma still requires physical step and guard comparisons. |
| Leaf, value_eq | Pass | For k=0 the mean branch ignores r. For k=1 through 3 quotient and remainder recover all coordinates. For k≥4 the mean and histogram defaults ignore t even beyond k=8. |
| Leaf, expand_eq and bank_eq | Pass | The cutoff is applied before lookup. The active ranges have lengths 5, 735 and 245. All addresses lie below 985. Function equality transfers through NatBank.build, including the inactive zero leaves. |

## Packed arithmetic

Let B=2^256. For each pair of input digits x,y below 2^188,
B/2+x−y lies in [0,B) and its high bit is one exactly when x≥y.
The comparison therefore cannot borrow across slots. Multiplying
the selector digits by B−1 gives disjoint whole-slot masks. The shift
right by 68 after adding the bias can mix bits from the following slot
only into the top 68 bits, which OUT_PANEL_MASK removes. The first
padding uses four copies of lane 0 and fifteen copies of lane 48.
After contraction the second padding handles quota shifts 0 through 3.
The cache omits h,w only after m, role and the chosen older endpoint
are fixed. The caller still supplies its own offer weights and shift.

## Reproduction

Run `python3 -I -B tools/check_product_papers.py` from the repository root.
The check enumerates all tuples through cap nine in lexicographic order
and compares rank with their consecutive indices. It checks 1,923,779
transitions across the distinct support rules. Dates 4 through 9 have
identical rules. No physical realization of a synthetic endpoint is assumed.

The terminal pairs for caps six through nine are (462,198), (792,299),
(1287,430) and (2001,594). Summing over the grid gives (76578,22905).
The direct falling-factorial calculation agrees with the generator on
1296 quota rows. Among 3920 lane triples there are 24 strict comparisons.
All 2205 active maximum-load indices decode correctly and use 985 addresses.

## Packed helper cross-check

For the optional `--merge` test run the same checker by absolute path
with the working directory set to the pinned census source above.
It needs ProductMerge2752.py and the matching generators there.
The test calls join and pad_panel, comparing with scalar maximum
and explicit clamped indexing. It covers 2352 maximum comparisons
and 47040 shifted reads, including alternating large and small
values up to 2^188−1. The rounding check compares 336 results at
zero, unit, around 2^68 and at the accumulator limit. All agree.
The arrival generator gives mass 79872^(h+w+f) for all 4495 triples
whose sum is at most 28.

## Full numerical replay

Running `python3 -I -B docs/reduction/scripts/ProductMerge2752.py` on
the pinned census revision reproduced SHA-256
ca30a92f2fd32a3d2b6ca7d71f827881a087cc8515e2cd23fb593736b12d203e.
All 40 cell lines and five summary rows are covered by this digest.
The full-key total is 9445.010844633 μG fee and 27802.602123923 μG
mean. The least expensive tested coarsening merges the blocked pair,
adding 7335.096150343 μG fee. This passes the published numerical
claim for that script and grid.
