# Remaining D1 late charges

The [table](Uniform2754ChainRimPostLagHigh.csv) replaces the **12,527,625 ticks** left after subtracting 716,571,813 ticks of 27…36 and late extra from the late field of HighSourceTable. It does not change EndReview, CarrierStopEnd, the 1,886,773 ticks of EndDebit, or the standalone 6.942 reserve. Each tick is 2⁻²⁰ μG. Use one column.

| Route | Ticks | Raw μG | Change in available room |
|---|---:|---:|---:|
| Plain final contact, preferred | 18,893,660 | 18.018398 | −6.071124 |
| Average the terminal ranks on projections | 7,607,217 | 7.254807 | +4.692467 |

These are conditional numerical ceilings. The independent-ticket comparison, physical prefix and continuation, ownership statements and numerical certificates remain assumptions. The plain route has no dependence on the stronger rank averaging argument.

## Split before evaluating prices

Use [EndReview](Uniform2754ChainRepairPhysicalEndReview.md) endpoint promotion on the union of true first misses over the batch of dates, before splitting by complete vs partial or choosing any sizes. The first failed test and the preceding successful tests are retained by excluding up to three sites per new helper. A previously partial cover can become complete on promotion. No preservation of incompleteness is required. On the promoted population take the [physical partition](../src/Uniform2754ChainRepairPhysicalClasses.lean) and choose sizes there. Every true history needs only one row. Use the same populations for both parts of each split.

| Batch | Endpoints | Existing grant | New table |
|---|---:|---|---|
| 27…32 | 93 | all complete | incomplete |
| 33 | 32 | all complete | incomplete |
| 34 | 32 | complete sizes 3…6 | complete 7+ and incomplete |
| 35…36 | 32 | complete sizes 3…6 | complete 7+ |
| 37…40 | 32 | none | complete 3…10 ordered, 11+ projected |
| 41…44 | 32 | none | all complete, larger shapes folded at 41 |

The charges are disjoint from the small-load calculation. The 942 rows use 93×6 + 32×12. A common terminal rank table gives 3.394983 μG on the 37…44 [ordered continuation](../data/Uniform2754ChainRepairPhysicalEndGuardBill.csv), which uses the full carrier price. This includes all same-word and terminal reuse at those dates under the stated EndReview argument. The price for dates 37…40 requires adding the projected shapes beyond ten.

## Projected complete and incomplete

The first-position moments and omissions come from the [directed high source](Alias29HighSource.md), using its own cutoff rather than requiring equality of pruned histories. At each date set H=min(11,46−t). The plain factor is 2q/2^H after fixing all helper trajectories and target history through t. This uses the same [free target direction comparison](Uniform2754ChainRimPostLagLate.md) as the small batch. The fact that the upper factor can exceed one at very late dates is immaterial.

* Complete projections cost 4.392895 μG. Count the minimal interval lists at actual height H. For H=11, m≥12 discard both endpoint sources before charging the remaining m−2 distinct owners. In all other cases all m owners are distinct. Use the directed degree at this number of owners times the first-site scale to this power and the exact shape count. Include the factor two for possible compulsory generation-nine overlap when m≥11. For m≤10 the maximal generation m−2 is at most eight. The projection uses no secondary suffix assignment.
* Incomplete projections cost 10.177227 μG. At t=27…34 take a longest unblocked interval of length L at level 11. Its bound is gap(q,t+11) ≤ 96 from deep_shapes. At t+11 ≤ 45 the total-count bounds here are just the elementary backward bound 2q at 45 and adding q at each earlier step. For a window of length w≤1024 use twice its demand bounded by q plus the next count on length 2w. Thus the first failing window gives the stated gap limit. Use [the length and secondary ownership argument](Uniform2754ChainRimPostLagGapOwnership.md) with J=10−ceil(log₂ L). When R=t+11+J<46, the outstanding demand V is bounded by cap(q,R,L·2^J). Multiply the full-area tilt by exp(z·V/2^J). When R≥46, require full area by 46. In the positive expansion set V=0 and retain any optional further generations only as upper factors. Every actual selection before 46 occurs among these terms with nonnegative price. Each leaf includes its primary skeleton and bonus for existing owners, and is multiplied by the maximum of Mᵢ/pⁱ over the scaled first-site moments. Include the possible factor two once. The minimum over the supplied (p,z) is taken independently for each length.

Optional guardTicks multiply both projected components by 6814/26010. Use [Terminal.averaged](../src/Uniform2754OutsideTripleEdgeAverage.lean) with a=t and N=46−t. Fix a projected event before estimating its cost. Regularity implies the terminal test. The retained event only reads the earlier ordinary words, the sibling at the failed test, and helper positions, including any selected alternate sites. It drops any later constraints on target directions and every terminal rank. These quantities agree under the redrawing in [tapesSame and frameSame](../src/Uniform2754OutsideTripleEdgeResample.lean). In particular the gap test here only retains the necessary count of sites reconstructed, not successful terminal ranks. Thus the hypothesis on the redrawn event follows by retaining its physical witnesses. The tariff in [Terminal.suffix](../src/Uniform2754OutsideTripleEdgeTerminal.lean) is bounded by (6814/13005)/2^H since ceil(2^N/2049) ≤ 2^(N−H). This changes neither ordered prices nor omission debits.

## Exceptions and old inputs

For each batch and endpoint charge the source's accumulated skip exactly once, at the first dropped positive branch, before selecting any lists or gap length. The extra 0.029666 μG is deliberately independent of the already allocated projection omissions. The original EndDebit physical cut covers the two groups through 32 and 36. In particular the early overflow comparison still needs the terminal coefficient inequality at population 77. [EndGuardDebit](../data/Uniform2754ChainRepairPhysicalEndGuardDebit.csv) adds 4,745 ticks for 40 and 44 and the extra ordered exits. Each row rounds its unrounded charges upward after multiplying by 1025/1024, then adds one tick and any extra guard debit. Positive outward arithmetic at the stated tolerance is still needed in the formal replay.

This supersedes the retained late price columns for 37…40, 41…44, 7…10 at 34…36, large and gap 34…40, gap 27…33, endpoint prune, old prune, old cutoff and overflow. The input schedule and group weights still come from alias29_high_totals.csv. No cost from those superseded columns enters either total. Early source pruning, other fixed allowances and all separate EndReview costs remain untouched.

## Reproduction

Run in trade2755 with the directed source outputs from python3 -B alias29_high_source.py and the existing 32-endpoint EndGuardBill and EndGuardDebit. Their rebuild steps are in [EndReview](Uniform2754ChainRepairPhysicalEndReview.md).

    X=$(mktemp -d)
    python3 -B Uniform2754ChainRimPostLagHighTilt.py "$X" 13-4 19-3 24-3 30-3 38-3 48-2 10-5 16-4 8-5
    python3 -B Uniform2754ChainRimPostLagHigh.py "$X" /tmp/high-late.csv
    cmp /tmp/high-late.csv Uniform2754ChainRimPostLagHigh.csv

## Checks on the promotion and the last possible gap

At physical date t write i=t−1. The event promoted here is [deepAt i](../src/Alias29ContactsPartition.lean) before partitioning by endpoint shape. Appending labels retains each earlier Direct or Immediate by its existing witnesses. In [regular](../src/Alias29ExternalEvent.lean) every Joined subproof embeds by joined_mono, every GoodSend keeps the same digit comparison, and all witnesses of [Guard](../src/Alias29ContactsGuard.lean) are retained, including the witness chosen separately for each direction. No longer requiring silence anywhere except at i is used here. To keep both negative predicates at i, choose an absent immediate child before extending. Exclude the two parents of the failed sibling and the other parent of the absent child as in EndReview. The former prevent a new visit or good send, and the latter prevents completing the selected child pair. Each added label avoids all three sites with probability at least 2045/2048 by a union bound on the respective dates. The multiplier follows by independent extension at fixed original history. No claim is made that incompleteness is preserved. Apply the complete/incomplete partition to the enlarged population, charging a newly completed cover to the complete account. The numerical cutoff and any overflow are applied only after this promotion.

[fullHorizon](../src/Alias29ContactsDeepSplit.lean) gives completeness at height 45−i = 46−t. Consequently at t ≥ 35 the tested height min(11,46−t) cannot have a gap. For earlier dates reaching 46 during the area calculation, first stop the physical expansion at 46 with zero outstanding demand. Pad subsequent optional generations with their empty term of coefficient one. All further coefficients of this tilt are nonnegative, so retaining them in the longer numerical expansion is an upper bound. No post-46 physical appointment or rank assumption is needed.

A complete cover is selected on the original e real labels of the promoted bucket. At distinct generations, [reuse](../src/Alias29CoverAlias.lean) requires the later generation to be 10 and the earlier mark an endpoint. At equal generation a given label fixes the site and thus the mark. At height at most ten all owners must therefore be distinct. At height eleven, for m≤11 use [capacity](../src/Uniform2754OrdinarySplit.lean) and the short-role uniqueness argument, and for m≥12 discard both endpoint roles before bounding the remaining m−2 distinct owners. A term needing more than e distinct owners vanishes. The artificial center is introduced only after selecting the actual cover, for pricing its continuation. It is never an additional candidate owner in the moment table. The omitted-prefix debit at t=27 and t=33 is kept separately on the two batches, even for a common endpoint. No reduction is taken for that possible duplication.
