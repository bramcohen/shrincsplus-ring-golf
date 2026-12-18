# Direct small-load late replacement

Replace **only** the 910.307123395 raw μG for Edge.late in the archived D2 comparison. Keep 9.199 at j=0. The [new table](Uniform2754ChainRimPostLagLate.csv) is a mathematical forecast. It does not certify a final bound.

| Component in raw μG | Full carrier | Stopped in existing range |
|---|---:|---:|
| Ordered t=33…36 | 429.965229 | 245.610122 |
| Ordered t=37…44 | 577.637553 | 577.637553 |
| Complete projected | 0.336967 | 0.336967 |
| Incomplete | 0.001498 | 0.001498 |
| Omitted ordered mass | 0.000000599 | 0.000000599 |
| Before rounding reserve | 1007.941247 | 823.586140 |
| With reserve and ticks | 1008.926938 | 824.391791 |
| Change in available room | −98.619815 | +85.915332 |

For use in the selector, choose one column. Sum integer fullTicks or stopTicks and divide by 1048576. Exact numerators are 1057936573 and 864437447. Each row includes one extra tick after rounding up its price times 1025/1024. The scripts check 936 distinct rows and complete routing of the ordered degree slices. The reserve is a proposed tolerance. Proving numerical enclosure still requires upper evaluations for the full and short rank tables, continuation, and remaining ordinary arithmetic.

## What is covered

[Edge.edgeSplit](../src/Uniform2754OutsideTripleEdgePrice.lean) identifies the remaining small term as deepAt j, 32 ≤ j ≤ 43. Its Major.zero case removes q=1,2. Here t=j+1, q=3…28 and u=16,32,64. There is no promotion, no physical 29-qualifier overflow, no earlier date, and no share of q≥29. The low-load weights come directly from the checked 200-bit coefficient schedule in Alias29Pooled.lean. The earlier layer, retained four dates, and interior are separate. In particular do not add the archived seventh-moment charge again.

[Physical.partition](../src/Uniform2754ChainRepairPhysicalClasses.lean) splits the remaining event at height H=min(11,46−t). Only t=33 and 34 admit incomplete histories. For a complete history take an inclusion-minimal list of intervals. The pair of immediate alternatives is excluded by the first deeper failure. The list length m is at least three. The shape recurrence in deep_shapes.py uses whole, scaled intervals and the actual H. All shapes at m≤10 are additionally checked by enumerating their generations. The routing is as follows.

| t | Ordered m | Projected m | Other |
|---|---|---|---|
| 33…34 | 3…10 | 11…q+2 | Incomplete |
| 35 | 3…9 | 10…q+2 | |
| 36 | 3…8 | 9…q | |
| 37…40 | 3…10 | 11…q | |
| 41 | 3…10 | | 11…17 folded at size ten |
| 42…44 | 3…10 | | No larger cover |

Infeasible distinct-owner sizes above q are zero. For the folded t=41 term use the ten retained owners including the near edge and three shallow markers and charge the maximum factor 16 following [EndReview](Uniform2754ChainRepairPhysicalEndReview.md). This overcounts when some discarded sizes exceed q.

## Ordered comparison

Use the positive physical prefix at the actual population, with a synthetic boundary continuation and no test of the remaining digits of the current word. The ordered calculation implements [EndReview](Uniform2754ChainRepairPhysicalEndReview.md) and its final-two-word extension. The terminal tables at s=36,40,44 are computed together from the same guard and [rank transfer](Uniform2754ChainRepairPhysicalBulkTable.md). The extension of the 33…36 size menu has the same hypotheses. Each generation jᵢ ≤ m−2 ≤ 8, three markers are shallow, and t+jᵢ+1 ≤ 43. Thus even the shared direction is strictly before the guard. The extra sizes use the full carrier factor 2^j at the near generation j. For an ordered marker reused in a suffix slot use h=min(44−t,9+[i>0])−jᵢ−[last], and the term 2^(−h). This keeps the original index of the first prescribed marker and spends the shared bit. The transfer sums injective placements into the terminal slots, with the previous rank retained. The [geometry check](Uniform2754ChainRepairPhysicalEndGeometry.py) already checks the full sizes 3…10 and all affected dates.

The smaller column applies [the stopped carrier](Uniform2754ChainRepairPhysicalCarrier.md) only at t=33, m≤8 and t=34…36, m≤6. Neither column removes any factor from the guard extension. The guard extension has H≤9 and uses the guard comparison of EndReview. Its share is identical for the two columns.

The discarded ordered mass is charged separately at every t with the deliberately redundant allowance w·1.0001·10⁻⁵⁷·(13J+48H₀), J=1941840 and H₀=661779072, using [the ordinary stage count](../generators/Uniform2754ChainRepairPhysicalEndDebit.py) and [the guard extension](Uniform2754ChainRepairPhysicalEndGuardDebit.py). No pruning is used in projected or incomplete moments.

## Projection and incomplete comparison

For a complete shape take prescribed distinct primary sites only. Through m=11 owners are distinct. When H<11 no repeat is possible. The only repeated sites at H=11 use generation ten, from opposite endpoint sources, at most once on each side. For m≥12 drop both endpoint **sources** before charging. The remaining m−2 sites have distinct owners. This uniformly chosen subset does not require enumerating possible repeat destinations. Charge the resulting degree d moment times the full shape count. Include an extra factor two throughout for the possible compulsory generation-nine exception. See [the release comparison](Uniform2754ChainRimPostLagGapOwnership.md) and [the first-marker argument](Uniform2754ChainRepairPhysicalBulk.md).

The two incomplete dates use that same positive moment comparison and the gap transfer from [Ownership](Uniform2754ChainRimPostLagGapOwnership.md). At t=33 the remaining two levels require full area with V=0. At t=34 a single level already requires full area, so the second can be added with positive factors at least one. Length is bounded by gap(q,t+11), at most 28. For each length sum the tilted primary skeleton with its repeated-site and secondary bonuses at slope five. Use the best of p=3,5,8,12,16 thousandths multiplied by maxₖ Mₖ/pᵏ and the factor two as above. Mₖ includes the first-point scale and load weight once.

In both projected branches condition first on all helpers and the target through t. The initial failed sibling and the repair intervals are fixed by this conditioning. They do not constrain the later target directions. At the terminal level at most 2q positions can be supplied. The last min(11,46−t) free target bits are injective into the ring for fixed earlier bits. The necessary probability factor is therefore min(1,2q/2^H). Only after extracting this factor are the helper assignments summed and their negative restrictions dropped. No second suffix or guard cost is used on this branch.

## Replay

From trade2755 on the D1 build host with the [source cache](Alias29HighSource.md) and pack_rank_32.bin (from python3 -B pack_rank.py 32) present, run

    python3 -B Uniform2754ChainRepairPhysicalEndGeometry.py
    python3 -B Uniform2754ChainRimPostLagLate.py "$(mktemp -d)" /tmp/high_extend/norm /tmp/replacement.csv 2

The generator invokes the D1 end and guard builders, then LateDirect, LateTilt, LateMoment and LateCollect. The two moments inputs are hash checked. The ordered rank arrays and projections inherit the independent-ticket, physical release, positive upper-prefix, and terminal assumptions of the cited arguments. No historical price or previous seventh moment determines a cell in this table. Formalizing these assumptions, the ordered transfer, and directed numerical enclosure remains necessary.
