# Keeping the ordinary checks after a late first cover

All comparisons here use the independent helper model. The earlier [positive prefix](Uniform2754ChainRepairPhysicalPositive.md), [marked assignment](Uniform2754ChainRepairPhysicalRisk.md), [projection](Uniform2754ChainRepairPhysicalBulk.md) and [terminal calculation](Uniform2754ChainRepairPhysicalBulkTable.md) apply. The numerical values below are forecasts. No directed numerical certificate, implementation-level comparison or new Lean proof is claimed.

## Scope and reconciliation

One tick is 2⁻²⁰ μG. Sum all rows in [the old ledger](../data/alias29_high_totals.csv). The proposed replacement affects the following columns only.

| Old columns | Ticks |
|---|---:|
| 27 through 36 | 668,301,555 |
| late extra | 48,270,258 |
| Total | 716,571,813 |

[The old selector](pack_high_late.py) charges all complete first covers at 27–33. At 34–36 the numbered columns only charge sizes 3–6. [The old extra](pack_high_refine.py) sums [second covers following a 27 primary](high_extend_pairshort.py) and [those following a 28 primary](high_extend_pairtail.py), both on primary sizes 3–6. The new suffix already covers every secondary size, incomplete secondary and further miss. For this reason the extra column goes with the replaced prices. Keep all gap columns, 7–10 at 34–36, large and gap 34–40, and all existing exception allowances. A separate optional replacement for 37–44 is below.

| Date | New retained ticks |
|---|---:|
| 27 | 5,658,480 |
| 28 | 2,300,023 |
| 29 | 3,666,061 |
| 30 | 1,007,147 |
| 31 | 695,512 |
| 32 | 406,973 |
| 33 | 1,255,133 |
| 34 | 417,571 |
| 35 | 475,862 |
| 36 | 716,336 |
| [Sum of usedTicks](Uniform2754ChainRepairPhysicalEndReview.csv) | 16,599,098 |
| [New physical, ordered and projected reserves](../data/Uniform2754ChainRepairPhysicalEndDebit.csv) | 1,886,773 |
| Total | 18,485,871 |

This is **17.629500 μG**, a conditional saving of **665.746634 μG**. The three proposal columns ordered, projected and used are weighted μG. Each retained row charges 1 + ceil(1025·1024·used) ticks. The exception columns are already ticks. No price is credited for uncertainties in the older proof or for favorable rounding.

## Why such a large change is possible

At t=27, the old model grants through 32, keeps one ordinary test at 33 and grants the remainder of that word. The new one grants through 28 and keeps all eight tests 29–36, followed by the same *kind* of terminal checks. It uses only one extra trajectory. A marker at 27 that returns in the course of a repair is one of the already selected suffix slots. It has a point charge based on its release and then follows the suffix from that point. The old comparison allowed extra slots and independent upper sums for several branches and aggregates. At t=32 the new calculation keeps the full next block and its individual returns instead of averaging over a bridge to 36. Neither procedure assumes that the tests in a word are independent.

[Independent contraction](Uniform2754ChainRepairPhysicalEndCheck.py) bypasses the join executable, its coefficient file and its packed lookup. It walks all three three-marker shapes, enumerates 64 allocations per shape and contracts them with each nonzero suffix cell directly. The six resulting prices agree with the main calculation to relative tolerance 2·10⁻¹². This is a check on units and the assignment formula. It uses the same prefix and suffix rows, so it cannot detect an error shared by those inputs.

For width 16 and load 29 the weight is approximately 5.6911·10³² μG. Both sides use that same multiplier. Divide each charge by the weight and its own first ordered three-owner mass to inspect the remaining factor. The new mass is the sum over surviving centers of the constant continuation coefficient of the three-owner prefix. The old mass is degree three of high_extend_normmom with its initial correction. The ratio of complete prices factors accordingly. These quotients are diagnostics, not independent conditional probabilities.

| Date | Old weighted μG | New weighted μG | Old mass | New mass | Old remaining factor | New remaining factor |
|---|---:|---:|---:|---:|---:|---:|
| 27 | 65.63031 | 0.432815 | 4.10925e−22 | 1.54070e−22 | 2.80638e−10 | 4.93616e−12 |
| 28 | 21.98581 | 0.259948 | 1.10084e−22 | 3.60727e−23 | 3.50933e−10 | 1.26623e−11 |
| 29 | 40.76982 | 0.904049 | 1.35655e−23 | 7.79314e−24 | 5.28090e−9 | 2.03838e−10 |
| 30 | 3.64954 | 0.247132 | 2.44921e−24 | 8.37339e−25 | 2.61829e−9 | 5.18602e−10 |
| 31 | 1.18952 | 0.175854 | 6.67663e−25 | 2.39406e−25 | 3.13055e−9 | 1.29070e−9 |
| 32 | 8.86954 | 0.105876 | 1.78848e−25 | 5.61446e−26 | 8.71409e−8 | 3.31357e−9 |

## Physical indexing and accounting order

At 27–32 use the actual load q through 37 and from 54 upward. In between round up to the first of 40,44,49,53. At 33–36 use the original 32 endpoints. For the promotion q to e the exact multiplier is (2048/2045)^(e−q). Fix the target and successful physical family with its first deeper failure. Choose one missing child of that sibling under the immediate test before adding the new labels. Forbid each new label from both parents of the failed sibling and from the other parent of that one child. Each point at those dates has probability at most 1/2048. The previously successful earlier checks remain successful, and the deeper failure persists. The chosen complete cover still works and is minimal by deletion among its own sites. The event for an endpoint is the union over admissible covers, so the new family need not choose the same canonical cover. One can retain the old size-3–6 witness at 34–36. This is the [retention inequality](Alias29HighTotals.md), applied to each separate union before splitting the endpoint into its primary sizes.

At an endpoint first clip physical histories with 29 or more qualifiers at any required word boundary. A history promoted to this exception is paid there. Select a first cover and its size on the remaining actual event. For each size use the smaller price of the entire ordered event and the entire projected event, with the choice fixed before summing histories. At the first omitted positive transition charge the entire discarded event before selecting any future witness. This permits a single omission debit per prefix calculation. Rank masks are a means to evaluate positive coefficients. Positivity is used only on actual whole histories or their sums.

## Ordered branch

Let s be the end of the first miss word and write l=s−t. The ordinary prefix keeps the actual prior words and all first-word requirements through t. It grants the last l tests of that word, recording survivors at s. A mandatory pair in the prior word can still cross into this word. The flags and the fixed-sum rank law are retained. The 32–36 word uses the 2025-rank law. Every release belongs to its true physical cohort before the upper census is applied. A selected owner costs one first-site fee. The reserve on a prepaid alias or outer departure is consumed exactly once. The [integer checks](Uniform2754ChainRepairPhysicalEndGeometry.py) include 78,959 eligibility and point comparisons, all terminal guard displacements, and the common-child geometry.

At sizes 3–10 there are distinct owners and each generation j is at most m−2. At least three markers have generation at most four. The shared-child substitution is the [single-owner construction](pack_join_owner.md). Introduce a center at the failing sibling's target neighbor. Pay all j prescribed directions of the near label by 2ʲ. At their common child use the complement of the physical outgoing bit, and transfer any required rank word without independently drawing that rank again. On the inward branch the old trajectory continues in the new one. On the outward branch a separate use of the old trajectory starts only after its outgoing bit. The alignment through s is part of the ordinary row. There is no further multiplicative alignment credit. Earlier word ranks of that owner are never reused on a transferred requirement. The three shallow markers justify excluding the final three activation slots exactly as in the positive-prefix proof.

For 27–32 take the same padded rolling table at s=28 or 32, with the terminal end at 36. Let k denote the number of prescribed surviving centers, and P_f the price of the prefix and the m ordered primary owners followed by f additional distinct ordered assignments. For any suffix term T[k,A,B,C,D], allocate the primary owners injectively to a subset of the B,C,D slots. For an assigned marker of generation j let u=j+1 if near, j otherwise. Let δ be nine for the far endpoint and ten otherwise. The fee in a lane with lower offset L=4,8,12 is

    2^(−min(11,max(δ,l+L)−u)).

This also bounds a guard position at 44 since 44−t≥12. There is no independent reuse in A. A prescribed role is not placed at s if its time is still in the future. Its appointment precedes the first independent reuse, and a later occurrence continues from that appointment. The calendar is preserved even when a marker belongs to a nominally earlier block. There is no second adventitious center or free redrawing of a used path.

For i,j,h marks assigned respectively into B,C,D set f=A+B+C−i−j and n=q+1−k−m−f at the resulting endpoint load q. The assignment contribution, apart from T, shape multiplicity, forced directions and marked fees, is

    P_f (B)↓i (C)↓j (D)↓h (n)↓(D−h) / 2048^(D−h).

Only injective placements appear. Sum over all placements, shapes and suffix cells. In particular all remaining ordinary repairs are priced within the same suffix. The code uses this branch through size ten at loads through 53.

At 33–36 use s=36 and T[k,h]=table8(k,h)/h! directly. At 33 take ordered sizes through eight, and at 34–36 through six. These bounds keep the primary marker and its shared bit strictly before the guard. Every additional unmarked slot is paid at the initial ordered price. Raise the latest cohort to eight units per slot in 1/2048 units, including any unspent premium. Previous cohorts have aged at least twelve by the guard. The earliest ordinary reuse is unchanged. A guard position may now be needed at age 44−t, so replace max(δ,l+L) by min(δ,44−t). For j marked owners and f other ordered contacts use P_f (j+f)↓j T[k,j+f]. This is the terminal assignment formula with the j reused owners put into distinct positions. It does not charge an independent fresh helper for their reuses.

## Projected alternative and exceptional histories

For sizes beyond the ordered menu and for loads above 53 at 27–32, use the [projected first-marker bound](Uniform2754ChainRepairPhysicalBulk.md). This branch uses only its constant marked coefficient, evaluated at the appropriate marker degree. It can be computed by an integer interval recurrence without powers of any fractional parameter. Retain the first prescribed site of each owner. The two possible repeated edge owners use the generation-ten correction in the common calculation. The large-size group beginning at eleven carries the factor two for a possible gap-one exception. Conditional on the target through t and on all helper paths the last target contact must be in at most 2q possible positions. Target directions after t have not been tested. This gives the necessary factor

    2q / 2^min(11,46−t).

For each size this is also an alternative to the ordered assignment. The first-marker shapes on the projected branch are allowed all eleven generations even at 36. Any complete shorter shape occurs inside that set after scaling the intervals. Using a larger list only increases the upper price.

The regular physical cap is still 28 qualifiers. The two batches charge their own overflow from scratch through 32 and 36 respectively. For the date-12 physical test, use the following extra scalar obligation on the same terminal table already needed at 36.

    Σ_{k+h≤77} T[k,h] (77)↓(k+h) / (k! · 2048^(k+h)) ≤ 2^−25.

Indeed fixing observations through 12 leaves at least eleven unused bits to 36. Each of the k initial centers and h other assigned labels costs at most 1/2048 for its first prescribed point, and the centers are unordered. The remaining preterminal rank and direction variables needed by the transfer are fresh. The displayed expression is nondecreasing in population. Its forecast is 1.706317·10⁻⁸ against 2.980232·10⁻⁸ allowed. At later boundaries charge the full physical qualifier bound without a terminal discount. This avoids relying on the older terminal ray lemma for this payment. The announced overflow debit assumes the displayed scalar inequality is validated on the retained table.

The first-miss projections use binary tags, as in the previous omission count. Add one full layer of mixed states and ordinary transition tests to include the stops through 32, or two through 36. At an omitted activation tail use the full word as the union window over all stopping positions in the word. Every actual discard occurs by the end of that window. After fixing this prefix the target's remaining directions are still free. The same necessary terminal contact costs at most 2q/2048 for the first batch and 2q/1024 for the second. These factors are applied only to the projected omission debit before any later assignments.

For the ordered branch take J and H from the [positive-prefix reserve](Uniform2754ChainRepairPhysicalPositive.md). A count of 10J plus 4·8H covers all eight ordinary stages through 32 with aligned exits at 28,32 and interior exits at 27,29,30,31. At 33–36 use 10J plus 3·8H, covering nine stages, one aligned and three interior stops. The same threshold as in the generating script is used per entry. These are worst-case place counts, independent of visited states.

## Optional extension to 37–44

The [last two words](../data/Uniform2754ChainRepairPhysicalEndGuardBill.csv) use the 32 original endpoints. Keep existing exceptions in place and [add the incremental ones](../data/Uniform2754ChainRepairPhysicalEndGuardDebit.csv). This replaces **only** 37–40 and 41–44. The cost is 3,566,679 retained ticks plus 4,745 exceptions, against 3,662,452 ticks. The saving of 0.086811 μG is incidental. Its purpose is to remove the need for two other specialized analyses.

Take s=40 or 44. At 40 the continuation is the one-step terminal transfer L F from the [terminal note](Uniform2754ChainRepairPhysicalBulkTable.md), at 44 it is F alone. Ignore any shape with a marker after 45. At s=40 or 44 the most recent release cohort receives sixteen units, the next eight or sixteen respectively, and the pooled older group eight. This covers noncentral guard sites whose earliest possible ordinary release age is seven. Untracked older labels are already at least eleven steps old. When the 44 cohort is already centered at the guard, use the exact survivor count. A departed label at distance at most four within the same word cannot reach a noncentral guard site through its remaining three directions.

The remaining height is at most nine. No marker owner touches the target subtree again except at the common boundary. The guard check in pack_join_owner_check enumerates every marker age and coordinate, both possible incoming bits when the marker is at 45, the direction pair of the physical helper and the corresponding synthetic helper. For each visited or supplied guard position in the target cone, the corresponding position of the synthetic helper is equal. Transfer the associated guard rank together with the position. A position at 45 fixes its incoming first guard bit and leaves its second direction free. Matching the common child complements that second direction on the boundary. Neither the rank nor the second direction is independently sampled twice. The first forced bit is already included in 2ʲ. Since the maximum age is below ten, distinct prescribed markers have distinct owners. There are no independent returns to allocate here.

At 37–40 price sizes 3–10 only. At 42–44 the full minimal-cover list ends by size ten. At 41 an independent finite interval recurrence confirms the maximum size is seventeen. For every shape above size ten keep ten prescribed owners including its near edge and three shallow roles. All its markers are through generation four. The ten-role price suffices after discarding the other appointments and charging the maximum near multiplier sixteen. The omitted primary owners may be left in the unassigned background, since none can affect the later tests independently. These shapes are included in the 41 size-ten line. The additional prefix omission count is 3J plus 6·8H for the last two ordinary stages, their two aligned exits and six interior exits. Physical dates 40 and 44 are added separately.

## Reproduction

Use the existing control directory C, padded directory P and replay directory T from [the terminal replay](Uniform2754ChainRepairPhysicalBulkTable.md). T is the directory containing rankterminal.bin. All scripts run from the trade2755 directory.

    X=$(mktemp -d)
    python3 -B Uniform2754ChainRepairPhysicalEndBuild.py "$X" late
    python3 -B Uniform2754ChainRepairPhysicalEndBuild.py "$X/last" end
    (cd "$X" && ./many <cases >rows 2>progress)
    (cd "$X/last" && ./many <cases >rows 2>progress)
    python3 -B Uniform2754ChainRepairPhysicalEndGeometry.py
    python3 -B Uniform2754ChainRepairPhysicalEndReview.py "$X" "$T" "$P" "$C" "$X/test.csv"
    cmp "$X/test.csv" Uniform2754ChainRepairPhysicalEndReview.csv
    python3 -B Uniform2754ChainRepairPhysicalEndCheck.py "$X" "$T"
    python3 -B Uniform2754ChainRepairPhysicalEndDebit.py "$X/debit.csv" "$T"
    cmp "$X/debit.csv" Uniform2754ChainRepairPhysicalEndDebit.csv
    python3 -B Uniform2754ChainRepairPhysicalEndGuard.py "$X/last"
    python3 -B Uniform2754ChainRepairPhysicalEndGuardBill.py "$X/last" "$X/guard.csv"
    cmp "$X/guard.csv" Uniform2754ChainRepairPhysicalEndGuardBill.csv
    python3 -B Uniform2754ChainRepairPhysicalEndGuardDebit.py "$X/extra.csv"
    cmp "$X/extra.csv" Uniform2754ChainRepairPhysicalEndGuardDebit.csv

The build runs the same positive-prefix data generator with the final ordinary law added at date 32. Separate runs may split the many input file at any complete line and concatenate the results in the original order. The largest tier in the common rolling table remains 54 for this calculation. The upper endpoint of 77 uses only the direct terminal formula with at most 78 labels including the synthetic trajectory.
