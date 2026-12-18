# Late history review

The forecast assigns 695.323408 μG to depths 27 through 44. The [sensitivity table](Uniform2754ChainLateReview.csv) breaks out 553.094519 μG before rounding across 30 groups. Seven three-marker groups account for 452.478544 μG. The alternative using only the outer continuation exceeds the entire budget at depth 27 alone. These comparisons depend on the archived moments.

## Successive covers at 27 or 28 and 33

Let d be the depth difference, 6 or 5. Orient the first sibling to 0 and the target to 1. Work modulo 2049. The [integer check](Uniform2754ChainLateGeometry.py) includes both orientations.

A primary role in a minimal complete cover of size m between 3 and 6 has coordinate 1024+x with 0 ≤ x ≤ 2ʲ and generation j ≤ m−2. For secondary generation k put a = d+k and N = 2^(a−j). Since 1024N is congruent to −N/2, primary descendants lie in [Nx − N/2, Nx + N/2 − 1].

Write b for the d target bits. The next sibling is at 2ᵈ + (b xor 1). Scale by 2ᵏ and add 1024+y in the forward frame or 2ᵏ−1−1024−y in the reflected frame. Add 2049 in the reflected case. Either way the secondary role lies in [1024 + 2ᵃ, 1024 + 2^(a+1)].

Through age eight these intervals cannot meet even after wraparound. At age nine the second interval is [1536,2048]. Only x = 0 can overlap it. Exactly one such role occurs because the intervals covering the left endpoint are nested.

With free continuation bits each prescribed point costs at most ceil(N/2049)/N. Put f = 2^(m−2)/1024. The cost is at most 2f at age nine and at most f later. For h given secondary roles, injecting them into primary labels costs at most (m falling h) (1+h/m) f^h, since only a fraction h/m of assignments use the exceptional label. This requires independent fresh continuations or successive conditional bounds. After filtering by alignment, account separately for the selected branch or drop the restriction before using the bound.

At 28 no reuse is possible through secondary size five. At 27 only generation three in a size-five cover can reuse a primary label. The 27 shapes have 50 occurrences of generation three. With four fresh labels the multiplicity is at most 50 × 4! = 1200 against the allowance 3240 in the elementary symmetric sum convention. No saving is taken.

## Space for synthetic labels

The [exact tail calculation](Uniform2754ChainLateCap.py) reconstructs all 32 grouped weights from 129 individual weights and endpoint retention factors. At a fixed target use the qualifier probability p in [HIGH_CAP](HIGH_CAP.md). Under independent tickets the number qualifying is dominated by Binomial(q,p), by coupling each indicator with a uniform random draw. Sum the exact tail from 24 through q at each endpoint. The union over boundary dates needs no independence between dates.

| Boundary | Tail cost rounded up, μG |
|---|---:|
| 32 | 1.735836 |
| 36 | 1.735397 |
| 40 | 1.735372 |
| 44 | 1.735372 |

Rounding the joint sum up gives **6.942 μG**. This pays the entire new tail without reclaiming the old overflow charge. Apply the physical exception before expanding witness choices. The retained schedule has at most 23 physical qualifiers at these boundaries. The synthetic population of 1 + (m+1) + 6 is at most 14, so together they occupy at most 37 slots. At the intermediate cap of 30+m, at most 1+(m+1) extra labels have been introduced. Earlier ordinary boundaries keep their existing guard.

This count requires every active nonsynthetic label to be a physical qualifier. The transfer must still show that it may omit unused copies and dominate repeated selections without a second rank or direction draw. The input moment inequalities, terminal projection and handling of the overlapping branches remain open. The 6.942 charge is used only in the stress calculation.
