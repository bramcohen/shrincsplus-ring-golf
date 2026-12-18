# Matching the existing terminal bound in the common suffix

This complements [the common suffix calculation](Uniform2754ChainRepairPhysicalBulk.md). The two mathematical changes are independent. Both use the same load weights and cells. No partial or late cells change.

## Matching the terminal formula

The earlier pilot used exact outer-half interval counts. The existing proof uses a somewhat larger bound for sizes from seven upward. Let

    ρ(X) = X + X² + 3X³ + 8X⁴ + 27X⁵ + 84X⁶
            + Σ_{m≥7} floor(4ᵐ·280000/1048576) Xᵐ.

Write Rᵈₖⱼᵢ for the probability weight of k starting centers, j new direct assignments, d exact deficiencies and i survivors on one of the final two ordinary blocks. Average over the target word, sum over the deficiency masks of size d, divide by j! and grant the intervening noncontacts. The new-label directions and word costs in R are unconditioned until the first prescribed site. There is no k! denominator for prescribed centers.

The common shape of the blocks at 32, 36 and 40 permits reusing the exact mask rows from 32. For the merged terminal guard put

    Fᵢ(X) = Σ_{a+b≤4} binom(i,a) invoice(a,b) Xᵇ / (1020^(1+a+b) b!).

Here invoice is the 15-entry integer guard table in Alias29PinAllInvoice. The replay checks all entries using integer counts of guard words. The transfer on families of polynomials is

    (L F)ₖ = Σ_{j,d,i} Rᵈₖⱼᵢ Xʲ ρ(X)ᵈ Fᵢ(X).

The coefficient of Xʰ in (L(L F))ₖ equals table8 k h divided by h!. To see it, expand the two ordinary masks by inclusion-exclusion. For a set A of deficient positions the sum over its subsets of the corresponding forward differences of ρ(X)ⁿ at n=0 equals ρ(X)^|A|. Equivalently the dth forward difference is (ρ(X)−1)ᵈ. This is the mask operation in Alias29PinAllDifference. The guard and all outer assignments occupy the remaining h−j₁−j₂ labels. Multiplication by h! cancels the fresh ordering denominators, giving binom(h,j₁), binom(h−j₁,j₂), binom(h−j₁−j₂,b) and the remaining outer factorial in polyPrice. The survivor choices are the ordinary binomial expansion in moment8. This proves the formula coefficient by coefficient. Truncating at total degree k+h≤78 loses no terms because the survivor count is at most k+j. Alias29PinAllWays.fullEq8 already identifies an integer formula with the same table for arbitrary k,h given a valid ordinary book.

All comparisons use the nonnegative exact-deficiency rows. Computing them by signed differences is an arithmetic identity. A bound on just some signed summands would not suffice.

## Capacity witnesses for the rolling schedule

[The integer capacity script](Uniform2754ChainRepairPhysicalBulkCaps.py) produces a packed Wave.valid witness for each padded tier. Take m₀=q and mₙ=total(q,46−n) for 1≤n≤45. For every n>0 the script selects h≤min(n,11) so that

    m_{n−h} min(mₙ+1,2ʰ) + q Σ_{i=1}^h min(mₙ+1,2ⁱ) 2^(h−i) < (mₙ+1) 2ʰ.

The low twelve bits of each sixteen-bit record store mₙ and the upper four store h. Substitution into Wave.window agrees with every residual vacancy used at t=5 through 35. At 36 the residual is zero because the horizon ends at 46. Thus the existing cut and quota in Uniform2754ChainRepairQuota supply the requested demands at all dates, using the padded tier to upper-bound the physical population and any added trajectory.

## A smaller projection omission allowance

When a projected transition is discarded at an ordinary increment, all its history constraints end by 24. For an omitted activation tail the union over r activated owners needs positions and bits only through the current prefix stop. At the last word the stops are 25 and 26. Charge the union through 26 once, with the same larger point-bit sum for the enclosing full word. This union covers all discarded stops since earlier activations are also activations by 26. It imposes no conditions on later helper bits. At every earlier word an enclosing activation tail need only use the end of its word. Drop every restriction on the future, including absence of a physical overflow, except the necessary seven-ray hit in the [physical clipping proof](Uniform2754ChainRepairPhysicalPositive.md).

For each such prefix cylinder fix the entire target and all helper observations through 26. Eleven fresh bits to date 37 make the likelihood ratio against the independent uniform-site model at most (2049/2048)^q. The seven-ray count through load 73 before applying that ratio is at most 0.001896249. Thus the same test that already covers high loads reduces the discarded projected mass by a factor below 0.002 without any assumption of independence between rays. The root averaging and all reserve factors remain unchanged. This charge is taken before summing over possible first covers.

The new [per-load debit](Uniform2754ChainRepairPhysicalBulkRay.csv) totals 26,691 ticks. It replaces the earlier 13,814,233 projected omission ticks and saves 13.148825 μG. Physical clipping and ordered omissions are unchanged. The combined independent debit is now 4,114,210 ticks.

## Combined result and reproduction

The [replayed per-load data](Uniform2754ChainRepairPhysicalBulkTable.csv) cover all 129 loads. The original complete baseline is 853,474,933 ticks. Add 4,114,210 ticks to the chosen retained column once. The exact-largest option loses only 2,957 ticks from using the existing terminal envelope. The last column is the increase over the reference in μG, with smaller values preferred.

| Mark comparison | Retained ticks | With exceptions | Extra μG |
|---|---:|---:|---:|
| Largest | 850,948,336 | 855,062,546 | 1.514066 |
| Three bins | 902,701,288 | 906,815,498 | 50.869527 |
| First free | 927,719,889 | 931,834,099 | 74.729124 |
| Two bins | 1,025,179,380 | 1,029,293,590 | 167.673738 |

Without any credit from the smaller projection omission allowance the largest option is 14.662890 μG above reference. In either case this is a mathematical forecast under the independent-helper comparison. Finite numerical verification remains open. The adjusted terminal still needs the ordinary row arithmetic, while reusing the existing geometric bound and all fifteen guard counts. No earlier separately reserved pruning charges are removed here.

Use control and padded directories C,P from [the common suffix replay](Uniform2754ChainRepairPhysicalBulk.md), retaining the generated sources, menus, mark files and plain inputs.

    X=$(mktemp -d)
    python3 -B Uniform2754ChainRepairPhysicalBulkCaps.py
    python3 -B Uniform2754ChainRepairPhysicalBulkRay.py "$X/ray.csv"
    cmp "$X/ray.csv" Uniform2754ChainRepairPhysicalBulkRay.csv
    python3 -B Uniform2754ChainRepairPhysicalBulkTable.py "$C" "$P" "$X/replay"
    cmp "$X/replay/table.csv" Uniform2754ChainRepairPhysicalBulkTable.csv

The per-load aggregate uses the four columns overflowTicks and omittedTicks from PhysicalPositive (zero beyond q=53), extraOverflowTicks from PhysicalBulkDebit and projectionOmittedTicksWithRay from PhysicalBulkRay. Use the new retained column from PhysicalBulkTable. Its plainTicks field is for the comparison with the older complement only.
