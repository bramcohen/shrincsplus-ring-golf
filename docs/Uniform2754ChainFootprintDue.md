# Independent audit of the grouped terminal price

I found no missing physical mask case or debit mismatch in the retained grouping at `c2668fbe`. The transfer to the existing proofs needs two refinements, for tag 3 and for the radius of fresh tickets. The floating totals still need directed bounds.

Run `python3 -B Uniform2754ChainFootprintDue.py` from this directory with the private Git objects for `c2668fbe` and `8fd1ec32` available. The [checker](Uniform2754ChainFootprintDue.py) reads the input definitions at the former and the reported tables at the latter. It extracts the short Python arithmetic functions without importing the simulation. It independently models the C++ loops and tests finite identities. It never runs the production replay. The local Python check took 6.78 s with a peak working set of 30,171,136 bytes for Python.

## Which cases pay

Let D denote the exact word-seven loss mask and d the retained date in D. The loop that clears the least bit gives each pair (D,d) exactly once. Its h consists of d and all later losses. Earlier losses form P = D xor h, so the [required mask](../src/Alias29PartialWord.lean) is M = 2P + incoming. No bit is lost by truncation since every bit of P lies strictly below d. Thus r = popcount(M) ≤ d+1.

There are three prefix flags, unseen, previously seen without incoming, and incoming. Across these flags and all masks and dates, [selected](../src/Uniform2754SmallDueTerminal.lean), the [generated retained loop](Uniform2754ChainDueGroups.py) with duties one, and the default paired [overflow loop](Uniform2754ChainCompactWindowLedgerDueTail.cpp) give the same 81 duty cases. The counts for r from zero through four are 15, 37, 21, 7, 1. The other 15 cases are direct. In particular all 15 zero-pair duty cases have a completed earlier duty. Testing only M ≠ 0 loses them. The overflow shortcut that reuses the full operator is valid for h = 8 because shifting bit three out of D leaves M unchanged.

Each pair consumes two distinct new owners on its own side. With e and l entrants, the minima a and b are twice the populations in bits 0,1 and 2,3 of M. The 2,069 admitted cap-eight side splits all have 2r ≤ e+l. For the nine possible (a,b) pairs the checker also verifies 3,801 identities through n = 28, n ≥ a+b. Here falling denotes a falling factorial.

    choose(n,e) falling(e,a) falling(n−e,b)
        = falling(n,a+b) choose(n−a−b,e−a)

The coarse side merge needs a common rate on both sides. The detailed replay retains the two side counts.

## Tariffs and the two proof refinements

Let C = k+e+l count engaged owners, and v count survivors. Each reserved outer is muted, each reserved inner may be muted, and the other owners are plain. All muted choices count as visits and cannot survive. Hence r ≤ μ ≤ min(2r,C−v). Using the wider [r,2r] costs at least as much after taking the coefficientwise maximum of the complete early polynomial. Use the same μ across its factors before the maximum. The remaining weights after mask inversion are nonnegative. No monotonicity of the fixed guide in its starting credit is needed.

* At the first date, both widths pay (C−μ)(2^(d+1)−2)+μ(2^(d+2)−2). Each later loss i in h pays the ordinary invoice at load q less μ·2^(i+1), truncated at zero. The test covers 58,074 first amounts, including 3,202 zeros, and 26,090 later amounts.
* The 13,728 late lookups include both special singleton lanes. The large live-count bin can use q since both late invoices at slots two and three are constant above ten. [finalPrice](../src/Uniform2754ChainRimPure.lean) reverses the list, so the special pad 12 applies to the last emitted ticket. Both radii together give 236 matching fee rows. None of the 1,464,320 guide lookups uses opcode three.
* At r = 0 all choices at seven are plain. Every fresh ticket owner released at seven has radius one or two. [slotBound](../src/Uniform2754ChainRimRelease.lean) therefore applies at radius two without imposing an unmarked earlier history. Keep all old common-pool premiums. Parameterize [indexedCell and index_eq](../src/Uniform2754SmallDueExact.lean) and the [check interface](../src/Uniform2754ChainRimCells.lean) by the fresh radius, with two for this case and four otherwise.
* For tag 3 carry the additional assertion that the represented cohort has no badge two. [exactSplit](../src/Uniform2754SmallDueSplit.lean) and [narrowEq](../src/Alias29ContactsPairBlend.lean) exclude every send in the new cohort. Propagate this exclusion with [recent and shift](../src/Alias29ContactsPairShift.lean) since a carried owner stays dark. Erasing 3 to 2 works for the old legality predicate alone. That predicate permits the two-label list [8,4] whose linear coefficient is 12, while tag 3 charges [8,2] with coefficient 10. Use the extra assertion when constructing the cheaper palette.

The integer comparison of [Run.atom](../src/Alias29ContactsRun.lean) with the rank formulas used 1,004 target profiles and 192,768 release coefficients. It includes the equality of the word-seven and word-two distributions. For releases at six, expanding the label choices individually agrees with the tagged activation and residual common-ticket calculation on 16,844 nonzero lanes. For older releases, taking the largest surviving premiums bounds any deletion of that size. The checker covers 136,880 joined bounds and 273,760 date-cutoff cases, including the switch at d ≤ 1.

## Zero rows available before contraction

A positive prefix entering seven has k+x ≥ 1. Otherwise word six had no engagement, all four slots were missing and three internal pairs were required with no entrants. This implies q ≥ 2r+1. For r = 4 only D = 15, d = 3, incoming true and e = l = 4 are possible at cap eight. An entering live owner would have to follow through the word with four strictly smaller digits at fixed sum, which is impossible. Thus k = 0 and C = 8. When C = 0 only the all-dark case with h = 15 remains.

For the fixed guide replace addition of nonnegative polynomials by minimum supported ticket degree and multiplication by addition of degrees. Count the shifted anchor as one and minimize over the same μ alternatives as the envelope. If the least degree exceeds q−C, no early term can survive the common-pool test in contract. This excludes 2,849 of the 14,839 candidate (q,C,r,h) entries after the preceding filters, including 118 complete (q,C,r) rows out of 1,425. The first loads left by these necessary conditions are 3, 4, 6, 8 and 9. This is a potential certificate reduction. Many of those entries may already vanish for other reasons.

## Reconciliation

Summing the displayed group columns at 80-digit precision gives 116.77256017041478187732305316311257 μG retained and a change of +2.54023447044072821682983796311257 μG. The overflow rows add 0.806030863634680162725607951018 μG. With the ledger's 0.000314 μG pruning allowance the sum is 117.57890503404946204004866111413057 μG before any numerical guard. Rounding that decimal upward to six places gives 117.578906 μG. Keep the global 0.123 μG reserve separate.

These checks leave the physical comparison, every pruning comparison on true mass, and signed arithmetic with directed rounding open. Clamping a computed coefficient at zero alone gives no rounding guarantee.
