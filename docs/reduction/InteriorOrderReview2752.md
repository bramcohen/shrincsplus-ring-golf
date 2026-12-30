# Terminal addresses and contact order in the band payment

These are local amendments to [InteriorJointClosure §3.4](InteriorJointClosure2752.md) at 33de913e3. They use the geometric separation and crossing facts from [BandCover §3](BandCover2752.md). They concern the physical comparison before arithmetic rounding.

## States and addresses

At stages below 11 retain the projection (change, flag, count). At stage 11 use that projection exactly for states satisfying the structural test in prog.guard, and (0,0,0) elsewhere. Use the test itself even when the numerical guard vanishes. Require every incoming transition to an inadmissible final state to have zero weight. Equivalently restrict each final step summand to admissible destinations. This retains each trace with a nonzero final factor, and decreases nonnegative side costs. The trace with zero final factor did not contribute in the first place. Every nonzero final link now sees the original destination flag. Off support, [physical_program](../../src/Uniform2752InteriorBandPhysicalProgram.lean) still needs a valid terminal address for *every* state. Its remaining inequality there is zero bounded by the nonnegative guard at (0,0) times the scale.

In forward order, an ordinary local operation consumes its incoming change and returns to change zero. The first block has emitted that change earlier. While waiting for its target block it passes through plain operations unchanged. This agrees with changeAt and the zero-change continuation in localOp.

## Prefixes for label assignment

Fix a configuration and a run description specifying which named runs continue or end, before assigning the free labels. Each occupied site has an identifier independent of its helper label. Preserve distinct identifiers on equal dates. Use this enumeration for the non-guard sites.

1. Sort by physical date, breaking ties by the prescribed arrival order and by a.rank within first markers. Complete the tie order by fixed identifiers. In each block of four dates starting at a, stably move to the end those post-first ordinary sites whose **slot and date** both belong to that block. Carry the site identifiers through the permutation. First markers, arrivals and sites from earlier slots outside that block stay in their relative order. Leave dates 44 and 45 in date order. Place terminal guards after the ordinary enumeration as in the terminal matching, with the separate guard compatibility condition.
2. The permutation depends only on the configuration. For each compatible labelling decorate the sites with its labels. The predicate moved ignores these labels. Ties that cross have distinct labels by separation. A strictly later crossed site is at most three turns later and has the common frame of BandCover. Thus [block_order](../../src/Uniform2752InteriorBandOrder.lean) preserves the list filtered to each individual label, including the last record used for subsequent pricing. Edges with lag at least ten cannot reverse inside one block. Guard heads still follow their tails. The first markers remain in rank order even with other sites interleaved.
3. For a prefix and candidate label, set its weight to zero if the extended prefix has no compatible complete prescription. This is an existence test on the prefix and fixed data. On compatible assignments all original products survive. No conditional renormalization is involved. If the empty prefix itself has no completion take all weights zero. Otherwise any positive prefix admits a completion by the last extension test. For forced heads the surviving support remains a subset of the one prescribed label. For other sites the same nonnegative upper bounds still apply by the pointwise inequality in [Scaled](../../src/Uniform2752InteriorBandLabels.lean).

At all sites the following sets depend only on the prefix and the fixed runs. To justify exclusion of a proposed label, take a completion of **that extension**. An incompatible extension already has zero weight.

* At pre-first direct and outer sites use the entering set of the slot block. Earlier blocks have already supplied its labels. The physical date is t or t+1, hence at most a+4. At an extra arrival add the earlier extra labels of that block, disjoint from the entering set.
* At first markers the earlier first labels are known and their number is the rank. Through a+10 remove all entering labels as well. Later use the entering survivors through a+4 and [first_exclusion](../../src/Uniform2752InteriorBandExclusion.lean). The surviving run identities are fixed. The same exclusion at each earlier marker gives disjointness.
* At a post-first ordinary site the ending labels of its slot block are known. For date s at least a+4, use Ordinary.excludes from a+4, since s ≤ a+12. For an earlier date the site has been moved behind every arrival in that block. For each ending label centered by s, use its center date between a and s. Otherwise use its arrival contact at date r in [s,a+3]. At r=s use tie separation, and at r>s use the crossing frame. These are precisely the two alternatives of ending_exclusion. This supplies the full ending count without applying an exclusion theorem backwards in time.

## Units of the rate

For n = 2^s the zero case is u n ≤ 1024, equivalently s ≤ 6−k when u = 16·2^k. On the live branch use the rational value L of Rates.basic, with

    L = max(q, q · 2048 · (ceil(u n / 2049) − floor(n / 2049)) / ((u−1)n)).

[Fresh.basic_max and fresh_cap](../../src/Uniform2752InteriorBandFreshBasic.lean) give L ≥ q and the scaled single-helper bound L/q. The count uses all u owner intervals less the interval for the removed owner. A single remaining owner's interval does not bound their union. Use the full L in Scaled with B = 2048. Keep each independent extra-arrival bit outside this estimate, in [Arrival.divisor](../../src/Uniform2752InteriorBandArrivalLaw.lean), which contributes (2B)^m m! for m extras. A compulsory bit already represented in the law gets no second charge. For a date-45 site combine its one column bit with the date-44 parent hit and use the full date-45 rate once.
