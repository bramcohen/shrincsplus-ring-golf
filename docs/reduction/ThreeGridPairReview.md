# Translating the exceptional return comparison

This is the paper check for PairReturn and the width correction in ReturnSlots in the [Lean plan](ThreeGridLeanPlan.md). It concerns the aligned cuts b = 12,16,20,24,28 and n = 4 through 14 originals. It uses the retained-event description in [Pairs](ThreeGridPairs.md), the single selected inner in [Changes](ThreeGridChanges.md) and the conditional site comparisons of [Outer](ThreeGridOuter.md). The result is a comparison of labelled sums under those hypotheses. It does not verify the physical-to-labelled reduction or the numerical recurrence.

## Which dates need a comparison?

Let t = 7−k for width index k. Up to site t−1 the absolute difference of two owner prefixes is at most (16·2^k)·2^(t−1)−1 = 1023. An alias needs 1024. For an outer the possible extreme +1023 requires all target bits zero, giving last sign +1, whereas twice the difference is −3 modulo 2049. At −1023 both signs reverse. Thus neither appointment can occur before t. A centered departure is unit, so the first double departure is no earlier than t+1.

A source s has a singleton send followed by a return alias at s+10. Hence t ≤ s ≤ b−11. At b=16 include s=5 at width 64 even though its return lands on the final miss. The source itself is an ordinary required pass. The final alias can still be a losing send. Keep the kind of that alias fixed in the comparison.

| b | Width 16 sources | Width 32 sources | Width 64 sources |
|---:|---:|---:|---:|
| 12 | 0 | 0 | 0 |
| 16 | 0 | 0 | 1 |
| 20 | 3 | 4 | 5 |
| 24 | 7 | 8 | 9 |
| 28 | 11 | 12 | 13 |

These are candidate positions, without a feasibility claim for a particular history.

## Positive sums before grouping labels

First use the fixed-site bounds on the actual labels with exactly one chosen inner where service needs a pair. Retain both witness identities. Pay the [sign halves](ThreeGridReserved.md) on distinct edges of the target path. A fixed terminal sign still leaves one factor 1/2 per edge, since at most one vertex of a component is fixed. Keep the target continuation for the named average separate from this prefix. Keep the rank words fixed until after pairing.

At source s group the r ≥ 1 singleton labels whose next alias is s+10. No intervening outer can fit since it and the next alias would each require at least nine steps. Each original exceptional source sends. A formal visit costs the same prescribed turn, preserves the preceding inner sign relation, and forces direct success at s. Allow the identical return with either source choice. If the all-send test passes directly, all 2^r choices at two units per return give 4^r, the old allowance.

If it fails, erase the pair at s and keep the 2^r−1 choices containing a visit. For a nonsilent inner leave the alias in place. With m such aliases at s+1, the number of possible restorations is at most m(n−r−m) ≤ 42. Indeed the outer has doubled difference ±3, the aliases ±1, and the r departures ±4. For a silent inner erase its alias at s+1 and unit release at s+2 too. This changes no direct test at s+1 and has at most n² ordered restorations. Count on the original labels, before dropping identities or dividing by the sample size.

The translated timing needed for each restoration is as follows.

* The outer is at most b−10. The silent release is at most b−9. Neither is in the final denied-A cohort. An earlier release on an erased label is older still.
* Restoring the outer site costs at most 1/512. Restoring the silent alias and its prescribed turn costs at most 1/1024. They are distinct labels. For another retained site, the older interval after erasure either starts at entry or spans both gaps. Use the positive base at least 1/2048 there. Reinsertion can raise the site cap to at most 1/512. Keep the subsequent turn and kind. This applies also to a specified last unselected outer.
* For a sampled name the silent exit turn is at most b−10, corresponding to turn 18 in the [marker table](ThreeGridPairs.md). Its factor is at most two. For an outer use the fourfold bound on its next prescribed site. Preserve named identities even when the erasure changes their pool at sampling. For an ordinary active ending without a later site the erased allowance is at least 1/2048 per lane and the restored basic charge is at most 1/512. Compare the optional last outer separately as above.
* An idle ending can lose the untouched-owner discount q once per restored label. Take q=1 outside the tracked cases. In the tracked cases q ≥ 19/20. Do the erasure before classifying histories by the word of the distinguished outer.

Consequently the restoration sum divided by the erased allowance is bounded by

    (42/128 + 14²/(128·256)) / q² < 1/2 ≤ 1−2^(−r).

The visit choices cover this amount even discarding the erased sign half. Process s in increasing order. A removed silent alias can have been the return of an earlier source. That source already allows either choice at the new rate, and its release can wait when the return disappears. A silent alias cannot be a later source. Keep the simultaneous exclusions for unprocessed dates and use the relaxed choices for processed dates as in [Return rate §3.3](ThreeGridReturnRate.md). The argument uses no extra-marker insertion or restart.

## Width correction after pairing

For an alias the resulting units at gaps below nine, nine, ten and above ten are 0,2,2,1. Maximizing over the four release sites of each cohort gives X=(2,2,2,2,1) and Y=(0,0,0,2,2) at alias offsets −1 through 3. The largest gap tested is 14, so an intervening outer cannot fit. Keep the alias offset for alignment entries.

For the first selected outer after a release, the unit gap-nine extreme is excluded by the same sign argument as at entry. A double can reach gap nine starting at site t+1+9 = 17−k. Thus only sites 17−k through 16 need twice the width-16 allowance. In a word starting at d count those sites in [d−1,d+3]. Width 32 adds one at d=16. Width 64 adds one at d=12 and two at d=16, whenever those words are present. Site 15 can be represented in either window. The correction is safe in both. Later insertions on one interval are already covered by the coarse factor four of [Reserved](ThreeGridReserved.md).

With c affected sites, multiply the positive selected part by at most 2^c **before** expanding the one inner to subsets. This uses at most one selection per date. Write F,D for the upward-rounded full and direct entries in mesh units. If F is zero the selected part vanishes. Otherwise the true selected part is bounded by F−D+1, including when F=D. Thus F+(2^c−1)(F−D+1) suffices. This requires the two entries to round the corresponding exact sums on the same mesh.

Run `python3 -IB docs/reduction/scripts/three_grid_pair_review.py` from the root. It checks the date counts, site ceilings, marker indices, idle and restoration inequalities, slot maxima and the correction on synthetic equal and unequal rounded entries through the actual [widen function](scripts/three_grid_aligned.py). The script checks finite side conditions only. In particular the witness erasure and the interpretation of the two word matrices still require proofs.
