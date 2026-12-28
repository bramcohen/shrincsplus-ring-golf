# Return prices after a direct run

A direct run that ends away from the target usually leaves a gap of one site. Only a singleton send needs the two-site allowance. Keeping this distinction through word 28 reduces the rolling charge without adding a field to the census. The change applies to each cut with the same four-lane transition law.

**Conditional paper result.** With the opening changes in §4 the eight unaligned cells at dates 4 through 6 fit their combined allocation on each row 0 through 10. Several individual cells still need a transfer within the row. This calculation assumes the [early restart comparison](Uniform2754WorkerThreeRestarts.md) and [first-use certificate](Uniform2754WorkerThreeFirstUse.md). It requires a new trace bound and a weighted version of the rolling comparison. The existing Lean price is unchanged.

## 1. The next payment after a release

Take a word starting at s≤28. A nonempty direct run R ends off center at u=s+R.finalBit≤s+4. Use the plain choice. The [release and common site lemmas](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Alias29ContactsPairSegment.lean#L34-L52) fix one site at u on all the seeds in the run. Its [radius](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Alias29ContactsPairChoice.lean#L27-L30) is one unless [R.wide](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Alias29ContactsSegment.lean#L18-L24) holds, which requires a singleton send. Keep the actual radius in the [departure construction](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairDepart.lean#L47-L62). Write M for the sparse mass at u, after the run's own turn factors.

**Gap.** Reflect the future turns if necessary to put the initial difference at λ=1 or 2. At u+h the helper lies in [λ·2^h,(λ+1)·2^h−1] relative to the transported target origin. For λ=1 and h≤9 the upper endpoint is at most 1023. For λ=2 and h≤8 it is at most 767. Every alias is at y+1024 or y+1025, with 0≤y<2^h. For any marker of date at least u the two oriented intervals from [First use §3](Uniform2754WorkerThreeFirstUse.md#3-named-roles) lie between 1024 and 1536 modulo 2049. Indeed H is between zero and 2^h−2n and 0≤x≤⌊n/2⌋. Thus a direct or marked appointment needs a gap of at least ten from a unit release and nine from a double release.

For each common destination at a gap h, [pin](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Alias29PinPrice.lean#L27-L41) bounds sparse mass by M·ceil(2^h/2049)/2^h. The following payments relative to M suffice in the lane **after** the run.

| Release | B | C | D |
|---|---:|---:|---:|
| Unit | 1/1024 | 1/1024 | 1/2048 |
| Possibly double | 1/512 | 1/512 | 1/2048 |

For D the [earliest site](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairPhysicalDiscount.lean#L20-L24) is s+16≥u+12. The paid slot of a late marker is no earlier, by [First use §1](Uniform2754WorkerThreeFirstUse.md#1-payment-on-a-cold-support). For B and C use the gap just proved. A is impossible immediately after a nonidle operation by [agreement](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairPhysicalPoolRule.lean#L41-L47). If the entire remaining trace is idle, M pays cardinality by sparsity. Leave survivors and the word starting at 32 unchanged.

### Terminal requests

For u close to 32 it would be too strong to ask for this price at **all** sites from 36 onward. Use the actual [terminal input](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Alias29PinFlexBill.lean#L10-L17) obligations instead. Up to the first payment all words since the release were idle. The start condition gives pending status at 36 and excludes a centered run.

* A run of toll one has a common prescribed alias at 36+first8 by the [terminal run argument](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairInput.lean#L17-L31). Use the gap bound there and then longPrice. For a dark run use cardinality.
* Every guard is at 44, at least twelve turns from u. Each [stamp](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Alias29PinFlexPick.lean#L10-L11) strictly before 44 is a proper marker of date at least 36 by [letter](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Alias29PinEndLink.lean#L28-L29). Apply the gap bound on the common-site subset. For a stamp at or beyond 44, clamp to 44. Equality beyond 44 at a fixed column determines the site at 44 by singleStep, as in the [stamp argument](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairInput.lean#L33-L62). The original sum over columns is unchanged.

## 2. Why the price can be used repeatedly

Work on one label of a compatible trace, on arbitrary subsets of the physical seeds realizing it. Prove the suffix comparison by induction on the number of words, with two possible starting hypotheses.

1. With a ready account, use the usual reserve on the backward lane.
2. With a first-use certificate, pay its lane allowance on the first nonidle operation or terminal selection, and the inactive mass if never used. For a release certificate use the terminal tests just proved.

Both conclusions use the same remaining product of rates. The terminal case is the old input statement or the direct tests above. For an idle step use idleLe in case 1. In case 2 carry the original certificate forward, since the [backward lanes](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairPhysicalPoolRule.lean#L49-L58) make its lower date valid for the eventual first use. A first mark builds a ready marked account on all subsets by store. Use markAfter and invoke case 1 for the tail. A mark with an existing account uses the original mark inequality.

On a direct step obtain the input sparse mass as in [runLe](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairPhysicalRunLe.lean#L72-L84) or from the first-use certificate at the common alias. Apply [paidAt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairDepart.lean#L19-L29) and [afterRun](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairRoll.lean#L19-L34). For a survivor or a word starting at 32 keep runAfter and case 1. Otherwise use the resulting fixed release site and mass M for case 2 at s+4. This pays the run's turn factors exactly once and replaces just the return factor in [runRate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairPhysicalRunLe.lean#L18-L22). In particular the smaller payment is justified on the actual continuation. It need not dominate the old reserve on a gone account.

This gives the analogue of the [trace inequality](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairPhysicalTelescope.lean#L53-L74) before grouping physical traces. Marks retain their original tariff and their division by three on D. The menu, masks and ranks are unchanged.

## 3. A factor on the old counts

Use the [Exact recurrence](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/docs/reduction/ThreeGridExact.md#L34-L41) with shape (k,a,i,m,e,r) and next census (i,A,B,C,D). Choose j,u,v labels from B,C,D respectively. Set

    h = j+u+v,     t = h−r,     q = max(0,t−a),
    d = min(v, max(q,v−r)).

For a valid term at s≤28 multiply its old weight by

    F(t,a,r,v) = (3/4)^d · 2^(−max(0,q−d)).

To prove this, use the actual leg before forgetting identities. The [links](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairPhysicalColors.lean#L18-L29) are the nonidle operations whose next lane is B, C or D. Of the h links, r are marks by [Body.stat](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairPhysicalBody.lean#L30-L37). This is the split in [exactCost](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairPhysicalBody.lean#L64-L75). The other t are direct exits. At most a can be singleton sends, since each such run [starts off center](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairPhysicalPoolView.lean#L40-L47) and counts toward [fresh](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairPhysicalLaneCount.lean#L22-L26). Thus at least q are unit exits.

If z direct exits take D, then max(0,v−r)≤z≤min(t,v). Each gains a factor 3/4 relative to 1/1536. At least max(0,q−z) unit exits remain in B or C and gain a factor 1/2 relative to 1/512. The resulting ratio increases by a factor 3/2 per step up to q and decreases by a factor 3/4 thereafter. Its maximum over the interval occurs at d.

Apply this upper **before** summing over assignments of v labels from D. It is constant at fixed shape, j,u,v and independent of the identities of the marked and returning labels. All the previous counting bounds on such a fiber can therefore be multiplied by F. In particular keep the original rank and marker supply for each shape and the [direct subset count](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754HighSourceRollingBlock.lean#L39-L43). The remaining weight, before multiplying by the supply and continuation, is

    h! choose(B,j) choose(C,u) choose(D,v) · 3^(−v)
      · choose(k+a−i,t) · 512^(−t) · F(t,a,r,v).

Keep the [admissibility and census update](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754HighSourceRollingBlock.lean#L23-L29). In the [split sum](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754HighSourceRollingPools.lean#L26-L33) retain v until after applying the factor. A single multiplier on the already merged u+v term would generally be wrong. No extra field persists to the next word. At s=32 use the original transition including its 1/256 direct price.

## 4. Opening at 8

Use the [early restart replay](Uniform2754WorkerThreeRestarts.md) with the following two changes.

* Every word-zero exit has radius one. The first alias from a different owner is at 7−k≥5 for width 16·2^k, so word zero uses only originally centered runs. The gap test from §1 changes A and B on these exits to 1/1024. Keep C and D at 1/2048.
* For the extra marker use its actual site time H=j+1+e+a, where here j is the miss date, e the positive restart length and a the marker generation. A word-zero exit at 1 through 4 needs H≥11. Charge 1/1024 through H=14 and 1/2048 at H=15. A word-four exit is at or after 5. A double release requires a singleton send at or after site 7−k, hence its release is at or after 8−k≥6. Either type needs H≥15. Since H≤j+9≤15, the only possible double case is at width 64. Use 1/512 there and 1/1024 at the other widths.

In the last test the extra date can precede the putative release if the generation is large. The [earlier extra comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/docs/reduction/ThreeGridRestarts.md#L45-L47) requires a preceding direct exit and at least nine turns to H. When its date precedes the release, H is at most seven turns after the release, already excluded. Thus the marker-date premise of §1 is available for every remaining case. Unused different owners keep their site prices. The atom fractions, the first-use multiplier on the extra after that site and the carrier conditioning are unchanged.

## 5. Reproduction

The [checker](scripts/Uniform2754WorkerThreeUnitReturn.py) uses the [restart checker](scripts/Uniform2754WorkerThreeRestarts.py) and the [scripts at 5fd7376c25](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/docs/reduction/scripts/three_grid_restarts.py#L195-L228). With the same toolchain, run from the repository root

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeUnitReturn.py
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeUnitReturn.py --pilot
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeUnitReturn.py --rows 0 1 2 3 4 5 6 7 8 9 10
```

The first command checks 1,534 gap cases and maximizes over all possible z in 112,840 count cases through total degree 29. Fresh counts greater than t have the same q as a=t. The pilot runs row 6. The last command checks the grouped roll against the ungrouped rational recurrence at every changed step of row 0 and prints all 88 cells. It uses the original scale 1/2 policy and full degree row+5.

Round the table at 32 and each earlier table up to multiples of 2⁻²⁴⁰. All weights are nonnegative. At degree H the checker clears 3^H for the D choices and 2^(11H) for the direct and correction factors, since 9t+2d+max(0,q−d)≤11t. Supply denominators are cleared separately. Sum each cell before rounding it up to ticks, then sum those integers. One μG is 2³² ticks.

## 6. Transfers inside one row

Take the exact excesses of the two date-4 cells over their individual bookings. Add these ticks to the respective dates and widths below and deduct their sum from date 6, width 16 of the same row. The last column is what remains **above the donor's bound**. All figures are ticks. The first two numeric columns sum only the eight cells in the replay.

| Row | Original sum | Upper sum | To date 4, width 32 | To date 4, width 64 | Donor slack after transfer |
|---:|---:|---:|---:|---:|---:|
| 0 | 32,768 | 1,819 | 0 | 0 | 2,803 |
| 1 | 155,648 | 71,482 | 0 | 0 | 46,193 |
| 2 | 1,769,472 | 994,179 | 0 | 0 | 538,245 |
| 3 | 12,939,264 | 7,906,053 | 0 | 0 | 3,556,989 |
| 4 | 65,605,632 | 42,972,308 | 0 | 0 | 15,956,802 |
| 5 | 250,982,400 | 175,397,512 | 0 | 528 | 53,090,184 |
| 6 | 771,915,776 | 568,359,924 | 0 | 25,447 | 142,584,419 |
| 7 | 1,955,004,416 | 1,520,922,771 | 645,388 | 136,597 | 303,532,744 |
| 8 | 4,251,205,632 | 3,453,621,263 | 5,207,206 | 452,126 | 556,286,857 |
| 9 | 8,036,491,264 | 6,792,389,068 | 17,989,472 | 1,180,870 | 868,589,057 |
| 10 | 13,591,900,160 | 11,790,877,119 | 42,857,370 | 2,528,808 | 1,262,296,972 |

The checker forms a candidate packed word in memory. It decodes all 132 date-width entries by [readInterior](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainThreeInvoice.lean#L68-L69), checks that only the three named entries can change, checks the eight bounds and verifies the full original row total. This preserves the [row sum identity](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainThreeInvoice.lean#L103-L117). No reserve or prune debit is spent. The [invoice](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainThreeInvoice.lean#L145-L165) requires nonnegative extras, so the transfer belongs in the cell allocation before testing excesses. The checker leaves the source table untouched.

## 7. Four paper checks for the two allocations

The [other allocation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/docs/reduction/ThreeGridRebooking.md#L1-L7) covers the same 88 early cells with the original restart prices and 17 later cells. Here the eight early cells in each row cover themselves. Both use the first two arguments below. At cut 8 no ordinary return in the prefix needs the last two. The first word has only unit departures, and §4 allows the full gap-nine fee on a possible double departure to an extra. At width 16 through date 11, [only first-word exits can return](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/docs/reduction/ThreeGridJ11.md#L40-L47) before the cut.

**First use.** Checked on physical supports. In [the archive bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754CompleteIdleBins.lean#L148-L167) fix the admitted trace and its backward lanes. For each cold label follow [First use §1](Uniform2754WorkerThreeFirstUse.md#1-payment-on-a-cold-support) on the slice realizing that trace. An idle prefix preserves the lower appointment date. The first direct run fixes one alias and pays by paidAt. A first mark pays by store, using the common site on each subset in Club.one. Either gives a ready account for the rest, with §2 here for repeated releases. Apply [paidUsing](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainRepairSettlement.lean#L18-L27) with each label's resulting bound. A label idle throughout pays cardinality off the terminal team and supplies the pending input on selectedSeeds if selected. This replaces the opening payment once. Only then enlarge to abstract lanes.

**Joint target average.** Checked before the grid comparison. In [costEq](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainThreeTrim.lean#L136-L148) use [splitTape and avgProd](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainThreeTargetBits.lean#L44-L59) and retain the inner mean over the actual suffix. Set every payment on an empty support to zero through [pruning](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainThreePrune.lean#L155-L165). Supports and rank codes through the cut are fixed by the head. For aligned cuts 12, 20 and 24, average the product of all three roles over one common 12-bit continuation, including [the terminal floor at 24](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/docs/reduction/ThreeGridRebooking.md#L39-L41). At cut 8 the head already includes δ=7−j bits of that continuation. Average the other 12−δ bits first, then the δ bits at fixed prefix through turn j, with [the carrier split](Uniform2754WorkerThreeRestarts.md#1-keep-the-carriers-first-turn) inside the mean. This gives a revised physical price. The old [byAverage](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/src/Uniform2754ChainThreeLabelFold.lean#L162-L168) still asks for the original grid sum.

**Slots.** Checked after pairing. For alias sites d−1 through d+3 the minimum gaps in X are 7 through 11 and in Y are 3 through 7. Maximize over each minimum and the next three gaps, using zero below nine, two at nine and ten, one thereafter. This gives [the two vectors](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/docs/reduction/ThreeGridSlots.md#L5-L12) (2,2,2,2,1) and (0,0,0,2,2). An intervening selected outer needs at least eighteen turns. Use the [alias site](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/docs/reduction/scripts/three_grid_pairs.py#L182-L195) even when alignment starts one turn later.

**Gap nine.** Checked for aligned width-16 cuts b=20,24,28 with at most fourteen originals. Write q for the untouched idle bound, taking q=1 without a discount. Use [the labelled comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/docs/reduction/ThreeGridReturnRate.md#L111-L223) before summing outer identities or expanding the signed rank tests. At source s≤b−11 the k exceptional labels remain identifiable from their singleton at s and next alias at s+10. Changing any such send to a visit preserves the preceding inner sign relation and makes s pass with the ranks fixed. If all sends pass, the 2ᵏ choices at two units give 4ᵏ. Otherwise erase the pair selected for s. If its inner was silent, erase its alias at s+1 and release at s+2≤b−9. Reinsertion can cost at most four on the next site or active ending, or 1/q on idle, by [the insertion bounds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3c7e2c1f8ea7b8e1a570c34aacb54f347a1769f2/docs/reduction/ThreeGridOuter.md#L22-L32). With m nonsilent aliases there are at most m(14−k−m)≤42 nonsilent pairs. The ratio is at most (42/128 + 14²/(128·256))/q² < 1/2 for q≥19/20, covered by choices containing a visit. Process sources in increasing order so an erased earlier return already has its two-unit comparison. This check leaves wider owners, later unaligned cuts and extra-marker insertions open.

These are paper arguments. The numerical certificates, the revised Lean inequalities and coverage of the remaining cells are separate obligations.
