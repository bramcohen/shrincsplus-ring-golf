# A pooled observation for every three-grid schedule

**Third paper change.** Keep [marked resizing](ThreeGridResize.md) and [both departure changes](ThreeGridGone.md). The reduced row below works at every active date, shape and atom. It removes the need to charge the full trace separately on every helper that touches a child. It does not imply a numerical budget. An optional refinement keeps the exact rank law and removes unnecessary offers before taking peaks.

## 1. One sufficient record per label

Use the names from [Trace](../../src/Uniform2754ChainThreeTrace.lean) and [Slots](../../src/Uniform2754ChainThreeSlots.lean). Write b=alignedStart j. For a fixed target tape t and label i, replace each physical view v at d<b by

    visit′  = v.visit
    send′   = v.send
    covers′ = fun _ => i ≠ 0 ∧ d < j ∧ ¬v.visit ∧ v.covers (!(bitAt t d))

Here i=0 denotes the inserted carrier. The child away from the target is the outer child. If the target turn is zero the sibling is on its right and the outer child is one. Reflection gives child zero for target turn one. Keep the direct flags even on skipped dates so the last direct landing can be read from the record. The two covers fields now agree. The record is sufficient for a **one-way** comparison.

* A pass before j from a visit or ranked alternative survives. For an immediate pass without a visit take the witness for the outer child. This one witness gives both new flags. No requirement is put on the actual inner contact.
* At j both covers fields are false. An actual miss has neither a visit nor a successful ranked alternative. It still misses.
* Restarts, restart misses and skips read no covers fields. Their tests are unchanged.

Consequently for each rank word satisfying the original requests, the same word satisfies the projected schedule. Prove this as inclusion of the filtered sets in [choices](../../src/Uniform2754ChainThreeWords.lean) by cases on the demand, using Holds.scheduleEq on the input side. At the miss the direction of implication for the positive service predicate reverses. The relaxed schedule can admit additional words.

### Map to the assembly

1. In Guide.restrict insert the projection after recordView, with the actual direction tape of that support test. Keep the old trace type. Guide.stable follows from the old equality of recordView, and invariant additionally uses equality of target bits through b. A profile index need not contain the target tape. The predicate on a given row is equality of **the projected** observations to its trace.
2. In physicalView apply the same deterministic map to both sides. Use projected charts in the [catalog](../../src/Uniform2754ChainThreeCatalog.lean), retaining the original owner and lights. In Holds.inRow replace the equality rewrite by membership under the inclusion above. In detail, start from Holds.sliced with the new filter and physical request. Only the rank membership changes on replacing the request. choicesFree still applies. This gives one covering row at weight one for every required bucket.
3. Repeat the trim and peak steps on the enlarged per-label supports. In [labelSeeds and localRows](../../src/Uniform2754ChainThreeGrid.lean) project before filtering or taking the image. For fixed head, target prefix invariance still holds. The samePrefix argument only needs equality of bits below b in the new observation. Membership in the projected local image again means nonempty support. Products over labels, rank inclusion-exclusion and color factors do not change. Retain each projected index **once**, including when many old catalog indices map to it.
4. The [book](../../src/Uniform2754ChainThreeBook.lean) keeps a common menu. The near image is still taken after selecting the original physical path by its now coarser observations. The injection and suffix comparison are unchanged. For far, middle and extra use the actual marker date on each projected support as before. Validity of restrictions uses inclusion in the initial assigned guide, without a need to bound the old sum of full-history prices by the new one.

## 2. Credit the last recorded site

For a cold ordinary nonrole or the cold carrier let d be the last date with any projected flag, u=d+1. If there is no flag, take ordinary fresh on the pooled support. Otherwise let σ be +1 or −1 according to whether the target bit is zero or one. The following tests are label-local.

* Visit gives relative site σ at u.
* For a send the alternate child is the sibling. The chosen child therefore has difference zero or 2σ. The zero case is impossible. At u=b it violates coldness. At u<b a centered helper necessarily sends or visits at the next turn, contradicting maximality. This is why the direct flags were kept on skips.
* A retained outer contact without a visit gives twice the difference equal to 3σ modulo 2049. Indeed the two possible differences doubled are 2σ and 3σ, and 2σ would be a visit. For target bit zero the site difference is 1026. This is exactly marker generation zero, offset zero at d. Reflect for target bit one.

Thus for the first two cases take the cheaper of fresh and ordinary gone at u, using massAt u on the new support. The proof in the departure note uses Released with bound two, covering both differences. For the outer case use the grade-zero marked account at date d and massAt u. Apply [normalizedMark and saved](../../src/Uniform2754ChainThreeMarked.lean) with block d, slot zero, generation and grade zero, and offset zero as in farGuide for shape zero. The site just proved gives the required mark for every seed. Use rateBound and sparseOfBound at u, stable on subsets, as in marked resizing. No search for a time or grade is involved. Empty fibers satisfy the same pointwise statements vacuously. A cold send branch discarded by the cheaper-price test retains fresh. A hot label retains centered. Make the same account selection in feeAt.

For a fixed prefix count through u, the active fee on each of these cold exits is at most its normalized prefix count divided by 512. The outer generation-zero multiplier is 1/512. [RepairWindow.tariff](../../src/Uniform2754ChainRepairWindow.lean) uses [Flex.reused](../../src/Alias29PinFlexClub.lean) with [lag nine](../../src/Alias29PinFlexDelay.lean). The lag ten in [Positive](../../src/Uniform2754OrdinaryDelay.lean) requires strictly positive offset. Later discounts may only help. Idle still uses the actual cardinality. When a label has no record at all, every seed in its cold fiber shares the empty record. One peak at b costs at most ceil(w·2ᵇ/2049)/(w·2ᵇ) in normalized units. No sum over possible unobserved inner hits is appropriate.

## 3. Optional split by necessary helpers

To reproduce the pooling of [the early comparison](ThreeGridEarly.md) exactly on its branch, erase even unnecessary direct flags there. A cover by rectangles permits this without dropping other schedules.

Keep carrier and all marked labels available. For each ordinary label retain its reduced record only when selected. For the others use the single always-true predicate, or a fixed owner and terminal class filter. Class filters must be shared by all branches of the split. For a subset J of selected ordinary labels, form the pass tests using only these labels and the always available roles. At misses require failure of the retained tests. Erasing an offer at a miss preserves a physical miss. For a fixed collection of ranks and actual paths, satisfaction of all **pass** tests is monotone in J. The full set succeeds on the event to be covered. Choose an inclusion-minimal successful set. Assign rank words to the row of J only if all pass tests hold and each single deletion loses at least one of them. Each such check uses only labels in J and the always available roles. If several minimal sets exist the sum may pay more than once. Do not require the unobserved labels to have failed alternative certificates.

To force equal-owner priority, keep those ordinary labels always available and apply minimality only to additions. One may also restrict base service to their initial aligned stretches. In that case use the initial stretch as the base observation and allow addition of the rest of that label's record. The full choice must recover all reduced pass tests. Before charging the added labels, all rows with no additions use the same pooled supports for the unselected helpers. Cold unobserved ordinary labels use exactRate and fresh, centered ones use their common site. In particular off-owner cold labels need no observations or proof of absence of contact.

A loss on deletion is a disjunction over dates, possibly in different rank words. For a product of word predicates, assign to each selected addition a date witnessing loss. Filter the rank word at that date by success with and failure without that addition. Keep the other ordinary rank tests. Either sum over these choices for a cover or require the **first** such loss by testing nonloss at all preceding dates. The latter avoids repeated payment for several losses of the same helper. All predicates are now word-local and no future rank is read. This split needs a custom choices filter. It does not follow by independently subtracting upper bounds for omitted offers.

This optional split and the single projected schedule are alternative covering books. The all-schedule calculation can use the first two sections alone. A small charge on the no-addition branch does not certify the other branches.
