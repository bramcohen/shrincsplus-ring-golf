# Paying the three named labels on first use

Use the lane payment of [First use §1](Uniform2754WorkerThreeFirstUse.md).
The opening price of an active cold label is a function of its **backward
lane**. The account produced by its first action then follows the existing
account rules. This gives a new bound on the physical count. It does not
give a comparison against the old grid sum.

The smallest change I find is a variant of [Idle.admit and
idleAnchor](../../src/Uniform2754CompleteIdleBins.lean#L148-L216) with
a separate opening price per lane. Keep the account type, the event, the
script used to filter seeds, the backward calculation, all the word rates
and the terminal table. In particular one can leave the original guides in
place for filtering. There is no need to construct a new archived account.

## What the guide certifies

[assign](../../src/Uniform2754ChainThreeAssign.lean#L52-L63) uses archived
guides for far and middle. Near uses
[endpoint](../../src/Uniform2754ChainThreePins.lean#L124-L130) followed by
[Journey.atCut](../../src/Uniform2754ChainThreeCut.lean#L108-L136), whose
unlit branch is ordinary fresh. For the new price use the encoded near
support and comparison path from [Changes §§2–4](ThreeGridChanges.md).
Keep its injection, membership and cold-start proofs as separate obligations.
An endpoint with offset equal to the full width cannot invoke the strict
offset hypothesis of `coldMarker`.

The old mark can constrain the support without being an action of the
suffix. [FirstUse.markReady](../../src/Uniform2754ChainThreeFirstUse.lean#L140-L156)
applies to a new suffix visit. At cut b its date must be at least
max(b,E−4), which rules out using this lemma on the prefix date j.
Merely replacing the initial account by fresh gives the ordinary density
price at b. That misses the later site tests.

## A local lemma for the physical count

Fix a target, projected record, support S for one named label and a
compatible admitted archive. Write w for the goal, p for the component of
`u.initial`, N for the cardinality of S, and τ for its
[traceRate](../../src/Uniform2754ChainRepairPhysicalTelescope.lean#L52-L72).
The account used in admission starts cold. Require that A is excluded
on this archive, using the physical witness as in Changes §4. Centered
is excluded by the start state. The price f is

* f(none) = N,
* f(p) = R(p) for B, C, D with
  `FirstUse w S b (earliest b p) (R p)`.

At b = 12 these dates are 16, 20 and 24. R is in full tape counts,
including the role normalization exactly once. Use the actual lane caps
of [NamedFold.laneSites](../../src/Uniform2754ChainThreeNamedFold.lean#L150-L161)
after proving the site certificates. The polynomial identity alone does
not supply those certificates.

Let D be the component of the archive slice, so D ⊆ S and every seed
in D satisfies the script reads. For `K ⊆ T` the exact output needed by
[paidUsing](../../src/Uniform2754ChainRepairSettlement.lean#L18-L27)
with F = f(p) τ is

* F ≥ 0,
* outside T, |D| ≤ F,
* in T, an input on `selectedSeeds` of D at status `orient T K i`
  with the requested fee at most F.

The selection filter matters. Idle reads impose no site test. Only the
selected subset has the required equality or inequality at 36.

### Changing the account at the first action

The following elementary transport avoids changing archive membership.
For a fixed run and row, `choose` at two accounts of equal hot state
produces actions with the same real predicate. Their allowed predicates
are equivalent and the targets have equal hot state. Indeed the discount
booleans may differ, but each true flag proves its own distance premise by
`due`. Idle preserves the state, ticket produces cold, and direct uses
`doneHot`. See [Choices](../../src/Uniform2754ChainRepairPhysicalChoices.lean#L17-L30)
and [Flow](../../src/Uniform2754ChainRepairPhysicalFlow.lean#L20-L50).
Induct on the remaining calendar using
[script](../../src/Uniform2754ChainRepairPhysicalCalendar.lean#L22-L28).
This transports program, reads for every seed, and final hot equality.
Literal equality of the action lists is unnecessary.

Peel off the initial idle words. Their rates are one. For each such
word at s with next lane q and active incoming lane l,
`earliest s l ≤ earliest (s+4) q`. Check
[advances](../../src/Uniform2754ChainRepairPhysicalPoolRule.lean#L49-L58)
against [earliest](../../src/Uniform2754ChainRepairPhysicalDiscount.lean#L20-L24).
In particular at 32 a following B gives B, both dates 36.
At 28 a following B gives C, both dates 36. The calendar ends at 36 in
steps of four. For none, `Idle.retreat` forces idle with next lane none.
Consequently the original E is a lower bound on the current active date.
Keep b fixed throughout this induction.

* **Direct.** Cold and non-dark imply toll one by cases on the run.
  The incoming lane is A, hence E ≤ s ≤ s + r.first. On D use
  `FirstUse.restrict` and `directReady` for
  `ordinary (Credit.done s r R)`. By
  [runAfter](../../src/Uniform2754ChainRepairPhysicalRunLe.lean#L55-L58)
  its next reserve is at most R times the run rate. The required live
  equivalence is the first conjunct of compatibility unfolded at this run.
* **Ticket.** Take the first visit u in the row. Its block is s.
  For an early visit E ≤ s. For a late visit E ≤ s+4 and failure of
  [now](../../src/Uniform2754ChainRepairPhysicalTiming.lean#L14)
  gives slot + 1 + grade ≥ 4. Thus in both cases u.date ≥ max(b,E−4)
  and u.date + 1 + grade ≥ E. Apply `markReady` on D for
  `marked u R`, then [markAfter](../../src/Uniform2754ChainRepairPhysicalMarkLe.lean#L26-L33).
* **No action.** The final state is cold, so the label is outside K.
  Outside T we have p = none, τ = 1 and |D| ≤ N. In T the terminal lane
  is B. Restrict the certificate to the selected seeds, which are off
  center at 36, and apply `FirstUse.input` with inactive bound N and
  active bound R. No active certificate is needed for p = none.

After either first action the replacement target has the same hot state
as the old target. Transport the tail as above, then use `execute` on D
and `telescope` with N and the remaining trace. Soundness follows from
`validSound` on the new ready account. By nonnegativity of the remaining
rates, the final reserve is at most F. For a selected label use `atEnd`
and `discount` on the selected subset. For an unselected one use
`unused` or |D| ≤ N in the fresh case, exactly as in
[finalCap](../../src/Uniform2754ChainRepairPhysicalFinalCap.lean#L29-L67).
This proves the local lemma, including the case where a label acts and
then ends unselected.

## From the local lemma to the opening fold

1. Use the slice in [Archive.admits](../../src/Uniform2754ChainRepairPhysicalAdmission.lean#L22-L40).
   Apply [renewBound](../../src/Uniform2754CompleteRenew.lean#L35-L41)
   only to ordinary fresh active labels still using the density rule.
   The expansion set is arbitrary in that lemma. Exclude every label
   using a first-use certificate, even if its filtering guide is fresh.
   In particular the named supports are unchanged. For other labels
   with initial lane none, either count directly using `Idle.retreat`
   or use `Idle.adapt`.
2. On the resulting slices use one invocation of `paidUsing` for all
   labels. For ordinary active labels take F to be initial reserve times
   trace rate, by the old execute and telescope proof on the expanded
   support. Expanded fresh accounts are ready on every set. For initial
   none use original cardinality. For named labels take F from the local
   lemma. The missing-team case K ⊈ T is still zero. Multiply the result
   by the density product from step 1. An expanded active fresh reserve
   is 2^46, so this recovers exactly its old debit. Every other factor
   is unchanged. This proves admission with
   `(∏ i, f i (u.initial g bs T K i)) * (∏ i, τ i) * Etable`.
3. In `idleAnchor` retain the witnessing trial from `unite` until after
   the physical lane exclusions. Admission alone does not assert them.
   Supply the exclusions for every retained archive and pass them on to
   the tagged sum. Replace `opening` in
   [idleTagEq and evaluateIdle](../../src/Uniform2754CompleteIdleBins.lean#L243-L276)
   by the nonnegative product of the f's. The factorization uses only
   constancy at fixed target and starting lanes. In the fiber proof
   require membership in the permitted starting set just for retained
   tags. Alternatively extend the opening by zero on disallowed lanes
   after proving they never occur. Carry this expression through
   `idleRolling`. No change to the single-word operation is needed.
4. At the first aligned step keep the number of named B lanes fixed
   within each fiber. Preserve the physical witness for
   [chainAdmit](../../src/Uniform2754ChainThreeNamedLink.lean#L128-L142)
   and use [cutStep](../../src/Uniform2754ChainThreeSuffixNamed.lean#L190-L204)
   with that count. When changing to the auxiliary near path, establish
   the corresponding absence of near service on that path. A lemma for
   the original bucket alone cannot be applied to an arbitrary archive.
5. Average this **new physical bound** over continuations of the target.
   Use the head split of [TargetAverage](../../src/Uniform2754ChainThreeTargetAverage.lean#L69-L111)
   and [NamedFold](../../src/Uniform2754ChainThreeNamedFold.lean#L93-L157).
   Keep a common target for all three factors, with the shape weight
   outside the product. The remaining factors must be continuation
   independent or majorized uniformly before taking this mean.
   `TargetAverage.chargeLe` would require dominating the old trimmed
   row pointwise, which the new smaller prices need not do.

This consumer is parametric in the opening certificates. It does not
extend the cut-12 numerical caps to late cuts. In particular retain the
terminal floor at 24 and the separate cut-28 treatment of
[rebooking](scripts/three_grid_rebooking.py#L50-L72).

## Where the row 10 difference comes from

At j = 11 a marked account dated 11 satisfies
[the distance test](../../src/Uniform2754ChainRepairPhysicalAccount.lean#L36-L42)
only from 24. The three dates are 16, 20, 24, so only D qualifies.
A fresh account never qualifies. Even as a numerical experiment, the
schedule (B, B/3, B/3) therefore gives an unproved saving on C. The
linear C coefficient drops from 107/4096 to 77/6144 while D rises
from 545/65536 to 77/6144.

Here are costs in ticks of 2⁻³² μG, including all cross terms. Use
[FirstUse.named](scripts/Uniform2754WorkerThreeFirstUse.py#L53-L70)
at each of the 4096 targets. In the C and D updates independently
substitute the rational b[r]/3 for c[r] or d[r] where indicated,
retaining the same shape weights. Use the original coefficient
assertions only for the unchanged polynomial. Call
[price](scripts/Uniform2754WorkerThreeFirstUse.py#L130-L166) with the
same j11 matrices, opening, tables and sharpen=False in every column,
then take the ceiling after multiplying by 2³².

| Row | Booked | Original | D only at B/3 | C only at B/3 | Both at B/3 |
|---:|---:|---:|---:|---:|---:|
| 9 | 11,835,736,064 | 11,127,932,791 | 14,829,102,434 | 8,830,337,242 | 11,916,891,550 |
| 10 | 18,926,755,840 | 18,370,352,733 | 24,322,172,057 | 14,674,984,937 | 19,665,344,637 |

Changing D first adds 5,951,819,324 ticks on row 10. Then changing C
saves 4,656,827,420. The net increase of 1,294,991,904 consumes the
556,403,107 margin and overshoots by 738,588,797. The order matters
for attributing mixed monomials. The two substitutions together exceed
row 9 by 81,155,486. Keeping the first-use prices leaves positive
margins of 707,803,273 and 556,403,107 on rows 9 and 10 respectively,
conditional on the physical and site premises above.
