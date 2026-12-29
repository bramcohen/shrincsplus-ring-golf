# Descent on the serviced player path at 2752

## The exact implication

Fix one sample ω and both secret halves in
[pay_cases](../../src/Uniform2752PlayerPathCases.lean). Suppress the
sample indices. Write z = Run p t x n for the serviced state, with
p the service, t the public program tree and x the label assignment.
The [Descent](../../src/Uniform2752PlayerPathCases.lean#L99-L109)
input is exactly

    0 < w z →
      InactiveVerify ∨ UpperFail ∨ InputEv ∨ OutputHit ∨
      Scan2754P.event P xs y.

This is pointwise. It is required even in
[pay_cases_keep](../../src/Uniform2752PlayerPathKeep.lean) without
an extra Keep premise on this implication. Neither the real run
nor a first differing sign is the antecedent. `InputEv` here is the
serviced event. The separate indexed `InputEvent` for common first
reads enters the union in `pay_cases`. The bounds 0 ≤ w ≤ 1 are
used in the surrounding inequalities. They cannot imply descent.
For instance take w constantly one, all four exceptions false and
xs empty. The helper set is empty and the first guard existential
is impossible for every y.

**From main.** `svc_of_descent` converts exactly this disjunction
to the service-side indicator inequality. `incl_real` in
[PlayerPathReal](../../src/Uniform2752PlayerPathReal.lean) handles
comparison with the real walk. No comparison loss is needed in the
following proof on a single serviced history.

**New.** The application must instantiate the parameters with the
following path data. These interfaces are hypotheses of the paper
proof below. In particular an arbitrary service does not supply a
verifier trace by its type.

1. A positive weight identifies a completed successful verification
   of the submitted message and bytes on this history. Recover its
   framed query, including cache reuse. Let y be the actual digest
   answer in the representation of `Draw2754P.read`, P the common
   decoder point for 2752, and xs the terminal digest core's sd list.
   It also suffices that xs contains every member of that list,
   by [event_mono](../../src/Uniform2754FinalPEvent.lean).
   These are the very arguments in the goal.
2. Write (p₀,τ) = read P y. Unless InactiveVerify, the place p₀ is
   active. Unless UpperFail, the trace and the selected computation
   agree through the upper identification of
   [Issue log §6.1](Uniform2754WorkerThreeIssueLog.md#61-terminal-implication)
   and [Deep read §6](Uniform2754WorkerThreeDeepRead.md#6-consequence-for-verification).
   In particular fix the opposite top operand and argument mark,
   profile, upper cuts, nonces and ordered operands, and the clear
   HT2, HT1, HT0 and owner addresses at p₀. The submitted HT0
   draw **packet** is the selected accepted offer at this place.
   Knowing its rank and carry alone does not give that equality.
   Use one fixed successful reference including the examined menu
   entries and the lower arrays. Follow τ's owner, turns and cuts
   in this reference whether or not τ was issued.
3. The public tape includes verification, with the prefix service,
   lookup log and cached replies synchronized through these reads.
   The first-read tests described below are included in InputEv and
   OutputHit on this sample. In particular the service must either
   supply agreement of the retained reply on a prescribed read or
   have a proved implication from disagreement to a paid event.
   Tape exhaustion, missing synchronization or a disagreement
   cannot be added to an event for free. Supply them as explicit
   exclusions or cover them in the chosen event bounds.

## Prefix invariant

Assume a positive weight and negate the first four alternatives.
At each prefix let H be the tickets from processed present sign
lookups at p₀. Include a lookup when processed, even if the subsequent
payload fails. Public reads and unsuccessful probes inside a lookup
do not issue helpers.

**From main.** [gathered and event](../../src/Uniform2754FinalPEvent.lean)
use existential membership, and [Event.onSet](../../src/Alias29ExternalEvent.lean)
uses the inclusion of that set as its helper family. The read and
sign invariants in [EagerInv](../../src/Alias29ColumnEagerInv.lean)
give `tinv_empty`, `Grow`, `etouch_props` and `ehqLookup_props`.

**New.** Induct on processed operations as in
[Opening grant §2](Uniform2754WorkerThreeOpeningGrant.md#2-exactly-the-helpers-of-a-processed-prefix).
A read preserves sd. An absent lookup adds no digest. The first
present lookup of a message prepends its digest and later lookups
of that message have the same fixed opening. Thus H increases by
set inclusion, and its final value is `gathered P core.sd p₀`.
Repetitions across distinct messages are harmless for this set.
One can prove just the inclusion into the final set by keeping a
witness in sd for each present lookup. The argument needs the
processed core, including accesses that the machine served from
cache.

Use k = Census.tier p₀ and width 16·2^k. At 2752 this tier is the
sum of the indicators lf₁ ≥ 960 and lf₃ ≥ 312. The machine profile
weights the second indicator by two. Identify the turns, ordinary
digits and guard word by [Opening grant §1](Uniform2754WorkerThreeOpeningGrant.md).
For a ticket q let u₋₁ be its owner and define

    child(i,b) = (2i+b) mod 2049
    uⱼ(q) = child(uⱼ₋₁(q), bitⱼ(q))
    vⱼ(q) = child(uⱼ₋₁(q), 1−bitⱼ(q)).

These are the successive `Event.path` sites and `Sibling` sites.
The mate bit is changed before reduction. Let Dⱼ be `Event.digits`
for j < 44 and D₄₄,D₄₅,D₄₆ the a,b,c components of `Event.last`.
The row caps Aⱼ on 0..3, 4..7, 8..31, 32..43, 44 and 45 are
respectively 7,6,8,7,11,35. The bounds follow from
[Paths.bounded](../../src/Alias29PathWord.lean) and
[GuardWord](../../src/Alias29ContactsGuard.lean).

Define C(H) by inserting each helper's 46 mate locations
(j,vⱼ,Dⱼ) and its leaf (45,u₄₅,13+D₄₆), closing downwards in
degree, and inserting (j,i,Aⱼ) for j < 45 when both child zeros
in row j+1 are present. Equivalently compute the maximum degree
per site from row 45 upwards, default −1, taking the cap when
both children are nonempty. The recursion proves monotonicity
by induction. Let Cᵢ be the closure immediately before public
read i and C* the final closure. Then Cᵢ ⊆ C*. A parent membership
by itself gives no child membership.

## The local backwards step

**From main.** [cached and Service.next](../../src/Uniform2754TransportBottomDriverService.lean)
reuse the stored answer. See [first_answer](../../src/Uniform2754TransportBottomDriverFirst.lean)
and [hist_suffix and cached_after](../../src/Uniform2752CoupledService.lean).
In the history induction a different read or a sign keeps lookup
of the packet unchanged, while a repeat inserts the same answer.

**New.** At each verifier call whose retained output has been
identified, go to the first public occurrence of its exact packet.
This may precede the verification. Use that occurrence's Cᵢ and
the corresponding reference. Internal signer queries do not create
public reads. Prove the following implication at each used address.

    Genuine retained output and no paid test
      ⇒ genuine ordered operands and every required source in Cᵢ.

Only the specified lower sources require membership. A test on
the service tape pays for a callback reply only after relating
the two. In the middle case take the physical address witness
of Lower descent §3.1, which uses the header and permits arbitrary
submitted operands. By `same_place` the locus of that address in
each of the four wire constructors is the widened owner place.
Its reduction modulo 2^40 therefore locates p₀. With the selected
menu at p₀, `found` identifies the protected target Z. At the first
occurrence the cache is empty and the index is in range, so
`nextLabel` returns Z. Equality of the tape label with Z would
give `mark` by [the first-read test](../../src/Uniform2754TransportBottomDriverOuterServiceMark.lean).
Use this only where the resolver uses the indicated tape word.
The address argument also applies to the quarter pair, but the
`selectedRegion` hypothesis of `owning` need not hold there.

There are four cases.

* **Owner tree.** Use [Lower descent §2](Uniform2754WorkerThreeLowerDescent.md#2-down-the-selected-owner-tree).
  At each reached parent the selected output identifies its packet
  among the examined entries by the local comparison and no-alias
  condition. A different packet with the protected output would
  be an output hit. The owner bit fixes which side continues.
  Starting with the ordered offer pair this determines the opposite
  node and quotient at each height. At the owner root apply
  [Root.unique](../../src/Uniform2754CallsAddress.lean) to packet
  equality to get both half endpoints in order. These endpoints
  are genuine. No row-zero membership follows yet.
* **Half or quarter unary and half pair.** Supply the address
  witness, first-read resolver agreement, `Retained`, `FromTable`
  and `Forward` of [Lower descent §3.3](Uniform2754WorkerThreeLowerDescent.md).
  Use [encode_eq](../../src/Uniform2754TransportWire.lean) for the
  label equality and [output_step](../../src/Uniform2754TransportBottomDriverOutput.lean).
  Its raw protected hit is excluded. By
  [recognized_iff](../../src/Uniform2754TransportBottomDriverRecognize.lean)
  the recognized output is examined and middle, has no first
  missing input, and supplies the actual address. Apply
  [same_place and pin_unique](../../src/Uniform2754TransportBottomDriverTarget.lean)
  to the recognized and selected address witnesses. This identifies
  the pin. Use [initial_q and initial_h](../../src/Uniform2754TransportQueueSiteAnswers.lean)
  and `Ring.unique` for the operands including the high bit.
  [quarter_ready and half_ready](../../src/Uniform2754TransportBottomDriverReady.lean)
  give the released sources. Require the release bits to imply
  membership in the projection of Cᵢ as in Opening grant §5.
  A half unary at e uses the half coordinate e for physical degree
  e+1. A quarter unary uses the quarter coordinate e+1. The half
  pair needs both ordered quarter zeros.
* **Quarter pair.** At this boundary take all examined nonces with
  the prescribed two row-two endpoints. Outside that packet set,
  equality to the selected label is an output hit. Inside it use
  saved-reply agreement and `pin_alias` at degree seven to identify
  the selected examined nonce. This fixes F138. A missing child
  would pass the unavailable-input test on the first missing side,
  left before right. Thus both row-two zeros belong to Cᵢ. This is
  the separate nonce case of Lower descent §4.1. For the outside
  test use the actual fallback reply or prove it is the tape word.
  A test solely on the latter cannot exclude an unrelated callback.
* **Rows 2..45.** Use [Lower descent §5.2](Uniform2754WorkerThreeLowerDescent.md)
  with the actual output projection. At a different packet a match
  with the reference output is precisely the tested output hit.
  At the prescribed packet all operand fields agree. If a required
  location is missing, its first missing slot has a genuine full
  operand, so the input test hits. Therefore all required sources
  are present, even for a pair with equal operand values. Each
  unary requires its next degree and each pair its two child zeros.

Transport every resulting membership to C*. When the argument
moves to another packet, use that packet's own first occurrence.
No global injectivity assumption on replies is used.

## Descent and the two top degrees of the last row

**New.** At a unary run with literal cut l, verification computes
outputs l−1 down to zero. Starting with the genuine endpoint,
induct from e = 0 upwards. For e < l the local step recovers the
genuine operand of degree e+1 with its membership. This is the
next output to identify, or the literal at l. At l = 0 the literal
is already the endpoint. It inherits only the membership present
at entry.

Apply this induction to the mate at row zero with l = D₀(τ).
It identifies F2, including when D₀ = 0. Only in that zero case
omit membership. On the active half undo all seven unary calls
and the half pair to get two genuine quarter zeros with membership.
Split by bit one. The mate gives F3 at degree D₁, using the entry
membership if zero. Undo the active seven and the nonce pair to
obtain the two genuine row-two endpoints and their membership.

For j = 2..45 maintain that the incoming ordered endpoints are
genuine and both degree-zero locations are in C*. The bit of τ
chooses uⱼ and vⱼ. On the mate the unary induction gives
F_(2+j) and (j,vⱼ,Dⱼ) ∈ C*, including the zero case. For j < 45
undo the full Aⱼ steps on the active branch, then apply the pair
case. Its operands are child(uⱼ,0), child(uⱼ,1) in order in row
j+1. This restores the invariant even when different paths merge
modulo 2049.

At j = 45 undo the active run to l = 13+D₄₆, at most 35. As in
[Lower descent §5.3](Uniform2754WorkerThreeLowerDescent.md#53-induction-and-the-two-exceptional-cuts),
the step at output degree 33 with projection C₁₃₁ recovers the
degree-34 operand with projection C₁₃₅. Use it exactly when l ≥ 34.
The step at output degree 34 with projection C₁₃₅ recovers the
low 128 bits of the seed reply at degree 35 exactly when l = 35.
The full submitted F1 is compared, including bit 128. Its initial
bound 135·2^121 does not imply it fits in 128 bits. The equality
at cut 35 supplies this stronger bound. No verifier call goes from
that reply to a secret. The mate has D₄₅ ≤ 13. This proves the
F1 identification and (45,u₄₅,13+D₄₆) ∈ C*.

## From the locations to the exact Lean event

**New.** Use the final helpers H at p₀ and their inclusion as the
tapes of `Event.onSet`. For j ≤ 44 a location (j,i,e) in C*
is either supplied by a helper mate there of degree at least e
or satisfies [Joined](../../src/Alias29ContactsRepair.lean) at
depth 45−j, time j+1 and site i. To prove this, use descending row
induction. At row 45 we need the statement only at degree zero.
A helper leaf supplies `Visited` at 46, and a helper mate supplies
`Sent` at 45. In the induction step a sufficiently high primitive
mate suffices immediately. Otherwise both child zeros must be
present by the maximum rule. For each child the alternatives
are `Joined` and `Sent`, exactly the recursion for `Joined`.
The child witnesses may differ.

At each ordinary mate the primitive case gives `GoodSend` and
the other case gives `Joined`, hence `Valid`. The sole skipped
case has j = 0 and digit zero, exactly the exception in
[covered](../../src/Alias29ExternalEvent.lean). For the guard
write a,b,c for τ's last word and use the three remaining tests
as in [Opening grant §4](Uniform2754WorkerThreeOpeningGrant.md#4-exact-correspondence-with-the-event).

* At the terminal sibling with degree b ≤ 13 a helper leaf always
  suffices. A helper sibling there has degree at least b. These
  are the two witnesses for `GuardS`.
* At the terminal leaf with degree 13+c a helper leaf has c' ≥ c.
  A helper sibling can suffice only at b' = 13 and c = 0.
  This gives `GuardT`.
* At the opposite mid with degree a, a helper mate of degree
  at least a gives `GuardR`. Otherwise each child is a helper
  leaf or sibling, hence a child of a helper mid. This supplies
  `GuardX` for each bit.

Unfold [Guard](../../src/Alias29ContactsGuard.lean), then
`Event.covered`, `Event.onSet` and `Scan2754P.event`. By the
helper invariant and `Event.set_mono` this gives the final
disjunct at exactly P,xs,y. Reintroducing the four exceptions
by cases proves Descent under the stated interfaces.

The target stops at the digest event. The additional signed-case
argument in [Issue log §6.1](Uniform2754WorkerThreeIssueLog.md#61-terminal-implication)
uses the same framed digest and equality of issued and submitted
fields to apply Bind and contradict freshness. It is needed for
the later log or signal conclusion. Descent itself requests no
signal or unsignedness proof. The concrete service instantiation
and the probability charges for the four exceptions remain
separate obligations.
