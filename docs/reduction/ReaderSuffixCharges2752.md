# Suffix projections and the paid classifier

## 1. Both sums use the same projection

Use SignLogInstalledGridCarrier2752 at 0254befc1. Put B = P.expanded n back.
For a usable ω set t = (P.link n).symm ω, u = t.1, d = t.2.2.2.
For any column i,j use g = P.gate u i j. In particular take this
gate **after** any Pool transport of the entire preparation. At index l
compute

    Run ((schema (P.layer u)).service d) (P.tree u) (P.labels u) l

on the weighted side. Its equality to the run with B.layer ω, B.suffix ω,
B.tree ω and B.labels ω is reflexivity by Template.expanded. This includes
the continuation, history and release map. No induction about execution
on Draw.lastTable is required. For example the exact statement in the
opens of the carrier file with its existing parameters is

```lean
theorem suffix_eq (ω : Live F T a D P.aux n) (l : ℕ) :
    let B := P.expanded n back
    let t := (P.link n).symm ω
    Run ((schema (B.layer ω)).service (B.suffix ω)) (B.tree ω) (B.labels ω) l =
      Run ((schema (P.layer t.1)).service t.2.2.2) (P.tree t.1) (P.labels t.1) l
```

The installed gate updates T and its placement proof. The second update
fullGate changes precisely these two fields again. In HitDQ substitute
g.Q and g.zavail, in HitMid g.M and g.hid, in HitUp g.U. These are
definitionally the projections on the expanded gate. DeepEvent takes
the same layer, labels, tree and tape. Hence each indicator, including
every witness in its existential, and each pre-answer test using those
projections is identical. This argument does not apply to an observer
of T itself.

For any such summand f set its value on dead copies to zero. Split the
sum over the carrier into its two subtypes and discard the zero sum.
Reindex the live subtype by link. Its membership proof is exactly the
eligible proof in u, by flatten and link. Sum out Tables D and P.spare,
giving the common factor card (Tables D) × card P.spare. The remaining
sum is over members and d with the original multiplicities of the row
tickets. Use the same reindexing before grouping into weighted classes
on both sides of §4.4.2. In particular the tape is never replaced by a
fresh tape conditional on seeing an active step. If the live member
uses a transported predicate, count that predicate at the transported
preparation as in ReaderPoolLaw2752. A change of the dead fallback
does not affect this proof.

## 2. Define policy and kind together

Use the R6 policy in ReaderService2752 §4 with the following choice of
its partial fees. Use Seed.seed around its base choice, on the actual
priced snapshots. Take First as the first branch of the kind definition.
On First choose seed. On its complement use the following simultaneous
return of kind and base choice. The base choice on First can be row
zero since the wrapper overrides it.

* On a missing snapshot take none and row 11. On sign, done and frame
  take none and row 0. On query (0,255) take suffix and row 6 before
  testing the cache. On any remaining cache hit take none and row 0.
* On remaining asks use the selectors of ReaderLiveCounts2752 §1 in
  their listed order. For a deep miss in the three respective laws
  return deep/2, guard/8, low/7. For a selected unavailable quarter
  zero return deep/2. For a selected middle operand return middle/1.
  For an unavailable upper input return upperI/9 on an interior and
  upperS/10 on a start. Each pair keeps the full fee. All decisions
  precede comparison to the guessed word. The mark guard changes only
  the mark. On the remaining choices return none and the underlying
  output policy with its allowed inactive fee. This includes the
  balance guards for ordered terminals.

For using the classifier in R6 the selectors must be implemented from
the panel and priced snapshot. Agreement with the physical selectors
and the disjointness needed for hit coverage are separate service and
replay obligations. The following budget holds even if different
selectors are used, provided the same decision supplies kinds and fees.

First on an ask is by definition the conjunction of an empty cache
lookup and Salt, Coef or Bottom. Use the full predicates including
the upper word restrictions and row/degree witness. Seed.unframed
excludes a frame. Modulo 256 the three cases give 2 by reducing the
salt congruence again, 1 directly, and 231 by Seed.bottom_low.
Thus 255 never takes seed. A repeated form fails First and skips
padding, hence takes none. Non-asks fail First and cannot return
seed. This also handles arbitrary malformed asks.

In the opens of ReaderLiveFees2752 with the Seed definitions in scope
the counting lemma is

```lean
theorem count_seed {n : ℕ} (kind : ℕ → Option LiveKind)
    (first : Fin n → Prop)
    (same : ∀ i : Fin n, kind i.val = some .seed ↔ first i) :
    liveJ kind n = ((Finset.univ.filter first).card : ℚ)
```

Use classical decidability. Expand kindCount and replace the range sum
by the sum over Fin n using Fin.sum_univ_eq_sum_range. Rewrite by same,
then sum_filter on the constant one and cast the cardinality. Apply
with first i = First (snaps i). Removing the four initial padding
actions preserves First since they cannot cache a form and translating
an issue changes no ask key. At suffix index l inspect the translated
ask and project earlier asks in order, skipping signs. The cache search
sees exactly the suffix ask keys followed by the four padding keys.
For a form those keys fail equality. For a non-form the cache result
is immaterial. This proves equality to suffix J on the replay of
ReaderService2752 §5. The grid uses the common suffix of §1.

## 3. Pointwise price

Take paid l to be the actual fee at the corresponding suffix action.
On First use Seed.choice_first, whose fee floorQ is row 6 by the
action table. Otherwise Seed.choice_other uses the base choice at the
actual memory and balance. Destruct the simultaneous return in §2.
Every some case gives exactly (actionTable2752 k.row).fee by reduction
of LiveKind.row. None requires only nonnegativity by validity, including
the cases with zeroed fee. Apply budget_of_paid of RowCharges2752 at
279e229b6 with total by equality for the suffix sum, or transitivity
for a larger bill. Substitute count_seed before this comparison.
Off usability use zero counts and a nonnegative bill. This proves
the arithmetic budget without replacing any inactive fee by the full
row price. The four initial actions pay separately. This proof supplies
no comparison of the bill with the source expectation.

## 4. Prior disclosure for deep and quarter reads

Use the primitive grants of ReaderServiceRule2752 §1. On the
unpacked suffix history take the union of sends from every routed
ticket. Define C by intersection of all supersets closed under the
unary and pair implications from kind, including the corresponding
quarter and half rules on the enlarged location type. The universal
set is one such superset. The intersection contains all sends and is
closed by applying each implication in each superset. Increasing the
sends decreases the family of supersets, hence increases C.

On a priced step at length h ≥ 4 the new unpacked history is the new
entry consed onto the previous unpacked history, since taking
(h+1)−4 entries of a cons takes h−4 from the tail. On the suffix use
the cons directly, with the sign annotation supplied by its message.
An ask contributes nothing, including a frame or a repeat. A sign
with no route contributes nothing. A routed sign contributes its
sends whether the payload is some or none, and the sends used for
the current sign already belong to the new C. This uses routing
by the ticket itself, independent of whether packing succeeds.
A halted step leaves C unchanged. Thus between any earlier and
later suffix indices the former C is included in the latter by
induction, also for a truncated final sign padding. Use membership
in C for both Δ.avail and zavail on their common locations.

In the context of Uniform2752CoupledDeepRule a local interface is

```lean
theorem returned_available {es : History sz} {q : Query} {c : DCell}
    (dec : deepAt Δ q = some c)
    (un : ∀ l a, kind Δ l = .unary a → Δ.avail es a = true →
      Δ.avail es l = true)
    (pair : ∀ l a b, kind Δ l = .pair a b → Δ.avail es a = true →
      Δ.avail es b = true → Δ.avail es l = true)
    (ret : deepRule Δ es c ≠ none) : Δ.avail es c.1 = true
```

A true outer guard in deepRule contradicts ret. Therefore the
location is not seed and miss is none. The out case contradicts
(deepAt_some Δ dec).1. In the unary case expand miss at the kind
equation. False availability gives some, so apply un with true.
In the pair case split on left availability and then right availability.
Either false gives some, hence pair applies. No converse about
genuine operands is needed. For QData.ans the outer guard gives
availability of both zeros on every nonempty return. The inner Presc
test may then fail. For either rule, if the varied location is an
input and unavailable, the result is none regardless of the guess,
even when a different input is the first miss.

Consequently, if the selected location is absent at l, an earlier
sign cannot read it by the send condition on payloads. No earlier
deep reply can expose its output and neither family can return
a prescription using it as an operand. In particular this covers
the row-two degree-zero output of a unary rule subsequently tested
at a quarter. These arguments concern actual returns. Comparing
complete stored tables on earlier histories would be stronger.

## 5. Coordinate law needed for eD

Use the forward experiment of ReaderPoolLaw2752 §§2–4, with
normalized owner records. Sum out posterior ticket multiplicities
by the decoder count **before** forming classes. In particular
do not condition here on h, its eligibility preimage, or an
installed table cell. Fix the base coins and raw, independent
dummy backgrounds, the other deep projections, their lifts and
all potential lifts for the varied coordinate, the normalized
records and remaining independent random choices including d.
For a seed freeze the high half of S instead. The genuine seed
and the background for its packet are separate.

The required factorization is that the normalized preparation
following these projections has a kernel independent of the varied
mark, with the same usable indicator, up to deterministic placement
and re-evaluation of granted payload fields. In this case the weight
of an allowed replacement x equals the common context weight times
the fraction of words projecting to x. Indeed the potential-lift
product is sampled before choosing the used entry, and sums to one
over all functions by distributing finite products. For a seed
there are exactly 2^128 equiprobable low halves. For C and W
count the inverse images as in ReaderLiveCounts2752 §5.
The induced table may move every downstream address. The h marginal
is irrelevant to this calculation after summation over its values.

To use this factorization, keep the normalized record and apply its
placement map again with the new row-two zeros. Require that path
routing and grants use only normalized data until they disclose
the varied label. Reapply the prior-disclosure result of §4 at
each earlier step on the witness run. Cached answers agree by the
common history, hidden input reads use the same tape, and any
returned prescription has unchanged output and operands. For
issues use the common route and granted-field comparison.
At l the packet, cache test and first unavailable side are thus
unchanged. All replacements lie in the same tested class. Sum
the single-guess inequalities of §4.4.3.4 by §1 and §4.4.2.

The normalized kernel and the granted-field comparison are real
premises. Uniformity of the completed ordinary table alone cannot
supply either. For instance an independent fair bit observed only
when zero has conditional mass one after that usability test.
This leaves an application check on the particular supplier.

## 6. Actual coefficient population

In Sampling of SignLogInstalledGridPool2752 open the full
Alias29.U2754.Images namespace. The needed sum, with representative
independence factored into the choice of f, is

```lean
theorem raw_layout_sum (f : (Packet → List ℕ) → ℚ) :
    (∑ r : RawTable, rawMass unpackCoefficients r * f (unpackCoefficients r)) =
      (∑ a : FieldTable, f (layoutOf a)) / fieldCount
```

Group the left sum by unpackCoefficients over its image layouts.
For each layout L, the fibre cardinal n is positive by mem_image.
Every term is (1/n/layouts.card) * f L. Summing cancels n in ℚ.
Factor out division by layouts.card, substitute layouts_card and
use layout_image followed by sum_image with layout_inj from
Uniform2754FinalLayouts21. The left side can also be used with
a function of raw that factors through layout **after** integrating
the unused decorations. For this variant group the integrated
summand by the same fibres.

FieldTable is the full dependent product over Packet. At packet
(l,t,k), the coordinate is Fin (P_F ^ (2*g+1)), g = min 12
(htN l − 12*k). Projecting by coefsOf gives all vectors of 2*g+1
field digits once each. Induct on length. At length zero the only
integer is zero. At successor n+1 split v into remainder and quotient
by P_F. The inverse of (r,q) is r + P_F*q, strictly below P_F^(n+1)
since r < P_F and q < P_F^n. These are exactly the head and recursive
input of coefsOf. Thus the product uniform measure is independent
uniform digits. There is one packet per layer, tree and group,
with no column index. For leaf lf the quotient by 12 is k and
the remainder is less than g by lf < htN l. Conversely for r < g
the leaf 12*k+r is in bounds and has these quotient and remainder.
Uniform2754ImagesLayout.layout and tailSize give 43,83,43,35
groups and last sizes 8,8,8,4 respectively. The last dimensions
are therefore 17,17,17,9, with 25 in each full group.

Apply after §1 and posterior summation. Genuine coefficient reads of
the installed table can depend on the raw representative. For this
application the suffix uses the independent ordinary background
on such form requests. The hypothesis on the remaining panel is
that its usable decision and its observations in the three sums
factor through layout with the independent exterior of UpperLaw.
No assertion of representative independence is made for the
installed table, a physical success event, or an arbitrary panel.

## 7. Repeated qualification and cuts

Index the qualified data by the actual (l,t,lf) and use one optional
screened digit word per index, as in IssuedLeaves §2.1. The route
may fail, in which case it contributes no cuts. For two qualifying
tickets at one index, evaluate the same stored function there.
If its value is some d and some d' then Option.some.inj gives d = d'.
This is where the comparison to the common child result and saved
screened record is needed for any implementation computing the words
separately. A bound of two starts per issue alone would be insufficient.

By Uniform2753CountScreen.start the cut is widths c − 1 − d c.
Substitute the widths of Uniform2752ScreenCensus, unchanged by
replacing target s. They agree with widthL for even l (54),
ordinary odd columns (43), and l = 3, c = 0 (42). Thus b = 0
is exactly start d c = 0, even on the short column. Apply
(screened_iff hl s d).mp to the stored screen and take its final
conjunct. Its filtered set has cardinal at most two. Each opening
of this leaf grants the same suffix of each chain beginning at b.
In the cons induction of §4, the available set for the leaf changes
from empty to those suffixes on first qualification and is unchanged
on every later qualification. Endpoints are separately public.
Consequently the union of start slots over any processed history
in one packet has at most 2*g elements, by summing those cardinalities
over its g leaves. Use this union even for tickets with absent payloads
when the route qualifies. Its ordered list in time of first grant
records every possibly read evaluation.

## 8. Replay of moved chain packets

Write X(0) for a start and X(s+1) for chainNodeOf the independent
word at idxL l t lf c s. By clsK a step exists exactly in the valid
index ranges with s+1 < W = widthL l c. Its physical address stepL
uses X(s), and on a folded column pairL of the endpoints. Other
coordinates in the address are indices. Membership of a query in
the step class uses the header, independent of its operands. For
UData.ans on the upper domain:

* Outside the chain branch compare fixedP and the fixed reply.
* On a chain with uavail false the result is none for the entire
  class. Neither W at that packet nor phys needs to agree.
* On a chain with uavail true compare the reconstructed stepL to
  the common query. Equal addresses give the same truth value
  for phys. On false both answers are none. On true use the word
  at the common index.

For an interior test s ≥ 1 vary the word at s−1. Since s+1 < W,
X(s) is not a final endpoint, so pairL for every column is fixed.
Only step s−1 changes its reply and only step s changes its address.
On a witness history with step s unavailable, every earlier
qualification of this leaf has b > s in this column by §7. Both
steps use the unavailable branch above. A sign disclosing X(b)
uses the fixed word at b−1 ≥ s. Thus both the preceding answer
and the moved address are hidden, including when s is the last
step. The normalized independent word gives the C atom of §4.4.5.2.3.

For a start vary the group polynomial subject to agreement on the
ordered prior grants in §7. No endpoint or step word changes.
Only start addresses may change. Every available start has its
evaluation recorded, so the address test agrees there. An earlier
qualified sign uses either the recorded start at b = 0 or the
unchanged word at b−1. The test point is absent from the list,
since 22*r+c+1 recovers r,c by quotient and remainder after
subtracting one, using chainsL_le. Apply ReaderMeasureRecheck2752
to the uniform vector of §6. A valid guess leaves the fraction
1/P_F and an invalid one leaves zero.

In both comparisons use induction up to the tested index. A common
prefix gives the same next command. Repeats use its cache and failed
prescriptions use its tape index. For other commands use the fixed
exterior and the sign argument above. This also proves that no
new earlier grant is introduced by the comparison. The tested
class, operand and availability are therefore unchanged. Apply
§4.4.2 separately to the two rates and add. The physical hypotheses
are the normalized independent step words, a common screened
record per qualified leaf, and invariance of other command inputs,
qualification and usability with endpoints fixed as in UpperLaw.
These are required on reached histories only.

## 9. Variations on the exposed source

This is the application of §§5–8 for a normalized source as
in ReaderNormalizedControl2752 or a saturated selector as in
ReaderSaturationAudit2752. The required property of the
implementation is that the control and examinations factor
through the indicated normalized data. It is not enough to
compare the outputs of two realized witnesses when existence
is tested afresh at a specific raw and deep array.

Use the following successful issue convention throughout
§§4–8. Inspect the current ticket in answering a sign. Add
its sends and upper suffixes to the persistent release only
if the pack succeeds. A failure adds neither. This corrects
the absent-response clauses of §§4 and 7. The presence test
is invariant by ReaderVisibleGrants2752 §§1–2. Use the
distinct digest mask and cache activity of ReaderMaskPlan2752.
The tests below all use the unfiltered reader with its own
responses, including when a physical sign would differ.

First sum the posterior and unused decorations, as in §5.
Fix the exposed nonchain upper projections, all public
controls and reply coordinates, complete independent
normalized owner blocks, selectors, starting salts, options
and tape by their generative indices. When varying a middle
label replace the owner block by its symbolic record and
complement sampling as in ReaderEndpointReplay2752 §5.
For upper or deep variations the entire normalized owner
block stays fixed. The following comparisons concern the
service and charged observations. They make no assertion
that the physical table itself stays fixed.

* For a changed deep projection keep the upper labels and
  all nonchain records. In particular the tree endpoints
  and every incoming owner target are identical. At each
  owner displace the valid zero-base quarter pairs to the
  newly computed ordinary zeros, permuting the complement
  as in ReaderPoolLaw2752 §10. Reading back the normalized
  pair at every valid site and nonce gives the old reply.
  Every later unary node and both linked half operands
  are therefore identical by induction on the chain, for
  all indices, not just those examined. Hence the full
  projected T, Pub and the upper inputs of the saturated
  alternative agree as well. The normalized success and
  duplicate decisions agree before any usability test.
  For suffix inquiries at a physical ring packet Q, the
  special comparison at a changed pair is the availability
  test in §4. Rejected operands cannot become a public
  background read, since Q decoding ignores operands.
  Malformed packets outside that permutation are unchanged.
* For two representatives of one layout use the same
  independent background at ordinary coefficient addresses,
  including an unused background for the genuine overwrite.
  The installed raw values need not agree. In the priced
  suffix the rule for those packets is the ordinary Form
  reply. The start polynomials, all live chain words, their
  true packet addresses and their endpoints agree. Thus
  the higher input e and the common success partition
  agree. This uses the zero predicate ranging over **all**
  representatives in UpperLaw §5.1, not one family of
  predicates per raw. The four decisions, all carries, the
  owner data and all exposed marks are identical. Neither
  the selector nor the private adversary tape depends on
  the representative after the stipulated independent
  extension. The tree and functions on annotated histories
  therefore coincide. Apply Service.next induction to get
  the same observations, including the terminal marker.
* For a changed upper start or internal step use the
  independent full step replies and move addresses as in
  §8. The endpoint projection of every chain is constant.
  In particular the other operand of a folded step is
  unchanged. The HT3 and all lower branches use the same
  input e and the same block by downward induction. A
  successful projection fixes the same return, absent
  projections use the same singleton block and all higher
  defaults agree. Consequently every stored judge answer,
  path and incoming owner carry agrees. Neither Pub nor
  a normalized owner reply has a moved chain address.
  Thus no activity, retention or duplicate decision changes.
  Only the chain values consulted at an authorized cut
  can change. For an interior use §8 at the witness step.
  For a start variation condition on the earlier disclosed
  evaluations of the same group. Every earlier authorized
  start is then equal. Nonzero cuts use the fixed independent
  preceding replies, even if the first step address moved.
  Unavailable steps skip for all addresses in their class.
  This gives the required earlier observation equality.

In all three cases compute the upper W* bits from their
projection or singleton at the same input, and the owner
failure bit from the same normalized first exit. The four
failure sets and usable are exactly equal. The probability
of a fixed conditional selector index is unchanged since
the failure sets, carry and scan are fixed. This proves the
kernel and branch comparisons, not just agreement of a
projection under the unconditional physical law.

## 10. Repeated upper qualification

For an issue qualifying at (l,t,f) take the stored successful
projection at that address in ReaderLookupSupport2752 §§10–11.
At layer l fix σ_l by the pair (t,f). Its quotient by the
corresponding radix determines the next higher index. Iterating
gives precisely the same ancestors, regardless of the lower
fields of the place. Starting at the selected HT3 pair, these
ancestors give the same target at each descent. For l > 0 the
child invocation whose judge supplies the digits of this
leaf is at tree number σ_l. Its projection, including the
accepted callback and full reply, is determined by that
number and the common input. This is the induction of UpperInputs
§6. At l = 0 the address determines the full p, hence the
same accepted owner callback by normalized control. Apply
AlignedUpper.digit in the former case or decoded at the
common answer in the latter. This proves per-column equality
before subtracting from width minus one. It includes every
successful annotated ticket with this route, not only those
seen in a particular physical sign. Absent replies never
qualify. In particular a successful repeated issue may use
different lower marks without adding another start of this
group. This supplies the common-record premise of §7.

## 11. Scope of the two small counterexamples

For row 4.2.3.1.1.4.3 take the uniform space Bool × Bool.
The independent ticket and pool bits disagree at (false,true)
and (true,false) and agree on the other two points. Conditioning
on ticket = true leaves equal masses on pool = false and
pool = true. The diagonal has agreement probability one, so
substitution would change the event by one half.

For row 4.4.4.5.3.1.3.1 use the same four points for label
and lift. A probe reading just the lift has probability one
half to equal the label. Choosing lift = label at each label
preserves support and changes the hit probability to one.
ReaderPoolLaw2752 §6 avoids the error by integrating the joint
choice with the conditional fibre weights and verifying the
comparison under the selected coupling. Neither example is
a claim of a failure of a physical implementation.
