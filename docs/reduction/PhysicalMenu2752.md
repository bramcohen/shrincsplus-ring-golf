# Active menu replay for the capped signer

**Paper verdict.** The symbolic replay in [PhysicalMenu §§3–4](Uniform2754WorkerThreePhysicalMenu.md)
passes for the isolated zero-base owner of `SignerLog.sub`, with activity as
in [ReaderMeasureProof §2](ReaderMeasureProof2752.md). The reader prefix
claim holds through the choice of a hidden test, excluding its outcome.
Neither claim gives equality of physical traces. For example, change a
selected quarter zero from 0 to 1 with neither value excluded. Its live
slot now starts with a different triple. The half that selected it must
have read it, so even the half's degree-seven packet differs. With capture
digit zero its saved quarter mark differs as well. Freezing the oracle at
the new address would impose an extra condition on a previously free word.

This checks the local replay and counting argument. It uses the isolated
owner entry layout, valid table and disjoint frames, the packet encodings,
and the service grant rules. It does not construct a machine launch from
an arbitrary player history or identify the old sign image with the capped one.

## Fixing a record

Fix the place, incoming carry, launch parameters and a successful first
return from cleared flags. Use both passes through that return, including
discarded work. Require distinct projected outputs among **completed keys**
at each fixed row, site and degree. A hit adds no key. No test refers to
unused entries of the abstract tree. In particular one cannot assume
unconditional tip uniqueness for [OwnerModel](https://github.com/bramcohen/shrincsplus-ring-golf/blob/751637558/src/SignLogOwnerModel2752.lean).
Constant zero answers already identify the first two tip inputs.

For owner z and sides a,b in {0,1}, the quarter at site 4z+2a+b
uses local slot 5(2a+b)+v, the half at 2z+a uses 20+25a+h.
Quarter indices are below 5. The half and tip caps for 16, 32, 64
owners are respectively (25,616), (17,274), (15,211). For i=w²+j
with w the integer square root, P(i) is (w,j) for j<w and (j−w,w)
otherwise. Its inverse at (l,r) is l²+r for l>r and r²+r+l
otherwise. The maximum component is w, giving the caps by applying
this twice to the last tip index. See [Lower inputs §3](Uniform2754WorkerThreeLowerInputs.md).

Follow the saved winning links, descending to the two children of
each join. Their disjoint subtrees cover every owner once. Each tip i
points to P(i), each such half h to P(h). These targets are live since
a parent is completed only after both children, and links persist.
Thus every site has one selected examined index even if several parents
share it. Erase its degrees 0 through 7 for quarters and 1 through 7
for halves. Keep all half zeros. This gives 46 variables per owner.

Keep the chronology by symbolic key and degree, control and heap data,
links, remaining projections and a single full word per distinct root,
join or draw packet. Erase menu addresses, raw menu words, scratch and
capture data. Call this record t. For each variable j, E(j) contains
the other examined labels at its site and degree, hence at most 4 or
24 values. None is erased. The allowed box is the product of their
complements in A = Fin (131 · 2^121).

## Reconstructing the physical cells

Insert any tuple x in the box, obtaining labels L. Prescribe the
projection of each chain reply to be L at its symbolic key. Compute
addresses anew in the following order.

* Quarter seven takes the nonce and the zero pair.
* Each lower degree takes the preceding higher label of that index.
* Half seven takes the ordered quarter zeros at P(h), including every
  use of a selected quarter by an unselected half.
* Descend the half by the same unary rule.

Keep the distinct full words in t. At fixed x the prescriptions are
consistent and have constant cardinality. Indeed the decoded ring header
separates site, row, degree and call form by `Ring.unique`. Nonces
separate quarter tops. Distinct indices at a unary step have distinct
preceding labels by the box and activity. Distinct half indices have
different P pairs, hence a different quarter label on some side.
The root, join and draw formats are separate from these menu packets.
Equality between an old and a new address across *different* x needs
no separation. Only the prescriptions at the current x apply.

## Replay induction

For a table H the following equivalence is the cylinder lemma. The
left side includes existence of the successful return.

    active(H) ∧ record(H) = t ∧ variables(H) = x
      ↔ every reconstructed cell has its prescribed projection or full word in H.

Reading the calls in order proves necessity. For sufficiency induct on
the finite sequence of control transitions of the witness, expanding
a chain transition by descending degree. Use the following relation at
each boundary.

1. The control location, pending sides, return frames, counts, carry,
   row starts and live heap entries agree, including flags, links and
   order. For a partially written record compare only initialized fields.
2. The hot set is exactly the completed keys on both sides. At each hot
   slot its first triple equals **its own** degree-zero label. Its second
   triple is its own captured label. The nonce or child addresses are
   the prescribed ones. A pending fill carries the already written links
   and its current degree's own triple. Cold payloads are unrestricted.
3. Pending heap operations have the same child indices and cursors.
   Hash inputs in transit are compared by the reconstruction above.
   Scratch overwritten before use needs no relation.

Start with empty rows and cold flags. In terms of [R9aMenu](https://github.com/bramcohen/shrincsplus-ring-golf/blob/87cc02489/docs/reduction/R9aMenu2752.md)
retain the two layouts and `Live.Rows` of `Live.Book`. Replace
`Cache.Payload.root` for quarters by the two individual equations in
(2). Strengthen `Meta` to the actual P targets. The existential live
targets alone do not identify a selected nonce. The original paired
fill lemma requires equal roots, so cannot be invoked for a changed
quarter zero.

* The row end and side determine i and h. Write the half pointer at
  +16+4a of the tip before checking +56 of the slot. A hot half skips
  its children. On a cold half write each quarter pointer at +48+4b
  before testing that quarter. The same keys imply the same branches.
  A hot quarter supplies its own endpoint without another call.
* A cold quarter starts from the prescribed nonce packet. The answer
  projects to L at seven. At a positive degree the next request uses
  just that projection with the next header, proving the descending
  step. The digit comparison saves a triple without changing the next
  input. At zero the endpoint, mark, nonce and final flag 131 establish
  (2). The 64-byte stride separates other slots. The two pointers now
  give exactly the reconstructed half input. The same descending proof
  fills the half, preserving its two links. Both half endpoints agree
  across runs because their zeros were retained.
* The tip root therefore has identical operands. Its full answer gives
  identical row data and comparisons. Appending writes the same links
  and increments the same end. At a join, equal ordered children give
  equal bucket tests, tie decisions and cursor advances. If another
  child is demanded the saved continuation is identical. Otherwise the
  join packet and answer agree. Heap swaps copy links with their entries,
  preserving ancestry. The offer uses the same root and draw word, so
  acceptance, cap checks, carry updates and the next pass agree. A resume
  restores the same pending indices and consults the current hot set.
  This argument uses no freshness of a repeated draw or join.
* No branch reads a captured mark to choose a parent. Hence no earlier
  return is possible, and the same successful return recovers the same
  winning links. Inspecting precisely the completed keys proves activity
  by the box. Reading along the winning links recovers x.

## Exact weight

Write N for the number of cells in the normalized block, W for the
answer alphabet size, k for the number of examined chain positions
and f for the number of distinct fixed full words. Let b(a) count
words projecting to a and ν(a)=b(a)/W. Restriction to the prescribed
cells and their complement is a bijection, separately for each x.
The cylinder therefore contains

    W^(N−k−f) · ∏_{fixed chain positions i} b(L_i) · ∏_j b(x_j)

tables. The complement can move but its size cannot. In particular
there is no factor for an unexamined nonce, even one that would repeat
a label. Deterministic recovery of t and x makes the cylinders disjoint.
When conditioning on physical statuses use the same incoming carry.
The preceding blocks are unchanged and the outgoing carry agrees by
replay, so all subsequent status tests with their blocks fixed agree
by induction. This also covers a place whose use is disabled above it.

For service sampling, realize each selected lift by an independent
table with one uniform member of each projection fibre. Reading it at
x_j has the required conditional law, since summing all unused entries
gives one. Use a separate independent background word at every address,
reading it on the complement. Likewise sum out unused background words.
Thus one may freeze the **whole** lift tables and background in the
expanded space. Freezing a single realized lift would determine x_j.
For a fixed j and all other coordinates fixed the relative weight is
exactly ν(a) on a outside E(j).

## Prefix induction and Lean target

Work on the source service of [ReaderMeasureProof §5](ReaderMeasureProof2752.md),
after marginalizing the destination choices. At a fixed step i use the
uncached ask and decode conditions of [HitMid](../../src/ReaderGrid2752.lean).
Define a partial probe returning the selected variable and operand
before testing equality. For unary require a hidden selected input.
For half take the first hidden side whose operand is outside its E,
left before right. Return none otherwise. A probe with an operand
outside the encoding image can never hit and can be discarded.

Take a witness selecting j. Vary j alone in its allowed set. Induct up
to i on the visible history and continuation, including the release
state. In the witness j is hidden at every earlier boundary by monotone
grants. At equal histories the next instruction is the same.

1. A repeated ask reads the same cache. A sign uses the same message,
   service choices, selected links and grant positions. Every exposed
   label belongs to the resulting closure, which still omits j. Thus
   the exposed fields agree, and the same grants give the same closure.
2. For an uncached packet the header classification is fixed. In the
   middle family enumerate completed keys once in completion order.
   An input referencing j skips its **candidate**, even at an earlier
   accidental equality. Every unskipped input is unchanged. The first
   unskipped match is consequently the same, or both scans fall through
   to the same tape. Do not decide fallback by testing membership in the
   moving physical prescription set.
3. A changed *output* would have to be the selected lift at j. For
   quarter seven a serving quarter pair requires both deep children.
   For half seven the selected pair requires both selected quarter zeros.
   For lower degrees the selected unary requires the next higher label.
   In each case closure would already expose j, a contradiction. Other
   families use fixed data. Hence the reply and next state agree.

At i the live query, cache status and decoded ring agree. Eligibility
uses only the common hidden predicate, operands and fixed exclusions.
In particular a left eligible miss does not authorize a right test.
This proves the following proposed local conclusion with `readAt` the
partial probe just defined, using decoded labels. It is deliberately
partial so that a step with no eligible operand incurs no artificial hit.

```lean
open Uniform2754.Menu Uniform2754.Menu.Transport in
def StableAt {D : Type} [Fintype D] [DecidableEq D]
    (E : D → Finset Label) (readAt : (D → Label) → Option (D × Label)) : Prop :=
  ∀ x ∈ box E, ∀ j a, readAt x = some (j, a) →
    ∀ y ∈ box E, (∀ k, k ≠ j → x k = y k) → readAt y = some (j, a)
```

This is the choice equality of [Probe.Blind](../../src/Uniform2754TransportBottomDriverProbe.lean)
on actual tests. The unary branch of `Account.selected` alone omits
the hidden check. Keep that check from `MData.Hit`. For the four
arguments of [Seed.middle](../../src/Uniform2752CoupledMiddle.lean),
`VarSel` follows by tagging a source variable exactly at its selected
index, `FixedIn` because every other half operand is an examined quarter
zero, `ValOut` by the box and `UniqueM` by packet separation and the
one-candidate-per-key rule.

For each j partition by everything except x_j. By StableAt, if one
point tests j, the entire fibre tests j with the same guess. Its hit
mass divided by its test mass is at most m/(1−24m), since the numerator
before normalization is at most m and the allowed mass is at least
1−24m. Empty or zero-weight fibres satisfy the undivided inequality.
Sum for j and i. The tests at one step are disjoint and imply a charged
middle step, giving the `eM` input of
[gridBounds_of_gates_pop](../../src/ReaderPopulation2752.lean):

```lean
(∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s
```

Here the sums use the source marginal identification of the grid.
The uniform-product lemma `fibre_hits` alone cannot justify that
identification or replace the weighted fibre calculation.

## Direct finite-sum transcription

The following version avoids choosing a dummy coordinate when D is
empty. Work in `Uniform2754.Menu.Transport.Probe`, importing
`Uniform2754TransportBottomDriverProbe`. Take `r` for readAt, and
use classical decidability.

```lean
variable {D : Type} [Fintype D] [DecidableEq D]
  (E : D → Finset Label) (r : (D → Label) → Option (D × Label))

def wins (x : D → Label) : Prop := ∃ j, r x = some (j, x j)

theorem partial_average (small : ∀ i, (E i).card ≤ 24)
    (stable : StableAt E r) :
    (∑ x ∈ (box E).filter (wins r), weight E x) ≤
      (∑ y ∈ (box E).filter (fun y => r y ≠ none), weight E y) * ceiling
```

If there is no winning point in the box, the left sum vanishes and
the right side is nonnegative. Otherwise take any winning pair as
default and let q be r with that default. Use the subset of `edits E q`
whose starting point wins. Each winning x has q(x)=(j,x(j)) by
injectivity of some, so all allowed edits at j belong to this subset.
By `legal` the edited point y belongs to the box. Stability gives
r(y)=some(j,x(j)), so it is charged and q(y)=q(x). Recover the input
pair as (update y j (q(y)).2, y(j)), where j=(q(y)).1. This proves
injectivity on the subset without assuming blindness at default hits.

Expand each winning weight by `sum_atom`. For each allowed u use
`transfer` to rewrite weight(x)·atom(j,u) as weight(y)·atom(j,x(j)).
Apply `limits` and `positive`, sum over the injection, then enlarge
its image to the charged set by nonnegativity. This proves the displayed
inequality. Multiplying by a nonnegative frozen-context weight and
summing gives the same bound for a mixture of boxes.

[ReaderPartialProbe2752](../../src/ReaderPartialProbe2752.lean) transcribes this finite-sum lemma. The physical premise is `StableAt`.

## Machine endpoint and grid interfaces

On the existing `Signer.MenuChain` types, use independent label streams
`L : ℕ → Triple` for each completed slot and each run. The exact local
premises and result are

```lean
def Follows (q : Hash) (s : MachineState) (hdr : Word) (base nonce : ℕ)
    (L : ℕ → Triple) : Prop :=
  absorb q hdr (pairTag base nonce) (load s (s.getReg .x6))
    (load s (s.getReg .x7)) = L 7 ∧
  ∀ n < 7, absorb q hdr (serial base n) (L (n+1)) zero = L n

theorem installed (h : Follows q s hdr base nonce L) (hd : d ≤ 7)
    (done : Done s t hdr dest (spec q s hdr base d nonce)) :
    load t dest = L 0 ∧ load t (dest+24) = L d
```

For n ≤ 7 and d ≤ n prove walk at L n equals (L 0,L d).
At zero d is zero. At successor n+1 the unary premise gives L n.
If d=n+1 the saved value is immediate but the recursive endpoint is
still needed. Prove the first projection independently for arbitrary d
by descent on n, then use it in this branch. Otherwise d ≤ n and
the pair follows by induction. Apply the pair premise and Done.root
and Done.mark. Two applications of installed give the replacement
fields for Payload, indexed by slot x with streams S and T:

    leftRoot  : load s (addrOf x) = S x 0
    rightRoot : load t (addrOf x) = T x 0
    halfZero  : 20 ≤ x.2.val → S x 0 = T x 0

At halves recover the old root equality by transitivity in reverse
order. Keep both Small fields. For a quarter key (o,a,b,v), require
each low link word to equal v. For a half key (o,a,h), require for
each b membership of (o,a,b,P(h)[b]) in the live set and equality
of each projected link to that slot's address. This implies the old
Meta by choosing that slot, and is monotone under live set inclusion.
These are proposed additional record fields for a separate replay
relation. General A5 users still have their original equality relation.

For the grid use one context c per frozen exterior **and step**,
with its own finite D(c), exclusions, nonnegative scale and partial
probe. Equivalently one may put the step outside the context and
sum the resulting inequality over steps. With H(c) the sum of weights
on wins and T(c) the sum on eligible points, the two accounting inputs
are upper coverage of the grid M sum by ∑ scale(c) H(c), and lower
coverage of the grid Z sum by ∑ scale(c) T(c). They follow from
the union indicator bound, the source marginal and the one test per
charged step above. No individual grid point must pay for its own hit.
Apply partial_average separately at c, multiply by scale(c), then sum
and factor the common ceiling. It equals readerGamma by the definitions
of Menu.m and readerM. This gives the exact eM type even for empty D(c).

[PhysicalMenuEndpoints2752](../../src/PhysicalMenuEndpoints2752.lean) gives the single-chain equations and the recovery of equal half roots.

[ReaderMenuGrid2752](../../src/ReaderMenuGrid2752.lean) proves `partial_eM` with the two marginal inequalities as explicit inputs.

## From a live middle request to StableAt

Parameterize one step by an active uncached middle request predicate,
its ring r, history es and hidden function h. Give r and es arbitrary
values outside the predicate, where the probe returns none. For the
active case define the graph

    probe = some (j,a) ↔
      selected M h es r = some (j,encode a) ∧ h es j.

This is a partial function by encode_eq. Implement it by choosing a
witness only in a nonempty graph. On M.Hit, the unary clause supplies
the missing hidden check directly. Each half clause contains hidden
in Elig and the right clause also contains failure of left eligibility.
Together with val j = encode (x j) these give wins. No converse is
needed to upper bound actual hits.

At a selected input, prefix replay supplies continued activity, the
same ring and pointwise equality of hidden predicates at the two
histories. The frozen record supplies equality of kind, selU, sel and
E. Expand Elig to get equality on both sides, then expand selected.
The graph transports with the very same j and a. This yields StableAt
even when the new point misses. The hypotheses require prefix agreement
only at active requests with the varied coordinate hidden. They impose
no condition on later replies or the assignment of dummy values.

[ReaderMenuChoice2752](../../src/ReaderMenuChoice2752.lean) supplies the eligibility graph, hit projection and transport to StableAt.

## Reviewed payload and links

Retain both mark bounds and both mark equations. Use the actual
extraction of the two 32-bit lanes, with zero extension for addresses.
For an arbitrary slot type I let index, address, nonce and child be the
two slot projections, the prescribed Fin 5 nonce, and the two prescribed
quarter targets. At the physical instantiation child uses P(h)[b].
For each completed slot x require, in addition to Endpoints,

    leftMark  : load s (address x + 24) = S ds
    rightMark : load t (address x + 24) = T dt
    small     : Small (load s (address x + 24))
    otherSmall : Small (load t (address x + 24))

with S,T the two streams at x. The left and right pre-call states have
the same prescribed link specification in the live set L. Each Done
preserves its own word at +48. Hence both link specifications survive,
and both flags are 131. For marks use installed twice and rewrite
Done.mark in the two individual smallSpec bounds. The half-zero
premise comes from the fixed-label map, independently of Done.
At a quarter, both low extracts equal the same nonce by Fin.ext at
the word width (equivalently BitVec.eq_of_toNat_eq). At a half
choose the prescribed child as witness to the old existential metadata.
The only use of L is membership of this child. Thus the metadata
transports by inclusion and either fresh completion can enlarge L.

[PhysicalMenuPayload2752](../../src/PhysicalMenuPayload2752.lean) gives fill, link monotonicity and projection to the earlier metadata conditions.

## Using a single grid marginal

For each context keep the whole sequence of requests. Use one label
box for all the steps of that context. The reader can change the tested
coordinate from step to step. Write g(c,x) for the destination
population index (including the pair) and assume for every rational
observable f on that index the source marginal identity

    ∑ ω a s f(ω,a,s) = ∑ c scale(c) ∑ x∈box(c) weight(c,x) f(g(c,x)).

This is an input about the population, independent of the choice of
tests. Include unused copies with no live requests and the zero charge
extension. If using a normalized probability space, multiply all scales
by the total grid cardinality. A destination determined using extra
choices can be handled by retaining their independent random seeds in
the context, provided they do not change the probe replay premises.

For each i and allowed x, if the actual live middle event holds,
the request is active and has M.Hit. The correspondence between val
and encode x gives a winning probe by Request.hit. For that step
a nonempty probe incurs one middle charge. Therefore M evaluated
at g is bounded by the sum of win indicators (union bound) and Z
at g dominates the sum of nonempty-probe indicators. These are
pointwise implications, with no rate in either premise.

Apply the marginal first to M. At fixed c replace the integrand by
the win sum using nonnegativity of weights. Commute the two finite
sums. Each inner sum over x is the filtered win mass. Request.stable
and partial_average bound it by the filtered test mass times ceiling.
Commute back, then apply the pointwise charge bound. Multiply by
the nonnegative scale, sum and apply the same marginal to Z in
reverse. This gives eM using a single transport identity rather than
two aggregate inequalities. It needs no selection made at a dummy
step and does not condition the exterior on the future history.

### Half pointers in the machine proof

[SignMenuMiss2752.halfCall, lines 620–625](https://github.com/bramcohen/shrincsplus-ring-golf/blob/0bc29f3e1/src/SignMenuMiss2752.lean#L620-L625)
proves x6 = x and x7 = y from the two zero-extended lanes at x31+48.
The preceding Points and Cell.load32 identify those lanes with the
saved quarter addresses. [MenuChain.spec, lines 63–65](https://github.com/bramcohen/shrincsplus-ring-golf/blob/0bc29f3e1/src/MenuChainSpec2752.lean#L63-L65)
loads the two triples at these addresses, and [load, lines 28–29](https://github.com/bramcohen/shrincsplus-ring-golf/blob/0bc29f3e1/src/MenuChainSpec2752.lean#L28-L29)
reads offsets 0, 8 and 16. The +24 capture is outside both loads.
The two register equations are local facts of the proof of halfCall.
An application needing them at the intermediate state must expose
that step, since the return statement itself only retains Points.

[ReaderMenuMarginal2752](../../src/ReaderMenuMarginal2752.lean) applies partial_eM and proves cover and charge for each step from one marginal, live events and active counts.

### Machines indexed by the hidden table

Take p(x) : PublicRun D S and read(x,s) : Request sz D on a public
state s including the release mask. Use (p(x).run x n) as the prefix.
The existing PublicRun.preserved keeps p fixed, which can lose the
dependence of prepared words on the menu. Require common initial states
and grants for adjacent tables at the same public state. Require equality
of next states at that state on the same visible array when the merged
mask omits j. At step n require that an active hidden j is absent in
the mask and that the request fields in Same agree at that *one* state.
For the successor, the hidden bit implies its previous bit was false
and the induction gives identical previous states. The grants agree,
the merged masks agree, and hence the visible arrays agree by splitting
the index at j. The local next law finishes the induction, and applying
the read law then supplies Request.stable. If the actual machine grants
only deep labels, use S to store its physical mask and augment it with
the symbolic closure mask for D, proving the local laws for that lift.

For the middle part of the next law use List.Forall₂ pairing the
candidate lists at a common ring. Require identical sources per pair,
equal words only for unskipped pairs, identical kinds and identical
values off j. In a paired head, skipped status agrees. When unskipped,
no variable j occurs since j is hidden. Mapping srcVal agrees entry by
entry, so Match agrees. Either both find? calls stop and emit identical
words, or they both pass to the induction hypothesis on the tails.
This argument places no restriction on words behind a skipped input.

[ReaderMenuPrefix2752](../../src/ReaderMenuPrefix2752.lean) derives Request.stable for table-indexed PublicRun from initial, grant, local next and read laws plus hidden-mask soundness.

[ReaderMenuScan2752](../../src/ReaderMenuScan2752.lean) proves the middle answer is unchanged when only hidden values and skipped words vary.
