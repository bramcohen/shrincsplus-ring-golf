# Serving every local first read from a released view

Unrefereed paper proof for the 2,752-byte reduction at
K = 5713. Lean references are at
`a5260b9df4abb06ec4d0acdbef39b85aed0f19d2`.
Use [Status](Uniform2754WorkerThreeStatus.md),
[Lookup](Uniform2754WorkerThreeLookup.md) and
[Replay law](Uniform2754WorkerThreeReplayLaw.md).

## 1. Statement

At every usable key of Status this note gives a service
and a price with the following properties.

* It serves all one-block local packets including quarter
  pairs and owner roots. At a first read off the examined
  list, in an active block, the **actual** answer comes
  from the word of the fair tape at that action. The service
  uses only released selected labels. This addresses the
  difficulty with a fixed ordinary fallback in
  [Lower descent §4.1.1](Uniform2754WorkerThreeLowerDescent.md#411-which-answer-the-panel-uses).
* Apart from an explicit quarter input event, on a clear
  source every such answer agrees with the full word on
  the destination table. A match to a protected target
  implies membership in the examined list. This includes
  matches to a **truncated** target at the owner root.
* The original reader price pays for the exceptional
  middle inputs, the two lifts of each truncated owner
  target on unexamined packets, the full label targets
  at quarter and middle calls on unexamined packets, and
  the terminal signal. They can all be excluded on the
  same clear source. The unit fee at a quarter call is
  still available towards its input event.

Use `3 ≤ Q ≤ 2^127+2` and `q = Q−2` throughout.
Keep the key, mask, starts, digest and fibre laws,
the player and its tape, and the coin type in Status.
For a sign use the actual processed opening of Lookup.
A payload rule must be specified on the released views
as in §2. We allow any such rule. The estimate does not
presume that this rule returns the physical signature.

The result is a direct paper comparison, using
[`Action.step`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverJoint.lean#L11-L26)
and [`Meter.posted_pay`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterPosted.lean#L81-L91).
It uses a different read rule from `portion`. It does
not extend the conclusion of `Services.reads` to
arbitrary fallbacks. The physical inputs left to prove
are listed in §8.

## 2. A serviced history

Fix k and take T uniform on S. Use B,x,N as in
[Replay law §5](Uniform2754WorkerThreeReplayLaw.md#5-all-places-on-the-same-table).
For this note call a place active if it has a true success
bit **and** is a packed place of Status §4.2. For all
other places reveal the block in B with its actual
conditional law. This specializes Replay law by taking
a smaller set of places to which its construction
(3)–(4) is applied. The block product proof in §5 there
is unchanged. In particular no failure bit is changed.
B thus contains those entire other blocks and the
remaining block, and the classes with representatives
and prepared words for the active places. Conditional
on B, the selected labels x have their product law.
In formulas with an owner index, write
w,a,u,t,E for the data of that place's representative.
A label with index j at p is `xₚ(j)`. For the conditional
mean at fixed B use its complete arrays of prepared
words. To implement the reader at fixed T use the second
description of Replay law §5, looking up only entries at
the actual labels.

### 2.1 Access at each step

Take the compiled tree P and decorated histories H₀ of
Lookup §2. The service follows P, **including** its verifier
continuation, for q steps with padding after a done. Its
history contains the actual requests and responses of
this service. On an issue it includes the result of the
processed opening lookup as well as the response option.

At every active place use the releases G of
[Opening grant §5](Uniform2754WorkerThreeOpeningGrant.md#5-release-on-the-two-owner-rows)
computed from the tickets in the decorated prefix, with
no release at unused places. Choose the widths for packed
places as in Lookup §7. Write rₚ for this Boolean set at p.
It is initially empty, monotone and
[`Forward`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverReady.lean#L12-L21).
A view at p contains xₚ just on rₚ, with an absent entry
elsewhere. The view and B suffice to determine the actual
word of an ordinary symbolic read and the actual word of
any marked symbolic read whose coordinate is released.
These are indexed by the **symbolic read**, independently
of whether one can yet compute its address.

At a sign on m look up y, use the extended prefix of
tickets with y, and make the new views available before
computing the payload. This is the grant of Lookup §7.
Use any fixed total payload rule with arguments

    k, B, H₀, m, y, all the new views.

Use the same rule for every continuation. It may omit
some or all places. The rule cannot look up other actual
labels, depend on T on N, inspect a start or a digest
option beyond the lookups, or use d. Here and below a
rule using B must depend on its prepared marked words
only through access at a received value of that
coordinate. This ensures its implementation at fixed T.
Outside the actual range of arguments take any fixed
total extensions with the same access restrictions.
Store the response option and the ticket y independently
of whether either is present.

A read uses the old views, with no change to any rₚ.
A cache hit uses the previous full answer and adds the
read event as in [`Service.next`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverService.lean#L23-L49).
On a first read of j use the following rules, with s the
length of the preceding history.

1. For a framed message query with `frame j = some l` use
   `i (l,h l)` for the fibre table i and option table h.
2. On the local set L of Status use §2.2.
3. On other queries take a fixed rule using k, B, the
   decorated history, j, the old views and optionally
   `d(s)`. In particular use the exterior when known.
   A query at a secret start address A is separate, as
   explained in §8.

The same restrictions on access to prepared words and
unobserved data apply to rule 3. Use a fixed dummy word
for the tape at lengths ≥ q in total definitions. The
service can make all of these choices from the given
arguments, without inspecting its own future.

### 2.2 Rule at a local packet

If the one-block cell is outside the active blocks,
return its word in B. Otherwise it belongs to a unique
active block Lₚ by Status §4.1. Search the symbolic list
I for that block, from Replay law §2. Use the following
procedure.

* For a quarter pair the genuine row-two endpoints at
  the site are fixed by the base. Compare the nonce as
  well as both operands. For a root, both ordered half
  endpoints in an offered pair are fixed. These addresses
  can all be tested.
* For an examined middle output o, the read is `w.read o`.
  Here [`middle`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverRecognize.lean#L33-L36)
  means a unary or half pair. Skip the read if
  [`firstMissing`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverMissing.lean#L24-L37)
  at the current rₚ is present. Otherwise evaluate its
  address using the view and compare the entire packet
  with the query.
* If an address matches and its word is available,
  return that prepared word. Availability means that
  it is ordinary or is marked at a released coordinate.
  In all other cases return `d(s)`.

This rule can be defined on every view, breaking ties in
list order. On the true view every address actually
compared is correct by Replay law §2.2 and
[`visible_key`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverRecognize.lean#L37-L58).
The missing test uses only the selected indices and
the release flags. Hence a match is unique by (1) of
Replay law. At a matched middle read its word is always
available. Indeed if it is marked, apply
[`clear_inputs`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverReady.lean#L44-L68)
to the chosen output, then `Forward`. An owner-root word
is ordinary. The only possible match with an unavailable
word is thus a selected quarter pair.

The comparison uses just the index and released entries
when the address depends on x. In particular it never
asks the question “is this packet in N?” of the full
hidden table. Conversely on N itself no comparison that
is made can succeed.

### 2.3 The destination

At each processed step the history length equals the
step index. The current request is determined by the
history and P. The cache and all release sets are known
before the current tape word. A single induction shows
that the state before step s uses only the fixed data,
the lookups, and tape words at indices less than s.
Here one can fix r,h,i before the induction. Neither
the serviced history nor that step's answer uses T on N.

Thus use [Replay law §6](Uniform2754WorkerThreeReplayLaw.md#6-a-fresh-public-word-at-a-previously-unexamined-packet)
for **all** first public reads on N. Write W for the
resulting table. For each fixed k,r,h,i it is uniform
on S. On every such first read §2.2 returned exactly
the word `W(j) = d(s)`, where the one-block query j
is identified with its cell. All symbolic first-read
words on the owner's list are unchanged at W. The same
holds for the whole inactive and remaining blocks.
Framed reads also have their required full answers
in the oracle reconstructed with `combined i h`.

There are two different uses of “first” here. The owner
list is deduplicated **inside that auxiliary search**.
A public read is first in the service history, including
the verifier. Signs do not put their internal hash calls
in that public cache. A first public read can perfectly
well be on the owner's list.

## 3. Paying for an unreleased middle operand

For a processed ask use its natural address n, and use
the sentinel `2^512` on all other steps. This is
[`request`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverService.lean#L31-L36).
Write γ for [`Probe.ceiling`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverProbe.lean#L13-L24),
and μ for [`Menu.m`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754Menu.lean#L92-L98). Thus

    γ = μ / (1 − 24μ),         0 ≤ μ ≤ γ.

At step s and active place p call the input test live if

    w.firstOperand E rₚ n = some (j,v)

for some j,v. Count a hit when also `v = xₚ(j)`.
These definitions can include repeats. Write λ for
the indicator of any such hit at any step or active
place. The tests are observers only. They are never
used to choose the next service response.

**Mean input estimate.** At fixed k,r,h,i,d,

    E_T λ ≤ E_T ∑ s<q, γ · 1[a live test at s].                    (1)

To prove this fix B and all selected vectors except xₚ.
The remaining random words in T on N can be integrated
out because no step reads them. Under this conditioning
xₚ has law `Probe.weight E` by Replay law (3). For every
step define an [`Action`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverAction.lean#L42-L48) by

    view y = (release flags at p before s, request at s)

computed with y in place of xₚ. This is a total function
on arbitrary label vectors. Use the fixed representative
and the entire prepared arrays from Replay law §4,
even for y outside the allowed box. On those vectors
take the same deterministic rule, using the tie convention
of §2.2 and defined defaults on malformed histories.

Suppose j is unreleased just before s and y′ differs from
y only at j. In the run at y this coordinate has been
unreleased throughout all earlier steps by monotonicity.
Induct from the empty history through s. On a read the
old views agree. On an earlier issue the ticket and new
release sets agree from the common history, and the new
view still omits j since it is absent before s. All
other labels and all prepared arrays are common. Hence
the responses and history agree, giving exactly the
same view of the action. This proves `Action.respects`
including at a sign that would grant j **at** s.

Using [`dummy`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverPosted.lean#L16-L18) in this nonempty owner
layout, [`Action.hit_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverAction.lean#L57-L70)
gives the hit above, with no hit for an empty test.
Apply [`Action.step`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverJoint.lean#L11-L26)
using the size bound 24 of Replay law §3.3. It bounds
the conditional mean of the hit at p,s by γ times
the conditional probability of a live test there.
Integrate out the conditioning. Sum over p and s,
using the union bound on hits.

There is at most one live place at s. Indeed the
same n is used at every place, and
[`positioned`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterPositionOwner.lean#L32-L42)
gives `locus n = widen p` for each live place.
Injectivity on places proves the claim and (1).
By [the parser and classifier](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverParse.lean#L28-L67),
a live test requires an actual packet representation
of a unary or half pair. A parse with no witness gives
the default quarter, which has no test. Quarter and
owner packets themselves also have none.

**Pointwise consequence.** At a first public request
of an examined middle packet for which a required
operand is unreleased, the corresponding output o
satisfies [`Action.Clash`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverAction.lean#L80-L92),
using the representative at xₚ. Thus `clash_hit`
forces λ = 1. When λ = 0, the actual examined packet
is compared in §2.2, and the whole response agrees
with W. This includes a half pair with just one
selected component. The component may be required
even when the pair output itself is ordinary.

## 4. Output tests and the owner root

### 4.1 Choosing one prediction per query

Use two types of protected requests, at active places only.

* **Ring.** Take any address with
  [`addresses`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverTarget.lean#L64-L79)
  for an output o. Its target is the saved label at
  `pin o` of the actual menu on T. This includes the
  nonce, the half pair and all unary degrees, including
  half degree zero. Use this label as the prediction.
* **Owner.** Take any address representable by
  [`packet`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportWire.lean#L31-L39)
  for an owner read at this position and an owner in
  the layout. Choose the offer of the selected pair of
  halves of that owner, from
  [`Accepted.chosen`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSite.lean#L20-L31).
  This is among the offers in §2 of Replay law. Its
  address uses both ordered half zeros. Use as target the
  truncated label M of its word. Of the two labels with
  truncation M, predict the one with bit 120 zero.
  Write `other M` for the one with bit 120 set.

More generally one can choose one truncated target per
owner as a function of k, the fixed representative,
x and its evaluated prepared words. The prediction is
internal to the reward.

At all other queries predict none. This is a function
of the query at fixed k,T, independent of the lookups,
fibres and tape. Indeed the packet decoder has a
[unique form](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverParse.lean#L16-L40).
It distinguishes owner from ring and gives the position
and owner for an owner packet. In the ring case
[`same_place`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverTarget.lean#L66-L72)
and [`pin_unique`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverTarget.lean#L30-L43)
give the same pinned output for every witness. All these
addresses are one-block and the position identifies p.
In the ring case one can use precisely the argument of
[Lower descent §3.2](Uniform2754WorkerThreeLowerDescent.md#32-a-first-time-consequence-of-the-global-mark),
including for a quarter pair. By Replay law §3.4 the
prediction uses only the representative data, the
prepared answers at the examined reads and x. All these data are the same at W.

Thus this predictor, with `x = zeroLabel` on the empty
coordinate type, gives a
[`Meter.Gauge`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterBase.lean#L15-L24).
Its off condition follows since every prediction has
a packet representation, the negation of
[`Outside`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLiveTimed.lean#L75-L80).
Representability is imposed only for a prediction.
The service in §2.2 answers all of L.

### 4.2 Two events

At any first ask at step s let a mark mean that the
prediction equals `some (label (d s))`. At all other
steps there is no mark. This is the
[reader mark](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterBase.lean#L45-L52)
by [`Run.askAt`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServicePeek.lean#L32-L36).
Write η for the indicator of at least one mark.

Let Dₛ be the event of a first protected owner request
at s on N. Write θ for the indicator that at some such
step the label of d(s) is `other M`. At fixed k,T,r,h,i
we have

    E_d θ ≤ E_d ∑ s<q, γ · 1[Dₛ].                                 (2)

Indeed Dₛ, the request and its target are fixed by the
strict tape prefix by §2.3. On Dₛ the chance that the
current independent word has the other label is at most
μ by [`targetRate`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceMark.lean#L55-L65).
Use μ ≤ γ, then sum over steps. This argument uses the
whole prefix distribution. It does not condition on the
absence of other marks.

The live input test in (1) and Dₛ are disjoint, and
either one implies that the reader unit fee is γ at s.
The input test uses a unary or half form. Dₛ has an
owner form. Both have a packet witness. There is only
one request at s across all places. In particular (2) requires no second fee
on top of the one paid by the reader.

### 4.3 The output implication

If η = θ = 0 then **every** first protected read on N
misses its target. For a ring call its answer in W is
d(s) by §2.3, so a match would give a mark. At a root,
equality of the truncated labels means equality of the
full label with one of exactly the two lifts. In the
first case there would be a mark and in the second
θ would be one.

On an examined ring packet identified by its full
address, the reply in W has the saved label of that
examined output. This follows from Replay law §§2.2,3.4.
If it matches the target, [`pin_alias`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverTarget.lean#L44-L62)
for the actual menu forces the output to be the pinned
one. Hence the address, including **all** the operands
and the nonce when applicable, is the corresponding
selected packet. No uniqueness among arbitrary replies
was used.

For owner roots a match implies the packet is among
the examined offers. To identify a particular selected
packet also require uniqueness of the examined offer
with this truncated output, or just equality of its
packet for every matching offer. For the physical
descent this is the condition in
[Lower descent §2](Uniform2754WorkerThreeLowerDescent.md#2-down-the-selected-owner-tree),
with the examined sets and the target identified there.

## 5. The quarter input event

At step s take the closure Cₛ at p of the genuine processed
tickets from §2.1 just before the read, as in
[Opening grant §3](Uniform2754WorkerThreeOpeningGrant.md#3-a-finite-closure-at-a-single-place).
Write Aₛ for the following event.

* There is a first public request of the selected quarter
  pair at an active place, with the selected nonce and
  both genuine base operands.
* At least one of the two child zeros at row two is
  absent from Cₛ.

This test is on equality of entire packets. One sufficient
larger test chooses the first absent child at the site
in left-to-right order, and checks whether the query gives
its true value. This latter test need not check either
the nonce or the other child. We have **not** proved a
conditional uniform bound for that value at fixed k.
In particular the base is fixed in the exterior.

Suppose no Aₛ occurs. At a first read of the selected
quarter pair, the two child zeros are then in Cₛ.
The join rule in that closure contains the selected
quarter label at degree 7. Hence rₚ contains its
coordinate, and §2.2 uses the correct word. The join
is an authorization and does not require that a nonce
has already been sent. A first read of an examined
nonselected nonce with genuine operands always has an
ordinary word. This case does not require the two
children in Cₛ. If the task is to descend from the
selected output it cannot be this case, by §4.3.

Thus λ = 0 and absence of Aₛ for all s imply full
agreement with W on every first local read. Repeated
reads agree by the cache. Moreover under η = θ = 0
the quarter case descends to the selected packet **and**
both row-two children in Cₛ. One may therefore use
[Lower descent §§3–4](Uniform2754WorkerThreeLowerDescent.md#3-what-the-local-service-already-gives)
with these statements in place of its service
hypotheses. Specifically, middle calls descend to the
pinned output by §4.3. Their required selected operands
are released by §3 and the input tests of
[Lower descent §3.3](Uniform2754WorkerThreeLowerDescent.md#33-recovering-a-middle-call-and-its-available-inputs).
Quarter calls descend as above, which suffices without
excluding the larger missing-child test for nonselected
nonces. The hypotheses there on identifying the
actual menu with the physical reference remain in force.

## 6. The actual reader price

At each step let uₛ be zero if the address is
[`Outside`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLiveTimed.lean#L75-L80)
and γ otherwise. A done, sign or padded step has zero
fee by the sentinel bound. There can be a fee at a
cached request. Let Z be the terminal digest core
annotating this serviced history as in Lookup §4.2,
and let ν be the indicator of

    η = 1   or   signal G Z,

where G here is the game at k. Define

    V = (∑ s<q, uₛ) + ν,      Pₖ = E_{T,r,i,h,d} V.                 (3)

Here the sum includes the fees only, and the premium
ν is added once. This expectation is for usable k.

**Reader estimate.** Pₖ is at most every required
`mainCost` or `rareCost` of
[`Comparison`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPAveraged.lean#L65-L86),
with the same input uₖ and coin law as Status §6.3 and
with n identically zero. Use the following driver.

At fixed k,T,i and d take the internal signature size,
tree J P, encoding and erasure in
[Lookup §3](Uniform2754WorkerThreeLookup.md#3-recording-a-lookup-without-adding-an-action).
Use an empty coordinate domain for the internal
[`Channel`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverTrace.lean#L20-L36).
Its grant is constantly false. In its fields reconstruct
the decorated history H₀ by unpacking and obtain the
current views from H₀ and T as in §2.1. T fixes all
the classes and the labels at the active places.
Use these fields.

1. For a payload m,y apply §2.1 to the new views,
   returning the internal encoding of y and the option.
2. For a framed read l with option z use `i (l,z)`.
   Use zero off frame in this field.
3. For other reads use the rules of §2 on the old
   views with the tape word indexed by the history
   length.

Take the player of the projection of J P with this
channel, starting at empty history. It is defined
before r,h and independently of the lifetime or
price row. Fill in the driver off the coin support
with a fixed done player. At a fixed supported T,d
the dependence on i is
[`Public`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterPublic.lean#L30-L40),
since only field 2 uses i, and only at the indicated
index. Extend the construction on all i at such T,d
when asserting `Public`.

Here are the checks for applying the same reader
estimate as in Lookup.

* `Safe` uses the original capped player and the same
  tree transformation. For
  [`Timed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLiveTimed.lean#L40-L47)
  take any internal history at length s less than q.
  Its unpacking and both sets of views as functions of
  their arguments are independent of d. Only field 3
  can consult d, and only at s. This also applies to a
  decoded history which could never be generated.
* The erasure induction of Lookup §4.1 compares this
  channel to §2. Cached replies agree by erasure.
  On a fresh ask, the frame test is the same, and
  the two view rules see precisely the same earlier
  tickets. On a sign the ticket argument supplies y.
  The same grant is used before computing the option
  and the encoding decodes to both of them. Thus the
  continuation and next history are exactly the ones
  there. There is one step, even on an absent option.
  No `portion` or `suppliedService` equality is needed.
* Lookup §4.2 identifies the core at all permitted
  lifetimes with Z. Its annotation proof uses the
  projected channel, the opening supplied by the
  invariant at each sign and the original frame test.
  It is unchanged by the new other field. In particular
  `signal` is computed on exactly this serviced prefix.
* The terminal replay of Lookup §5 now recovers these
  same observations. With the gauge in §4.1 the
  [reward](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterPosted.lean#L41-L47)
  sees exactly each uₛ and the mark of §4.2. Thus its
  readout is the nonnegative cast of V, by equality
  of request, cache and signal. The predictor uses
  all of T if needed, but is used **only for the
  reward**, never by a continuation of the tree.

Apply `Meter.posted_pay` at fixed T,i with the option
law of Status §5 and `G.oth = pure false`. The result
bounds the mean over r,h,d of V by the mean over d
of the quote, for every permitted lifetime and row.
All terms cast back as in Lookup §5. Average over
T,i at k. Taking the extra term `1−tries^0 = 0`
in the rare case proves the reader estimate with
the advertised single driver.

## 7. Clear wins and the remaining unit fees

Write Mₛ for a live input test at s from §3, and keep Dₛ
from §4.2. Define

    J = λ + θ + ν,                    clear ↔ J = 0,
    O = J − 1[J ≥ 1],
    C = O + ∑ s<q, (uₛ − γ · 1[Mₛ] − γ · 1[Dₛ]).

Each bracket in the sum is nonnegative by §4.2.
In particular **every quarter-pair packet** in the
sense of `packet` earns γ in this sum, even a first
request at which Aₛ occurs. The estimate does not
assign a fee to a malformed request outside the packet
set. Also O is nonnegative.

Use F(W) for the original kept win indicator of Status
including `All` and set

    Rₖ = E[1[clear] · F(W)],                 Cₖ = E C,

on the same joint draw as (3). The following inequality
is in the rationals, before any positive-part operation.
Write aₖ for the probability in Status (5).

    aₖ + Cₖ ≤ Pₖ + Rₖ.                                            (4)

Indeed `F(W) ≤ J − O + 1[clear] F(W)` pointwise.
On taking means the left side of this last inequality
is aₖ by Replay law (6) and Status (10). Apply (1)
to λ and (2) to θ, in each case summing over the other
draws. These are inequalities on the full product,
**before** restriction to clear histories. There is
no need for the tests to be independent. Adding Cₖ
to both sides now gives (4).

Using the estimate of §6 this supplies `Comparison`
for the original amount, with gap `[Rₖ−Cₖ]₊` at usable
keys and zero elsewhere. Here [z]₊ is the nonnegative
cast used in Status. A simpler gap is `[Rₖ]₊`.

### 7.1 Using a mean saving across keys

There is a useful stronger way to finish the paper
argument if an input price is proved only after averaging
over exteriors. Use **Pₖ** as payment on usable keys.
On unusable keys put `Pₖ = aₖ` and `Cₖ = Rₖ = 0`.
One sufficient loss premise is

    E_keys Rₖ ≤ E_keys Cₖ + q · Final2754.perAction.                (5)

Indeed averaging (4), now also true with equality at
unusable keys, gives

    E_keys aₖ ≤ E_keys Pₖ + q · Final2754.perAction.

These means are finite. Equivalently one can work in
the reals with the finite-valued functions in the key
law. After casting, [Issue log (3)](Uniform2754WorkerThreeIssueLog.md#2-passing-2-to-the-p-comparison)
using the mean identity of Status gives Issue log (4)
directly with `pay k = [Pₖ]₊`. This step keeps the
all-message deletion outside the bias factor as there.

For the schedule fields of that note take a new
`Comparison` with amount `[Pₖ]₊` and gap zero. On
usable keys §6 supplies its two inequalities. On
unusable keys the indicator mean is at most one.
In [`witnessPinnedUA_of_comparison`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPWitnessUA.lean#L108-L127)
use this comparison, n zero, and actual argument
`[β]₊ · E_keys [Pₖ]₊`, with β the bias factor. The
top input follows from nonnegativity and the auxiliary
loss input is trivial by nonnegativity of
[`perAction`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754FinalOuter.lean#L14-L18).
The resulting payment after truncated subtraction is
exactly `[Pₖ]₊`. Keep the four price fields and the law
as in Issue log §2, replacing the bridge by the inequality
just proved for the real experiment. Thus (5) suffices
with the same other hypotheses of that note. This
method uses **no** positive part of `Rₖ−Cₖ` inside the
mean. A favorable balance on one key can pay a debt on
another.

For example, to use the unused quarter fees in (5), it
suffices to bound the aggregate mass of the quarter
exceptions needed on clear kept wins by γ times the
aggregate mean number of the corresponding quarter
requests on **all** usable histories. Here requests
counted towards that payment must be packet requests
of the very service in §2. The exceptional histories
are a subset used on the left. One cannot replace that
mean by q on each place or spend the same fees again.

## 8. Transfer on a common prefix

Suppose a proposed first exception and its paying
opportunity can both be defined on the physical
experiment. The following criterion permits the use
of (5) even with an adaptive stopping rule.

On usable keys let D be the destination data
`(e,b,W,r,Y)`, with `Y = combined i h`. For each
index s let Lₛ(D) indicate a physical quarter request
of packet form, subject to **any** prefix restriction
for which the following implication has been proved.

    Lₛ(D) = 1  ⇒  the service has this same request at s.           (6)

It suffices that on the designated physical histories
all earlier replies and stops agree and this step is
within the common horizon. One may require prefix
agreement only up to the request, allowing the response
itself to fail. As each counted request has the unused
unit fee, pointwise

    γ ∑ s<q, Lₛ(D) ≤ C.

For any destination events Bₛ(D) which together cover
the needed quarter exceptions on clear kept wins,
it now suffices for this part of (5) to show

    E_inst [1[usable] ∑ s<q, 1[Bₛ(D)]]
      ≤ γ E_inst [1[usable] ∑ s<q, Lₛ(D)].                          (7)

This uses Replay law (6) and
[Status (15)](Uniform2754WorkerThreeStatus.md#71-moving-a-test-back-to-the-installed-law)
on **both** sides, with the success bits evaluated on
the actual installed table. An option lookup in these
events must be recoverable from Y on support as there.
The payment includes only the named subset of unused
fees. Additional events may use disjoint fees, O, or
the rate in (5).

For (6) the physical path must itself imply the prefix
agreement on all the draws counted on the right, or
the corresponding expectation inequality must be proved
another way. Merely knowing agreement on clear wins
would leave a gap if the right side is averaged on
all physical paths. Similarly (7) is a sufficient
comparison of means. No independence of a row-two
endpoint conditional on a successful search follows
from the tape argument.

### 8.1 Remaining inputs

The local packet comparison in this note uses the
exact auxiliary menus at W. To use it for the actual
2,752-byte security implication one must still do
the following.

* Match the successful physical owner reference,
  including its choices, offered packets, base,
  selected outputs and repeated visits, to these
  menus, or price the exceptions. The status bits
  are tests of the mathematical search.
* Supply the actual issue payloads, including absent
  options when needed, and show agreement up to the
  counted verifier. The route and the views are
  available at the right time by §2.1. In particular
  the quarter nonce **index** and the half zeros can
  be taken from the representative by Replay law §3.4.
* Handle any remaining queries outside L and the
  framed set. In particular a public request for a
  secret seed address in A needs its own argument.
  Retaining the high 164 bits as in Status leaves
  the low 92 bits unavailable to the service.
* Prove the upper descent, the remaining lower tests
  including the quarter input payment, compatibility,
  and their aggregate inequality (5). The failure
  law, honest inputs and the price schedules remain
  separate hypotheses as in Status and Issue log.

Thus the unexamined quarter output and the unexamined
owner output need no additional rate at a protected
place. The conclusion depends on the new read rule,
which puts a fresh public word at a previously
unexamined packet. It does not follow by applying
an output test to the old fixed fallback.
