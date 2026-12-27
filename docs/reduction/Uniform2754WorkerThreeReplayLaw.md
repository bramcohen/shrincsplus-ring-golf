# Full replies conditional on an owner history

Paper proof for the 2,752-byte reduction at K = 5713. Lean
references are to `a5260b9df4abb06ec4d0acdbef39b85aed0f19d2`.
Use [Status](Uniform2754WorkerThreeStatus.md) for all the
draws up to the menu and [Lookup](Uniform2754WorkerThreeLookup.md)
for the reader.

## 1. Statement

At a fixed key k of Status let T be uniform on its nonempty
class S. An active place p is one with success bit true.
Use the same width, search key, policy and fuel as for that bit.
Write `q = Q−2`, as in Status.
In the auxiliary owner experiment take both additional
lists `again` and `fs` empty. This imposes **no** restriction
on repeated or failed calls in the actual machines.
Accounting for their effect on a machine response is a
separate obligation.

We give an exact way of drawing T. It also specifies which
data can be used to serve a public request before revealing
a particular selected label.

* At every inactive place use the entire block conditioned
  on failure. Draw the remaining block outside all places
  without restriction.
* At every active place draw the class of its completed
  history with the original relative weights. Use one
  fixed representative per class. This fixes a list of
  first reads described in terms of **indices**. The
  packet of such a read can still vary.
* At that place draw the selected labels x independently
  with the excluded values removed. Draw one full answer
  per first read, independently given x, according to
  the precise fibres in §4. In particular an owner-root
  answer is drawn given only its truncated label. For a
  chosen output, prepare a full answer for **each** possible
  label independently of x and take the entry indexed by
  the actual label.
* All cells of the active block outside the resulting
  list of packets are still independent uniform words.

The draws at different places are independent at k.
Thus in a mean over T one can hold fixed the class,
its representative and the prepared words while varying
x with exactly the weights used in `Action.step`. This
includes the selected quarter nonce label even though a
quarter pair is not a middle call.

There is also a version with a service and a fair tape of
q words. At a first public request of any still free cell
give that cell the tape word of the current action. The
completed table W is again uniform on S under the hypotheses
in §6. The service need not decide whether a cell is free.
It can use a rule defined only from the labels already
released to it. One must still prove agreement of such a
rule with W where required.

We need no change of the key k, the success test, the
failure sets, the coin type in Status or the lifetime
range. No deletions of physical runs are made in this note.

## 2. First reads in one successful history

Fix e and p. We use [Status §4.1](Uniform2754WorkerThreeStatus.md#41-independent-blocks-at-fixed-exterior).
Write A for `surroundings Rₑ` and Lₚ for the block at
`widen p`. The result below concerns a success at p
before conditioning on other places.

Take T₀ in A with output out and proof of
[`Success`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLaw.lean#L31-L41). Let w be
[`physicalLayout`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLaw.lean#L12-L26),
a the vector of `menusAt`, u the `studyAt` for the two
empty lists, and t the prefix `w.build a u`.
See [the menu definitions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLaw.lean#L43-L49) and
[the prefix fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteWire.lean#L148-L166).
Set

    E = t.excluded,       X = box E,       x₀ = original t.
    D = Owner m × Coord,                   x ∈ X ⊆ (D → Label).

Thus x₀ lies in X by [`admitted`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportOwner.lean#L11-L19).
There are 32 quarter and 14 half coordinates per owner,
by [`Coord` and `marks`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSite.lean#L48-L58).
The half degrees are 1 to 7, whereas quarter degree 0 is
also included. In particular half degree 0 has **no**
coordinate in D.

Write `cₓ(r) = t.cell x r` for the one-block address of a
read r. The physical words are 256 bits even when the
machine only needs a reduction. We will use the following
list of symbolic reads, meaning reads whose indices have
been specified before evaluating the operands.

    I = w.logAt a u u.fixed.

By [`logAt`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportVariants.lean#L36-L38) this is the second
component of `t.trace x₀`, since replacing `u.fixed` with
itself leaves u unchanged. By
[`Prefix.identical`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportPrefix.lean#L65-L88)
it is also the second component at **every** x in X.

### 2.1 Exactly what the list contains

The input list to playback is the
[chronology](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportHistory.lean#L16-L40)
of out. Its permutation into the concatenated owner
batches uses both empty lists and the equality of each
projected queue with the final queue there. By
[`summary_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteBaseHistory.lean#L14-L25),
[`filled`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteBaseSetup.lean#L11-L25) and
[playback](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteTrace.lean#L147-L175)
the requests are exactly the input list, with repetitions,
and the base is constant in x. Each request is among the
following, by [`expand` and `batch`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteTrace.lean#L29-L79).

1. `w.read o` for an [examined output](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteWire.lean#L231-L241)
   o. An extension contributes the nonce call and the
   seven quarter steps. A consumption contributes the
   half pair and the seven half steps.
2. An owner-root call on an offered pair of half indices
   of this owner, both among the examined half indices by
   [`half_mem`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSite.lean#L36-L41).

For the second assertion use the offers field of the
valid queue history as in the
[offer case](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportTapeSlots.lean#L68-L76).
There are no calls from an added stopped visit. This
restriction makes it possible to list all the operand
sources just from the successful batches.

[Playback with the cache](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportMemo.lean#L25-L34) starts with
an empty log. On a hit of its
address cache it leaves the log alone. On a miss it
appends the request. Inductively I consists of the
first occurrence at each distinct packet, in that order.
In particular for each x,

    r ↦ cₓ(r) is injective on entries of I.                                 (1)

This also follows from [`once`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportReads.lean#L67-L74).
For example, even if two offers give the same physical
owner-root packet, only one of them uses a draw in I.
Every requested packet is represented, also by
[`logs_key`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteFallback.lean#L101-L117).

Every examined o itself occurs as `w.read o` in I.
Indeed [`covers_batch`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteTrace.lean#L44-L58)
gives the request, and
[`isolated`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteRead.lean#L109-L121)
at `t.clean x₀` identifies any earlier request with that
packet as the same symbolic read. Equivalently this is
[`read_log`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteLaw.lean#L23-L36).
In particular all `w.addr a j`, j in D, are in I by
`chosen_examined`, and they are distinct by
[`inj`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteWire.lean#L102-L116).

Finally, every cell in (1) lies in Lₚ. All positions of
this layout are `widen p`, and
[`packet`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportWire.lean#L24-L39)
gives a ring or owner-root packet with that position.
Use [`positionOf` and `unique`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceAddress.lean#L33-L43).
This holds for all allowed x, including changes to the
packet caused by changing a selected operand.

### 2.2 Which inputs and outputs depend on x

Describe an examined quarter index as selected if it is
the corresponding component of the chosen pair of halves.
Describe an examined half index as selected if it is the
corresponding half of that pair. For each operand below use
x at its coordinate if the index is selected and the degree
has a coordinate. Otherwise use the value in a. In the
last row both operands have degree zero in a half, so
always use a.

| Read | Inputs determining its packet, besides its header | Dependence of its returned label on x |
|---|---|---|
| Quarter pair at nonce i | Fixed base pair and i | Quarter degree 7 at i |
| Quarter unary at degree d | Quarter degree d+1 at i | Quarter degree d at i |
| Half pair at half index h | Quarter zeros at the two components of h | Half degree 7 at h |
| Half unary at degree d | Half degree d+1 at h | Half degree d at h |
| Owner offer | Ordered half zeros of the offered pair | Only the truncated result is prescribed, independent of x |

The last column in the first four rows uses the same
coordinate rule as the inputs. In particular at the
selected half, degree 0 is fixed even though its degree 1
input can vary.

For the inputs, the quarter pair uses `u.base x`, constant
in x. For unary and half pairs use
[`q_input`, `h_input` and `c_input`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteRead.lean#L29-L50)
followed by [`quarter_val` and `half_val`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSite.lean#L75-L92).
Both component indices in the pair case occur in the
corresponding examined sets by `quarter_mem`. The
[`root_input` identity](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteWire.lean#L262-L268)
settles the last row.

For the outputs, by [`chosen`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteWire.lean#L102-L110)
and injectivity of `w.read`, the entries with a coordinate
in this rule are precisely `r = w.addr a j`, using j as
that coordinate. These are called marked reads below.
The others are ordinary reads. At x₀ the labels for
examined outputs are [`saved`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteAnswers.lean#L37-L47)
by [`saved_answer`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteAnswers.lean#L78-L105).
Indeed `FromTable` holds by the definitions of the
actual menus, as in [the proof of `mixed_fixed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceFixed.lean#L30-L56).
On the recorded setup, `u.fixed r` is that actual label by
[`recorded`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteAnswers.lean#L108-L116)
and §2.1. The equality required of an ordinary answer
is specified in §3. It keeps this label in full except
on owner offers.

## 3. The partition and the selected labels

Let H be `historyEvent` of this run intersected with A
and H(x) be `historyPart` there at x, also intersected
with A. View these first as sets of whole tables, keeping
T₀ as representative.

### 3.1 The exact constraints on a part

For U in A and x in X the following is an equivalence.

    U ∈ H(x)   iff   for every r in I,
                     U(cₓ(r)) lies in Bᵣ(x),                       (2)

where the sets on the right consist of full words and
are defined as follows.

| Symbolic read r | Constraint defining Bᵣ(x) on the answer z |
|---|---|
| Marked by j | `label z = x j` |
| Ordinary, other than owner offer | `label z = u.fixed r` |
| Owner offer | `truncate (label z) = truncate (u.fixed r)` |

Indeed [`historyPart` and `historyEvent`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteBaseHistory.lean#L36-L42)
use [`part` and `event`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportConditional.lean#L11-L15).
The two conditions in
[`observes`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportObserved.lean#L12-L19)
are the equations at every marked read, and equality of
the visible reductions at every entry of
[`domain`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportRootBits.lean#L10-L14).
The former range over exactly the marked elements of I
by §2.1. The latter range over the ordinary elements by
[`ordinary_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteWire.lean#L178-L182).
For these, `hidden` is false, and
[`output`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportPay.lean#L11-L24)
keeps the first 120 low bits and the residue on owner
offers and the full label elsewhere. No other constraints
occur. This proves both directions of (2).

It follows that H(x) is a cylinder on Lₚ, that is,
changing arbitrary other local blocks preserves membership.
In the same sense H is a cylinder since it is the union
of H(x) over X. These facts concern the fixed
representative. They require no claim that every field of
the setup is independent of the other blocks.

### 3.2 Which classes to draw

The union just described is disjoint by
[`part_disjoint`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportWeightedClass.lean#L40-L54)
with constant base. The representative itself belongs
to H(x₀), by [`observed_start`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteLaw.lean#L13-L22)
or directly by (2).

All U in H(x) have the same successful out, by the
[physical `law`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLaw.lean#L62-L78).
For any two representatives in A, the base and control
agree by [`base_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L102-L108)
and `known_evidence`. Their success proofs supply the
required completions via `Success.run`. Thus if their
classes meet, [`event_identical`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportPartition.lean#L42-L60)
identifies the outputs, classes, every part and the
exclusions. Intersect with A on both sides. Hence the
distinct classes H partition the tables in A which
succeed at p.

Projecting to Lₚ gives a partition of the successful
block values. Indeed each class is a cylinder, and
success is local by Status §4.1. Each projected value has
the same number of extensions to A. Consequently under
the uniform law on a successful block the class is drawn
proportionally to its size, and given the class the block
is uniform in it. All these assertions continue to hold
if any other blocks have been fixed to values compatible
with S.

Choose once and for all one representative T₀ in A per
such class. The choice need not be random or in S.
In particular its selected labels x₀ are constants
given the class. They are **not** to be substituted for
the actual selected labels.

### 3.3 Conditional probabilities

By [`law`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLaw.lean#L62-L78) again, for x in X,

    #H(x) / #H = ∏ j∈D, (mass(x j) / norm(E j))
               = Probe.weight E x.                               (3)

Here the product takes the whole quotient at each j.
The surroundings of T₀ are A, and the same formula
holds for projected sizes by §3.2.
Each factor is a probability on the corresponding
[allowed set](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportJoint.lean#L8-L10).
Indeed each exclusion set has size at most 24 by
[`card`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSite.lean#L54-L58), so
[`sum_atom`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverProbe.lean#L13-L37) applies.
The parts therefore draw the coordinates independently.

One can also check (3) directly from (1) and (2). In an
unrestricted block the probability of H(x) is

    (∏ j∈D, mass(x j)) × (∏ ordinary r∈I, (#Bᵣ / 2^256)).

All factors in the second product are independent of x.
The positions used by the first product may move with x,
but there is no overlap for that x. Every fibre in the
first product is nonempty by [`positive`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportOwner.lean#L18-L22).
The ordinary fibres have witnesses at T₀. Normalize over
the disjoint union and use
[`mass` and `norm`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754Menu.lean#L129-L151).
In particular it would be incorrect to replace the first
product by uniform sampling of the allowed labels.

### 3.4 What the actual menu recovers

For every U in H(x), including after an arbitrary completion
on the other cells of Lₚ, we have the following.

1. The output is out, and the execution has the same
   evidence and transcript.
2. The low queues, selected indices, losses and the
   examined half zeros match the representative.
3. Its vector of selected labels is x and its exclusions
   are E. Every examined packet and every offered
   owner-root packet is given by the operand rules of §2.2
   evaluated at x.

For 1 use `law` and `known_evidence`. For 2 and the
selected labels use
[`replay_data`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverReplay.lean#L42-L71)
at the fixed representative, with exactly the membership
in H(x). Its [`MatchSlots`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportTapeSlots.lean#L9-L16)
gives 2 including degree zero, even on the selected half.
The exclusions follow from
[`fixed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSite.lean#L144-L159).
For the packets use
[`slot_batch`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportTapeSlots.lean#L49-L76)
at x with those same slots and equal bases. The offered
indices refer to the same batches by 1. This also follows
term by term from §2.2 since each unselected value used
there is one of the recorded losses at its index or a
half zero. When an operand is selected its value is
instead the appropriate entry of x.

These are assertions about the auxiliary search. No
identification of out with the outcome of an actual
machine call has been assumed or proved here.

## 4. Drawing the full words

At a fixed active class prepare the following mutually
independent words, also independent of x.

* For each ordinary r in I use a word Zᵣ uniform in Bᵣ.
* For every j in D and every label v use a word Zⱼ(v)
  uniform in `fiber v`, including for v in E j.

Use separate indices for the two families. These finite
uniform draws exist by §3.3. On the marked read of j set
`Zᵣ(x) = Zⱼ(x j)`. On an ordinary read set `Zᵣ(x) = Zᵣ`.
Thus all prepared words can be fixed in a proof averaging
over x. The rule choosing the prepared word on a marked
read still depends on x j. The service must not consult
that entry before receiving the coordinate.

For the owner cases the ordinary draw above is a uniform
word in a truncated fibre. By
[the bit layout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754Menu.lean#L100-L118)
and [`truncate_label`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportPay.lean#L11-L18),
the prescribed low part has 120 bits and the third
limb has a prescribed residue modulo 131. Bit 120
of the word, numbered from zero, is still an independent
fair bit. The other unused bits and the quotient of
the third limb must also have their conditional law.
Using the entire word from T₀ would fix all of these
choices without justification.

Write Pₚ(x) for the packet set `{cₓ(r) | r in I}`.
At fixed x set

    T(cₓ(r)) = Zᵣ(x)              for r in I,
    T(c)     = fresh uniform word for c in Lₚ ∖ Pₚ(x).              (4)

The second line is independent over the indicated cells
and of all prepared words. This gives a uniform block
in the projected H(x). Indeed (2) is a product of the
listed word restrictions with no other test. By (1),
values satisfying each restriction and a completion of
the complement assemble bijectively to admissible blocks.
The choices used in the first line are independent
conditional on x, one per distinct cell.

In particular, at fixed class and x, the whole table in
the block can be generated without using the representative
on **any** unconstrained cell. This includes arbitrary
owner-root operands and arbitrary quarter-pair packets
not in Pₚ(x). An unexamined index is not by itself a
certificate that its packet is free. The test is absence
of the **whole packet** from Pₚ(x).

## 5. All places on the same table

At fixed k draw independently the blocks outside the
active places by §1. At each active p draw the class by
§3.2 and use (3) and (4). This gives T uniform on S by
the product description in Status §4.1. In particular
there is no hidden condition on cells assigned to place
zero by a default owner function.

Write B for the following data at all places together.

* All the blocks outside the active places.
* The classes and their fixed representatives.
* The prepared words of §4, including every unused entry
  of the functions Zⱼ.

Let x now denote the vector of all active xₚ. Given B,
these xₚ are independent with the respective laws (3).
At fixed B,x put

    P = ⋃ active p, Pₚ(xₚ),
    N = (⋃ active p, Lₚ) ∖ P.

Then T outside N is determined by B,x and the exterior.
On N, T has independent uniform entries. All sets here
are finite. In a key with no active places the products
are empty and N is empty.

There are two equivalent uses of this construction.

1. One can draw B, x and the remaining uniform entries
   to generate T. This is convenient in a proof of
   a conditional mean.
2. One can start with T itself. Identify each active class
   by the block, choose its fixed representative, recover
   x by §3.4 and read the actual words from the list of
   packets in §2. For ordinary reads this uses `T(cₓ(r))`,
   even if the address itself has an unreleased operand. Use a word Zⱼ(x j) only when x j has
   been given. If the run never uses Zⱼ(v) for v other
   than x j, it gives exactly the same run in the two
   descriptions. All the unused entries can be integrated
   out. This is convenient for **one** reader with the
   original coin law.

In use 2, the rule for an off-path history can for example
return zero on a lookup of a different label. To justify
the equivalence one needs equality along every execution
being averaged. In use 1, total functions of all arguments
can be defined with the entire prepared array. The
off-path conventions need not agree between the uses.

Neither description allows reading the complement N to
choose a response that will later be justified by resampling
that same complement. In particular a test on the whole
physical execution, such as `All`, is reserved for the
completed table.

## 6. A fresh public word at a previously unexamined packet

Fix k, B, x, and any auxiliary data independent of the
remaining entries of T and the tape d. For example fix
the starts r, the digest options h and the fibres i of
Status. Here r again denotes starts, distinct from a
symbolic read in the construction of B. Use q independent uniform words d, independent
of T. Consider any deterministic service with q steps,
padding after stopping. We require these properties.

1. Its proposed request, cache and decision to use an
   index at step j are functions of the fixed data and
   the words of d **strictly before** j. In particular
   it has no access to the words of T on N.
2. After seeing word j its next state can be computed
   from the same data and the words through j. No future
   tape word is used.

At step j let kⱼ be the cell of a first public read in
N, and absent on all other steps. Here a first read means
an actual ask with empty cache entry, counting reads from
the verifier as well. A cell of N is a one-block query,
so two such queries of the same cell coincide by
[Status §2.1](Uniform2754WorkerThreeStatus.md#21-four-disjoint-sets).
Use the cache of [`Service.next`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverService.lean#L23-L49),
which prepends every read. Hence all present kⱼ are
distinct. The kⱼ are functions of the fixed data and
strict tape prefixes. In this definition the observer
of the execution can know all of x, even if the service
does not. Taking no cell after a stop preserves these
properties.

Define W by replacing `T(kⱼ)` with `d(j)` whenever
kⱼ is present, leaving all other cells fixed. Define d′
by putting the old `T(kⱼ)` at the corresponding tape
indices and keeping d elsewhere. Then

    (W on N, d′) is uniform on (N → Answer) × Tape q.               (5)

Indeed this map on the finite product is a bijection.
Recover d from left to right. At j the recovered prefix
determines kⱼ. For an absent key use `d′(j)`. For a
present key use `W(kⱼ)` and restore `T(kⱼ) = d′(j)`.
Afterwards restore all unused entries from W. Induction
on j proves that this recovers every input, using
distinctness to ensure no later replacement overwrote a
word. Thus the map is injective and hence bijective on
this product. The uniform probability of every input
pair proves (5).

This proof also permits any subset of the first reads
chosen using the same fixed data and strict prefixes.
Here we will use **all** first public reads on N. At each
such step the physical answer in W is the word at that
index of d. For an examined packet the answer in W is
still the word prepared in (4). In particular no request
in an inactive block changes its answer in this move.

### 6.1 What can be averaged at the destination

By (5), averaging over the independent T on N and d, W
has the very law of T conditional on B,x. By §§4–5 it
follows, at each fixed k,r,h,i, that

    E_{T∈S,d} F(W) = E_{T∈S} F(T)                                  (6)

for every rational-valued function F on tables, when using the
second description of §5. In the first description include
the prepared draws in the expectation. The choice of
service can depend on r,h,i as long as it satisfies §6
at those fixed values.

Thus a test only on the destination and the data in
[Status (15)](Uniform2754WorkerThreeStatus.md#71-moving-a-test-back-to-the-installed-law)
has the same transfer to the installed law. In particular
one can use the original kept win indicator in (6),
including `All` at W. No independence of W and the
**input** tape d is asserted. For example the physical
answer at a first read on N has just been set to the
corresponding d word.

The remaining step for a comparison is to construct a
service that meets §6 and the reader timing conditions,
to pay for use of hidden inputs, and to show where the
service agrees with the physical answers. Equation (6)
alone establishes none of these pointwise agreements.
