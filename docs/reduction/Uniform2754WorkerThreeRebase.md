# Changing the row-two base without changing the owner selection

Paper proof for K = 5713 and the 2,752-byte sign image.
Lean references are to
`a5260b9df4abb06ec4d0acdbef39b85aed0f19d2`.
Use [Lower inputs](Uniform2754WorkerThreeLowerInputs.md),
[Selection](Uniform2754WorkerThreeSelection.md) and
[Signer visit](Uniform2754WorkerThreeSignerVisit.md) for the
instruction arguments.

## 1. Statement

There is a choice of local table coordinates in which the
following can be computed without the key, the row-two bank,
the seed answers or the digest answers.

* **At fixed higher data and normalized local block** one
  can compute the physical owner return for the failure
  mask, the ordered history of all its offers and, on
  success, its selected tree. This includes every selected
  pair of half indices and every selected nonce index. It
  works before the first visit to the place. Reachability,
  elapsed time and release are separate.
* **At a single representative of a successful auxiliary
  history** one can check the correspondence of the two
  selections. The check in §5 implies correspondence
  throughout that class, including every resampling of the
  selected labels and completion of the free cells of
  [Replay law](Uniform2754WorkerThreeReplayLaw.md).
  The check uses the actual examined menu and selected
  links. It imposes no conditions on unused nonce indices.

There are two alternatives for the status bit. One uses
[`Success`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLaw.lean#L13-L43)
and retains the auxiliary law. The other uses the physical
return and gives compatibility at once. Neither result
assumes that the two bits coincide. Section 6 treats a
good offer with no successful return under a compatible
mask. It proves exactly when there can be no release, and
which case remains if the only visits were interrupted.

Call a request on two half zeros an **owner root** and
a request at the final judge of the owner tree an **HT0
draw**. The first is a kind-5 tip at a particular owner.
The second is a layer-zero callback at a place. They must
be kept distinct in a probability estimate.

## 2. A table with a fixed base

Identify a one-block packet with its cell. Use L of
[Status §2.1](Uniform2754WorkerThreeStatus.md#21-four-disjoint-sets)
and Lₚ of §4.1 there. Here L is all `LocalKey` cells,
including packets with nonphysical indices. Write h for
the subtable on L. Call the data **higher** if they give

1. the width, p and the leaf coordinates, code and count
   tables, and the incoming HT0 target carry tₚ,
2. the answers to all kind-6 joins at p and layer-zero
   callbacks at p.

For the auxiliary construction keep the whole
[`upperAnswers`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomUpper.lean#L10-L37)
fixed. Its additional coordinates are immaterial to the
physical argument. The same holds for any other constants
chosen before sampling h and the lower rows.

### 2.1 The permutation

The [base](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L53-L90)
b of a physical table sends a position, quarter site i
and side a to the row-two zero at `2i+a`. Indeed
[`row_two`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L87-L90)
removes the modulus there. In the definition of `layer`
the first step is the terminal row, then the successive
joins use rows 44 through 2. The definitions of
[the packets and reductions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L8-L47)
and `down` give exactly (1) of Lower inputs at each
visited site. When the current site is in the physical
width, each required child is in the next width. Below
saturation at 2049 this follows by doubling. At or after
saturation take the remainder. Thus the possibly larger
domain of the Lean base makes no difference to these
operands.

Let b° be the identically zero label. It is an actual
base for the auxiliary law. Fill every deeper packet of
[`draw`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L39-L47)
with the all-zero answer and take the zero key.
Every output label is then zero, through degree zero of
row two. This fill is disjoint from L by
[`separate`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L92-L101)
and from the upper cells by their headers. In fact each
deeper packet has low byte 231 and each upper cell has
low byte 0 or 4. We can use as reference exterior these
upper answers, with zeros elsewhere. In particular b°
is fixed on its entire surroundings by
[`base_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L102-L108).

Use [`QIndex` and `quarterCell`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportSwap.lean#L9-L20).
For index v consisting of position, site and nonce,
let Q(b,v) be the
[quarter request](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754CallsAddress.lean#L102-L110)
using b's two ordered labels at this site. Put

    S = switch b° b,
    h_b(c) = h(S c)       for c ∈ L.                              (1)

This exchanges Q(b°,v) with Q(b,v) for every v. An equal
pair is fixed. Two pairs for different v do not intersect,
by `quarter_index`, even across bases. Every other cell
is fixed. These are precisely
[the two switch equations and involution](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportSwap.lean#L21-L68).
In particular S restricts to a permutation of each Lₚ and
of the remaining local block. Only the quarter **pair**
of degree seven can move. A different nonce is a different
index, and all five indices are included.

For any fixed exterior giving b, this maps the uniform
product on L bijectively to the uniform product on L.
In the reverse direction, normalizing an originally
uniform local table by (1) gives a uniform h independent
of that exterior. For each fixed exterior and each h the
conditional mass is the same `2^(−256·#L)`, by the
single inverse (1). This statement is **before** any
status, win or completeness test. After a restriction
defined in normalized coordinates one must transport
that restriction as well.

### 2.2 The auxiliary bit

For each place choose width, fuel and a
[`Request`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754CallsGate.lean#L16-L24)
as functions of fixed data alone. Supply the request by
a **constant** policy at this place. This matters since
[`preassigned`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomUpper.lean#L66-L74)
includes [`prepared`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomSelectors.lean#L76-L94)
and can otherwise inspect lower draws. For a table T°
with the reference exterior and h on L, compute `Success`
at the zero key. For the physical exterior and actual key
use h_b on L and the same policy and fuel.

The two tests agree for each out. First keep the reference
exterior and give the driver the base argument b by hand.
[`rebase_chains` and `rebase_delivered`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportRebase.lean#L24-L58)
identify all chains and delivered reductions after (1).
The address of an owner root is unchanged, and the
non-quarter cases use the same unary and pair answers.
Next replace the exterior. These chains and returns inspect
only L, once given b. In particular the change to the key
and lower table only supplies the b already in use.
The upper map and constant request are common, hence so
are control and the winner test. Apply
[`drive_ext`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportRebaseRun.lean#L10-L42)
with those two equalities, then unfold `Success`. This
works also when the drive fails or the winner test fails.

Consequently [Status §4.1](Uniform2754WorkerThreeStatus.md#41-independent-blocks-at-fixed-exterior)
and Replay law §§2–5 can be used **as stated** on T°,
including the application of
[`law`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLaw.lean#L62-L80).
In particular no extension of that theorem to arbitrary
prescribed base arguments is needed. The chosen indices
and examined slots on the physical side are the same.
For the base change alone this is
[`rebase_menus` and `rebase_summary`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteBaseHistory.lean#L26-L35),
with [`rebase_transcript`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportQueueSiteBaseFailed.lean#L62-L65).
For the exterior change use the same out, choose map,
chains and local calls, with `again = fs = []`. The
membership test (2) of Replay law transports cell by
cell. Its quarter addresses now use b and everything
else uses the same address at a given x. This argument
does not identify the two exteriors or condition on an
actual sign.

## 3. Supplying the higher data before the key

Use the installed experiment of
[Issue log §1](Uniform2754WorkerThreeIssueLog.md#1-one-deletion-before-change-of-measure)
averaged over uniform sk. Fix the following data e°.

* Take the layout and raw coefficient table ρ of
  [`installedDraw`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752MachineTransfer.lean#L129-L140).
  Neither draw takes the key as an argument.
* Keep all ordinary upper cells, including the final key
  calls, with their original answers. These are the chain,
  tip, join and judge cells described below. Keep the full
  upper map of §2 as well, using a single answer at each
  shared address. Other independent data such as the player
  tape can be fixed at this stage.
* For coefficient calls use the following array, indexed
  by words zero and one of the packet, with word zero
  ending in byte 1. In the actual table put its entries at
  words two and three equal to the two limbs of σ, the high
  128 bits of sk, and the remaining words zero. Use ρ for
  the installed indices. For every other index in this array
  draw an independent uniform word.

The last convention avoids a coverage assumption on the
installed index type. Indeed the
[coefficient format](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29TreePackets.lean#L24-L32)
has exactly these two seed limbs. By the
[header, tree word and injectivity](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754ImagesAddress.lean#L6-L49)
the installed indices use distinct pairs of words zero and
one, independent of σ. All the additional positions are
ordinary independent cells for fixed sk, since they are
disjoint from the installed ones and each other. Fill other
ordinary addresses from independent background words.
For each fixed sk this is the same conditional table law
as in Status §2.2. The location of this entire array can
therefore be deferred. In particular e° need not include
the address at which **any** of its entries is put.
This gives no permission to answer a public coefficient
request using a hidden seed.

Use real runs at arbitrary extensions of these data, with
lower bases b, raw tables h_b as in (1), and arbitrary scan
answers. Compare histories at reached upper addresses as in
[Signer visit §6.1](Uniform2754WorkerThreeSignerVisit.md#61-two-occurrences-of-an-address).
The key may now change. Here are the details that extend
that induction.

1. The source words at 16,24 are the two limbs of σ.
   At HT3 every group uses the same layer, tree, group
   and call index. Only the two seed limbs of its
   request can differ. The answers are identical by
   [Upper inputs §2.2](Uniform2754WorkerThreeUpperInputs.md#22-groups-of-leaves)
   and the common array. Hence every multiply-add has
   the same inputs. At each chain step the operands and
   the high mask agree by column induction, including
   every folded pair. These packets have low twelve
   bits zero. They read the common ordinary table.
   The group contents in scratch memory are reinitialized
   as in Upper inputs §§2–3. In particular the seed
   words of an old request are not implicit operands of
   a later chain.
2. The equal endpoint triples give the same tips, second
   tip requests when present, and joins, whose low twelve
   bits are 256, 2304 and 512. The common answers imply
   equal entry values, pointer decisions, filters and
   selected operands in order. This includes the return
   status. Use [Selection §§3–5](Uniform2754WorkerThreeSelection.md#3-what-an-append-records)
   at the same live list cursors. The HT3 comparison
   with key generation is made **within** each extension
   by [Signer visit §2.2](Uniform2754WorkerThreeSignerVisit.md#22-comparison-with-key-generation).
   With the common top pair the last three key requests
   of Status §2.3 also agree. Their low bytes are zero.
3. At each lower HT, fixing its tree number fixes the
   required higher address and leaf in the selected
   higher tree. Thus the higher path gives the same
   target before any offer by this tree. Repeat 1 and
   2 and include the actual callbacks. Those use low
   byte 4 and therefore the common table. The count
   banks are computed from the same constants. By
   [Upper inputs §5](Uniform2754WorkerThreeUpperInputs.md#5-the-callback)
   equal answers, counters and targets give the same
   decision and on acceptance the same digits. At this
   stage the mark stores may depend on the requested
   leaf. They supply no input to selection.
4. On reaching the owner search, p fixes the whole
   higher suffix including lf₀. Use the HT0 tree in
   step 3. Its own callback was for HT1. Its selected
   path gives tₚ, the opposite leaf value modulo 54398
   at `x2+32`, by
   [Signer slots §4.2](Uniform2754WorkerThreeSignerSlots.md#42-three-kinds-of-write).
   This is independent of every owner root and HT0
   draw. It is also distinct in function from the
   argument mark modulo 75723 of Issue log §4.

No addresses indexed by the low half of sk enter these
calculations. Changes to the scan determine which visits
occur. They do not enter the group or selection inductions.
At a retry use the frame reset in Signer visit §§3–6.
This proves agreement through the common completed prefix
at each address. In particular a returned zero and a
returned one at the same HT address cannot coexist.

For use as functions of e°, choose the common top and pk
from any extension with `All`, if one exists, and zeros
otherwise. At each p choose tₚ from any reached owner
launch in a successful sign over all extensions, or take
zero if none exists. Include launches on earlier paid
visits in the same sign. The proved equality makes these
choices independent of the witness. These are functions
on finite data before drawing the remaining coordinates.
Even the existence question ranges over all extensions,
without restricting the law to those reaching p.
The same construction works for the higher paths and
HT marks defined by a reached launch, with the appropriate
accepted digits supplied when computing the marks.

Take as top, suffix and branch failure sets the addresses
of completed zeroes in successful signs over these
extensions, as in
[Issue log §4.1](Uniform2754WorkerThreeIssueLog.md#41-existence-before-sampling-the-message-answers).
Step 3 proves compatibility. Take D to be the tuples
clear of all three sets. Every owner launch under
consideration has a tuple in D. These choices do not
use h. In particular no selected path at another owner
can act as a source of information about h by changing
D or tₚ.

## 4. The physical search in normalized coordinates

At each packed p use its real height

    d = 4 + [lf₁ ≥ 960] + [lf₃ ≥ 312].

With the data above, define Rₚ by running the **local
owner subroutine** from its initialized inputs, replacing
the row-two copy by zeros and taking h for the local
answers. Use p, d, lf₀, tₚ and the count banks just
specified. Use legal dummy cut values and routing bits
in the ranges of Lower inputs, for instance the capture
positions of a fixed path through the 46 levels with
cuts zero. Only the two menu rows can make further
captures during the search. Stop at the tree return,
before the writer. We describe the local computation
through its menu, heap and callback operations. No
signer scan or release is included.

More explicitly, initialize as at `7164` and the selected
launch in
[Signer visit §4.3](Uniform2754WorkerThreeSignerVisit.md#43-ring-and-owner).
The live bank over `[0x44000,0x48000)` has `8·2^d`
endpoints, and every active menu flag is clear. Use
the frames and ports of
[Selection §2](Uniform2754WorkerThreeSelection.md#2-layout-and-registers)
and its two passes. Start the refusal counter at zero
and the offer counter at 722181. Save the list of
answered HT0 draws, including the last one if present.
Also save the menu indices, links and completed entries
at every site, including discards, and on a success
the selected pair and descendant pointers. A reuse
of a complete entry is recorded as such. It makes no
new call. One can equivalently run an isolated copy
with the same live inputs and arbitrary inactive memory
under the invariants of those two references.

In this local definition take the success bit sₚ to
be one iff a return of one is reached in finitely many
steps before any other exit. Use zero otherwise. For
prefix assertions take the deterministic trace through
each finite prefix, with no global timeout. No bound
on time to return is needed. The saved examinations
are finite even if one uses this convention. There
are only the capped lists and the bounded offer count.
In particular, between responses to a parent a pending
partner scan retains its cursor. Each comparison advances
it or consumes a new supplier. There is no restart with
a new list on a first-pass interruption. In the second
pass each frame finishes its first list at most once
and each new join append supplies a pointer before the
STOP test. Use
[Signer visit §4.1](Uniform2754WorkerThreeSignerVisit.md#41-what-a-tree-may-change)
for the bounds on both passes and
[Lower inputs §3.1](Uniform2754WorkerThreeLowerInputs.md#31-the-exact-pairs)
for the calls per tip. This convention does not extend
the fuel of a physical execution.

### 4.1 Equality through the reached prefix

For every paid visit to p in the runs of §3, the physical
search is a prefix of Rₚ in the following sense. Count
operations in order, disregarding elapsed instructions
and stores private to a requested capture. Replace each
genuine physical quarter pair at v by Q(b°,v). Then
the menu calls and answers, tip and join entries with
links and their projections, comparisons and filters,
HT0 draw packets and answers, counters and return at
corresponding operations agree. A completed actual
return agrees with the return of Rₚ. The same prefix
comparison works on interruptions whenever the live
launch and common higher inputs have been supplied.

Prove this by simultaneous induction.

* Start with the actual base b in the row-two copy
  by §2.1, the common launch data by §3 and the reset
  of Signer visit §6.1. In particular at `6d98` the flag
  clear applies even with residual data from a previous
  visit in this very sign. Each live heap frame starts
  with STEP and CUR zero, END at START and USED at OUT.
  COMPLETE is assigned before use. The old retry words
  do not initialize either counter.
* Suppose the next tip is demanded. The heap frame gives
  the same owner z and index `i=(END−START)/32`. The
  pair P(i) and the two pairs P(h) for its half indices
  are fixed in this order by Lower inputs §3.1. Induct
  over the two sides, cache tests and chain operations.
  The same flags are set and the same records have
  been filled. Every new quarter starts with Q(b,v)
  on the physical side. Its **whole** answer is
  `h_b(Q(b,v)) = h(Q(b°,v))` by (1). Its next unary
  operand is thus the same, and each unary packet
  and answer agrees down to zero. A half uses the
  ordered quarter zeros and then the same seven unary
  steps. Every hit reads only links or endpoints
  already common. The writes at record offsets 24,32,40
  can differ with the capture, but
  [Lower inputs §§3.2–3.3](Uniform2754WorkerThreeLowerInputs.md#32-cache-invariant)
  excludes these offsets from the reads before opening.
  Stores of cut data in the preceding lower fill have
  no effect on the row-two endpoints.
* On exit from a menu, the ordered half zeros give
  precisely (2) of
  [Ring and owner trace §3.1](Uniform2754WorkerThreeRingTrace.md#31-the-actual-ordered-root).
  This packet and its whole answer agree by (1).
  In particular the two-word projection

      M(a) = (a mod 2^120) + ((a / 2^128 mod 2^64) mod 131)·2^120

  and both links agree. A parent uses those two-word
  values. Its packet (3) and the draw packet (4) there
  are [`Wire.upper`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754CallsUpper.lean#L13-L28)
  at merge and offer respectively. Indeed each M is
  below `131·2^120 < 2^128` so both high bits are zero.
  The local parent index is below 32, the height
  below 5, and `lf₀ = p mod 512`. Thus they use common
  replies. The links, twin flags and partial scans are
  updated identically, including pointer reuse, discards
  and either transition out of the first pass.
* At every callback apply Upper inputs §5. The per-call
  budget test and decrement agree. The comparison and
  screen use identical inputs, including tₚ. An actual
  fourteenth refusal gives 4. A return of zero can
  continue only within budget. A return of one selects
  unless the phase-zero test of x26 vetoes it, in which
  case both invocations end in a miss. The resume cursor
  and saved pointers on continuation agree. At either
  exit of the induction only corresponding completed
  events are asserted. In particular an answered draw
  can be the last event **before** its callback returns.

On a successful Rₚ, Selection §§4–6 thus applies to
the selected records of every completed success at p.
This uses the actual selected **pointers**, including
the possibly different selected index at each owner.
Changing the owner o of the opening changes which
pointer is followed. It cannot change the tree.
The argument also fixes the complete callback word
on success. It imposes no recognition test on an
unexamined packet.

### 4.2 Compatible physical bits

Thus sₚ is a function of e° and h restricted to Lₚ.
Use the failure set

    leaf = { t ∈ D | s_{p(t)} = 0 }.                              (2)

For any reached owner zero in a successful sign, the
tuple is in D and §4.1 gives sₚ = 0. For a one it
gives sₚ = 1. Together with §3 these are all four
implications of
[Issue log §4](Uniform2754WorkerThreeIssueLog.md#4-a-compatible-failure-mask),
including visits before issuance. In particular a
phase-zero veto producing a zero is covered.

Condition on e° and draw h uniformly. Distinct tuples
have disjoint Lₚ by the packing of
[Status §4.2](Uniform2754WorkerThreeStatus.md#42-a-joint-failure-moment).
Hence for every set J of tuples,

    Pr[J ⊆ leaf] =
      E_{e°} [1[J ⊆ D] · ∏_{t∈J} Pr_h[s_{p(t)} = 0 | e°]].        (3)

This includes J of size 110. Conditioning on the full
bit vector restricts each block separately and leaves
the other blocks independent with their indicated
restrictions. It leaves the exterior coordinates
not yet drawn at e° independent of h whenever they
were sampled independently of h before conditioning.
This gives the physical-bit version of the product
and mask identity. Bounding (3) is a further input.
If using the auxiliary bit of §2.2 in (2), compatibility
requires its equality to sₚ at the relevant returns, or
a separate allowance for discrepancies.

## 5. A check at one representative

Use the auxiliary-bit alternative of §2.2. At an auxiliary
success fix one representative T₀ of its normalized
history class. Use I, x₀, X and H(x) of Replay law §§2–3,
and evaluate Rₚ on that representative. Take the following
check, separately for this projected class at p.

1. Rₚ returns one. Match the width and owner numbering.
   For each tip entry i of z in Rₚ, require that the
   corresponding pair P(i) is an examined auxiliary
   owner offer at z. Require the two half indices there
   and their component quarter indices P(h), at the
   corresponding sites, to be examined in the auxiliary
   menu. Include **all** entries made through this
   return, even if subsequently filtered out.
2. At each z the pair of half indices in the actual
   selected entry equals the auxiliary chosen pair.
   Their component nonce indices must correspond in
   order under P.
3. For use in descent also check at each z that every
   auxiliary owner-root packet with the selected M
   equals the physical selected packet there. It
   suffices that every such packet occurs in Rₚ.
   Indeed at a successful Rₚ the corresponding tip
   entry is then the selected entry by Selection §6.

Here “examined” refers to the slots and offers of
Replay law §2.1, so a repeated root packet has just
one representative in I. The index condition is on
the offered pairs before merging identical packets.
The check does not require the auxiliary chronology
to be the machine chronology. In the third test, an
extra auxiliary packet *outside* the physical history
cannot be discarded solely because it is extra.

### 5.1 Propagation through the class

Assume 1 and 2. At **every** x in X and U in H(x),
compute the actual Rₚ from U. The same chronological
tip demands, links and choices occur, with the same
two-word values at tips and joins. The HT0 draws
and answers, continuation across any refusals, final
ordered pair and digit vector are identical to the
representative's. Every selected physical chain has
the corresponding labels at x. This includes the
unchanged half zero and the possibly changed quarter
zero. If 3 holds it holds throughout this comparison.

For the proof use
[Replay law §3.4](Uniform2754WorkerThreeReplayLaw.md#34-what-the-actual-menu-recovers).
At each symbolic read I prescribes the full retained
label or, on an owner root, only its truncation.
The actual answers can differ in omitted bits.
Run the induction of §4.1 through Rₚ at T₀ and compare
with Rₚ at U, using the following stronger invariant
in place of equality on the two chain banks.

* A live record has the same index and pointers.
  At every degree computed for that record the physical
  label at U equals the slot given by Replay law §2.2
  at x. Thus the endpoints of quarters can differ
  across the runs. Those of halves cannot, since half
  degree zero has no selected coordinate.
* At a new tip request i use condition 1. Its quarter
  nonce reads are among the examined ones. The address
  at that nonce uses the common zero base. On a miss
  the degree-seven label is prescribed at x, and
  downward induction on the operand proves exactly
  the prescribed addresses and labels down to zero.
  The half pair uses those two quarter zeros at x,
  in the order P(h), whether the quarter records are
  hits or misses. Repeat the downward induction.
  This proves the invariant using membership in H(x)
  only at the corresponding cells. In particular
  a unary packet at x need not equal its old packet
  at x₀.
* Each owner-root packet now agrees with its packet
  at T₀. Its value M is unchanged by the constraint on
  I. Indeed [`truncate`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportPay.lean#L9-L24)
  retains exactly the low 120 bits and the residue,
  which give M after packing with shift 120. At the
  physical chain sites use the triple identity of
  [Lower inputs §6.1](Uniform2754WorkerThreeLowerInputs.md#61-what-holds-before-assuming-a-good-auxiliary-draw)
  and [`encode`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportWire.lean#L8-L15).
  The heap above the tips therefore sees common
  values and links. Every comparison, transition,
  merge and callback in §4.1 sees equal control data.
  Induct to the same return. Condition 2 identifies
  the selected indices there. In 3 all the tested
  packets and values stayed fixed, proving the last
  assertion.

This proves the claim without any equality assumption
on the remaining entries of U. Applying §4.1 transports
it to the actual base b. It also holds after the
replacement of the other local cells by
[Replay law §6](Uniform2754WorkerThreeReplayLaw.md#6-a-fresh-public-word-at-a-previously-unexamined-packet)
since for fixed x the prescribed cells are untouched.
Equivalently normalize the destination first and apply
the same argument to that member of H(x).

### 5.2 Which data to use

For a target at z take M of the tip of Rₚ at T₀ selected
by the actual pointers. For the fields of a
particular opening use those pointers to choose the
two halves, then the quarter indices, as in
[Lower inputs §5](Uniform2754WorkerThreeLowerInputs.md#5-exactly-what-the-opening-sends).
In particular, at turns b₀,b₁ the nonce F138 is
the component b₁ of P of the selected half index at b₀.
F2 is the opposite half at degree D₀, F3 the opposite
quarter of the chosen half at D₁. Supply the labels
at **x** for those cuts. For a half cut zero use the
common endpoint. Conditions 1 and 2 suffice for the
selection and for these data. For an examined root
matching M in
[Local reads §4.3](Uniform2754WorkerThreeLocalRead.md#43-the-output-implication)
use 3 to infer equality of the ordered packet, then
of both half endpoints. This explains the different
roles of the three tests.

The target is allowed to depend on the representative
after drawing the status class. The carry, policy and
failure sets were already fixed at their earlier stages.
Fixing the policy never amounts to computing the
selected root from the policy alone.

## 6. The last good packet and the release time

This last statement uses the physical Rₚ of §4, with or
without the check of §5. Call an answered HT0 draw
good if its answer passes
[`judgeAll`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752Judge.lean#L28-L31)
at layer zero and tₚ. Once a good draw is answered
in Rₚ there is **no further draw**. By Upper inputs
§5 and [Selection §5](Uniform2754WorkerThreeSelection.md#5-selecting-at-the-root)
the ensuing callback returns one. It either selects
or ends the search in a miss. An interruption before
that decision gives an even shorter prefix.

Thus for every finite list of compared invocations the
union of their answered draws contains at most one good
packet, even in the absence of a successful invocation.
If Rₚ has good draw number n, and kᵢ draws have been
answered in invocation i, the number of good occurrences
in the list is exactly

    ∑ i, [kᵢ = n].

Indeed §4.1 identifies each projected list with the
first kᵢ draws of Rₚ. No earlier draw can have the same
packet as the good draw, since the table, tₚ and judge
would give an earlier good answer. If Rₚ has no good
draw there are no such occurrences. If it returns
one then its good draw exists and contains the final
selected pair. This recovers
[Signer visit §6.3](Uniform2754WorkerThreeSignerVisit.md#63-many-calls-one-selected-packet)
even for a first public request preceding any visits.
One still needs agreement of the answer at **that
first public request** to use an examined answer.

For release, take a counted path on `All` and a compatible
usable mask, with the common processed prefix of
[Issue log §6](Uniform2754WorkerThreeIssueLog.md#6-which-log-entries-the-core-records).
If no owner invocation at p has succeeded in this prefix,
no processed sign in it has a present lookup at p.
Otherwise that very lookup corresponds to the actual
issue at p by Issue log §§5–6, whose path includes a
successful owner return by Signer visit §5.2. Include
every occurrence of a repeated sign in this implication.
In particular the gathered set at p is empty, the closure
of [Opening grant §3](Uniform2754WorkerThreeOpeningGrant.md#3-a-finite-closure-at-a-single-place)
is empty there since every rule requires at least one
premise, and its projection in §5 there is empty. This
uses the correspondence with **all** processed lookups.
Merely testing whether a simulated payload was absent
would be insufficient.

* On a good draw followed by the veto in Rₚ, sₚ is zero
  and no compared visit can succeed at p. The preceding
  paragraph applies at every prefix. With (2), p is
  outside the keep set even if it is ineligible in D.
* If only the visits so far were interrupted, sₚ may be
  one. The paragraph applies until an actual issue at p,
  with the current grant available at that lookup as in
  Opening grant §5.1. On a counted path under `All` a
  sign cannot end in an interruption. This case is also
  useful for comparisons of shorter histories.

Absence of release alone does not exclude a verifier
acceptance at a failed place. In particular the veto
case supplies no selected tree by Selection §5. A
security bound still needs the implication or price
for a verifier reaching such a packet, and the price
of a good **unexamined** draw. For the auxiliary
choice the checks of §5 and agreement at completed
failures remain inputs. For the physical choice one
needs the conditional sampling and service estimates
on its own success and failure classes. No numerical
loss or Lean build is claimed here.

## 7. Image check

Use Python 3.11 or later with assertions enabled.
From a checkout with these notes and the pinned
revision, at the repository root run

```sh
rev=a5260b9df4abb06ec4d0acdbef39b85aed0f19d2
work=$(mktemp -d)
git show "$rev":src/SignImage2752.lean > "$work/SignImage2752.lean"
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeRebase.py \
  "$work/SignImage2752.lean"
```

[The check](scripts/Uniform2754WorkerThreeRebase.py)
uses the pinned buffers through the
[instruction reader](scripts/Uniform2754WorkerThreeSignerSlots.py).
It builds the count banks, supplies synthetic live
inputs at `6d8c` with stale owner storage, and runs the
clear, launch, menu, selection and real callbacks. At
each depth run three cases on a zero bank and again
on a nonzero bank with different cuts and stale bytes.
Each invocation starts after the scan would have stored
the paid slot at `STATE + 8`. Supply slot 26 for the zero
bank and slot 1 for the nonzero bank. The checker verifies
the place and paid slot at `7164` on every launch.
Compare every completed list entry including discarded
values, every call in order up to the substitutions,
and the actual pointers and counters at `2134`, immediately
after each callback HASH. Resume from that PC. In the
third run of each success also vary the 46 selected
labels per owner and bit 120 of each owner-root reply.
The synthetic join and callback answers assigned in
the first run are reused at their exact addresses.
The leftmost owner reaches at least entry four, so
the check includes a noninitial selected nonce.

| d | Calls on success or veto | Quarter pairs there | Changed labels on success | Calls on stop | Quarter pairs on stop |
|---|---:|---:|---:|---:|---:|
| 4 | 911 | 70 | 736 | 964 | 72 |
| 5 | 1713 | 134 | 1472 | 1768 | 136 |
| 6 | 3315 | 262 | 2944 | 3372 | 264 |

The success and veto each have two counted refusals
and then a good answer. The veto duplicates the
first two values at the leftmost tip and checks x26
and exit zero. The stop has fourteen refusals and
exit four. These are counts per local invocation.
The fixtures exercise the first pass, without a
completeness claim about second-pass behavior or
a probability estimate from the samples.
