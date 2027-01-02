# Replaying an owner walk with changed quarter zeros

This is the two-label comparison in ReaderStepCensus2752
4.4.4.2.2. Use the physical proofs on bramcohen/astra-w19-supplier
at b338fc2e1. The common-root lemma of ReaderPhysicalCold requires
all projected words equal. For a middle box that premise fails
even at a warm slot. Changing a selected quarter zero from 0 to 1
changes its root. SignLogA5MenuCache2752.Payload.root on that slot
would imply 0 = 1 by projection. The following weaker conclusion
is sufficient for the control result. Do not export a PairedHit
between the two assignments.

## 1. Relation at cache boundaries

For 4.4.4 and 4.4.4.2 the relation EndpointPair and the move
lemma below are proposals. Use the projected visit and ancestry
hypotheses of §5 and the successful visible grants in
ReaderVisibleGrants2752 §5. The Lean steps used by ReaderMiddleProbe2752
§3 are on bramcohen/astra-w23-menu at fea73fa26. They are
ReaderMenuChoice2752 lines 35 and 70 (probe_iff and transport),
ReaderPartialProbe2752 line 17 (StableAt) and ReaderMenuGrid2752
line 14 (partial_eM). They still require the pointwise cover,
charge and conditional law. The fee here uses readerGamma.
The later budget comparison uses readerGamma′.

Use the namespace, opens and variables of SignLogA5MenuCache2752.

```lean
structure EndpointPair (L : Finset (Slot d)) (s t : MachineState) : Prop where
  left : ∀ x, Hot s x ↔ x ∈ L
  right : ∀ x, Hot t x ↔ x ∈ L
  root : ∀ x ∈ L, 20 ≤ x.2.val → load t (addrOf x) = load s (addrOf x)
  small : ∀ x ∈ L, Small (load s (addrOf x+24))
  otherSmall : ∀ x ∈ L, Small (load t (addrOf x+24))
  meta : ∀ x ∈ L, Meta L x (s.getMem (addrOf x+48)) (t.getMem (addrOf x+48))

theorem EndpointPair.move (p : EndpointPair L s t)
    (l : ∀ x, Hot u x ↔ Hot s x) (r : ∀ x, Hot v x ↔ Hot t x)
    (a : ∀ x ∈ L, Unchanged s u x) (b : ∀ x ∈ L, Unchanged t v x) :
    EndpointPair L u v
```

Compose l and r with left and right respectively. For root
rewrite with both Unchanged.root. Rewrite the two Small goals
with Unchanged.mark. For Meta specialize each Unchanged at 48.
Empty follows from clear flags. For a new slot x use insert x L.
At y distinct from x apply the same calculation with otherSlots
and Meta.mono. At x use the final flag store on each side and
the two Done payloads. The new root obligation when x is a
quarter follows by contradiction from x.2.val < 20.

Strengthen this relation by keeping the two *separate* fill
equations at every live slot. For a quarter use the actual root
and saved mark of quarterFill with that side's own hash, deep
zeros and capture degree. For a half use the root and mark of
halfFill on that side, including links to the two ordered quarter
slots. These are the load conclusions of History.quarterStored
and History.halfStored. They can be retained directly at birth
from Done and Linked and carried by Unchanged at offsets below
64. In particular a right suffix needs no prior right History
if it starts at a clear cache. Keep both loads at the fixed
initial deep addresses via the respective frame equations.

## 2. Scheduling lemma

Assume common header, row parameters, high bytes, zero inputs,
the same start descriptors and public answers, and the paired
indexed prescriptions of ReaderPoolLaw2752 §6 and
ReaderVisibleGrants2752 §4. At every visited rank require each
side's table to contain its own prescribed full replies, with
the same half endpoint projection. This comparison is between
two **realizations** of the indexed prescriptions. It does not
assume that their actual visited index sets agree. It suffices
to prescribe on the left path, by the following induction.

For a quarter use site 4*o+2*t+j and nonce Width.coord k.val b
of ReaderPhysicalCold. The common high bytes determine these
before the call. At degree seven the two deep operands in each
Arm are the fixed loads by copyMenu, heldData and quarterAddresses.
The pair header and nonce give the prescribed top query.
For a half use site 2*o+t, nonce zero and the ordered child
roots on **that side**, as proved below. For either fill,
induct downward from seven. At top use walk_top and the
projection of the prescribed answer. If the node at e+1 has
the prescribed label, walk_next identifies the next request
as the unary packet at e with exactly that label and zero
padding. Indeed smallUnpack and smallWalk give Small, so
limbsUnique recovers the entire operand triple from its label.
Read that side's prescribed full reply there and project.
This proves the assertion down to zero, before using Done for
the final stores. The old packet need not occur on the new side.
The same index at a repeated request uses the same prescription.
Different inputs cannot be collapsed by this argument without
the separation condition of 4.4.4.2.2.1. The final half roots
agree by the fixed endpoint projection and limbsUnique. No
corresponding assertion is used for quarter roots.

## 3. Cache branches

In QuarterPath the two flag tests agree by left and right.
On a hit take the direct continuation and carry the equations
by move. On a miss run Chain.run once per side. The scheduling
lemma supplies the two fill equations. Insert the quarter by §1
with smallSpec twice and the common nonce at offset 48. Keep
its actual, possibly different roots. Charge 11 or 269 steps
and consume 267 credit on insertion exactly as in Cold.

For a half hit take the bypass at the common high byte and
slot. Use the old half root equality. At offset 48, Meta.2
applied separately to false and true identifies the two live
targets. The saved link equations identify them as the children
of the original miss. A hit need not perform any new link store.
The old targets remain live by inclusion. There is no redraw
or change to the capture degree of that birth.

For a half miss use beginRun, the two ordered QuarterPath
comparisons and completeBorn. A quarter hit supplies its own
old stored equation, a miss the newly inserted equation. Slots
have different side indices even for equal nonce numbers. By
the slot bounds each insertion is disjoint from the cold half.
At completeBorn rewrite lw,rw' using mw and the two left stored
equations, and lz,rz using mz and the two **right** stored
equations. Thus each call uses exactly the inputs of its own
halfFill. Apply §2, then the insertion calculation with half
root equality, smallSpec twice and linkMeta using both Linked
witnesses. This covers all four hit patterns. The begin and
completion lengths are 9 and 254 with the original link costs.
Move the first result through the spill before processing the
second side. All old payload equations survive by otherSlots.
Both the slot set and its order of first insertions agree by
induction, and every membership test used the flag before any
possible inspection of cold payload.

## 4. Tip replies and resumed search

For this comparison use a common clear seek with the same
descriptors, public data and cache inputs as in
ReaderPhysicalTraversal. At subsequent boundaries keep the
following projections of its relation. Retain both PCs, stack
and counters, the compared descriptor and directory data, the
row words used by Book.tag and Book.agree, twin and pointer
fields, membership of both links of each kept menu row and
the high bytes. Replace the cache component by §1 with its
two stored equations. Retain the list of first insertions and
the common order of comparisons, including the index selected
on each hit. No equality of mark words at +24 is asserted.
Take the left path as a reference, including its actual tip
indices. Only the control and selected indices are wanted, so
there is no need for the time component of AcrossBudget.

Induct as in ReaderPhysicalTraversal on the same decreasing
boundary value. Its initial data are the clear flags and empty
rows. Here are all uses of cache information in the induction.

* The two tip side tests address actual half slots by halfSlot.
  Their second indices are at least 20. After §3 use root twice
  on these slots, identifying Cached.query by the position and
  the two load triples. The public equality thus gives equal
  answers. Run root separately, and rewrite the four selector
  equations and common arguments as in ReaderPhysicalPublic.
  Move the relation through the two keeps by §1. This gives
  equal replies and the same two slot pointers.
* At append use sameSearch on the prior rows with that reply.
  The two plans agree including the found index. On old rows
  prior preserves each earlier link and its target membership
  persists by inclusion. The new address is the common base
  plus 32 times the old count. Use the common reply for the
  two root fields and label, the plan for twin and the two
  slot pointers for its links. The pass word and old x7 agree,
  so the resume index is common in both plan cases.
* Every frame outside a cache call preserves Hot and the live
  words, hence §1 and its stored equations. In particular the
  empty moves, link writes in the directory and offer frames
  are outside live menu payload. Use Keep.offer at every live
  singleton on return. No frame reads the equality of two
  quarter loads to establish any of these preservations.

For clarity, the recurrence on the remaining data is as follows.
The same count and limit decide full and the common root exception.
A full miss gives the two retry cuts. At idle descend with the
same n, source and pushed frame. At pause restore n,k and the
partner at offset 28. A completed tip increments only its own
count and pops to the supplied parent with the same child.
At a fresh scan start at zero. At a paused scan start at k.
At each remaining index both comparisons of Lazy.equal have
the same truth by the source and peer tag equations. Induction
on the remaining count gives the same first success or exhaustion.
In particular duplicate tags do not authorize choosing different
matches. Exhaustion returns to seek with zero cursor. Success
at k+r saves k+r+1 on both sides and continues to a join.

At a deep join the common pointers, header and children give
one public request. The two responses give the same new row
and the same increment. At an indexed join the same calculation
gives one childTag key. The terminal link and ordered list at
that key are common. The bound 256 test either fails on both
or appends the common new address to both lists, updates the end
to that address plus 28 and leaves other keys untouched. Commit
the count only after this success. Pop to the root with the
same supplying tag and start its cursor at zero.

Induct on the remaining bucket list. Empty restores seek with
no increment. At a head the two scans advance to its +28
link, and the common source, side bit and twins yield the same
two stations. Use the offer comparison of ReaderPhysicalPublic
with the public equality hypothesis, retaining just the status,
the two continuation indices and the common record address.
On resume reload the tail. On retry stop on both sides. On
accept retain this head and the two matched pointers. This
proves equality of the *first* return, including when a later
head might also be acceptable. All recursive boundary decreases
are the same ones as in ReaderPhysicalTraversal, since the
counts, frame tags, cursor positions and remaining lists are
identical and no decrease uses a quarter root value.

Follow the chosen pointers back through the paired links.
At a tip use the two equal half slot indices. At each half
use Meta.2 for its two equal child indices. This recovers
selected ancestry and, from the common insertion log, every
present rank. The two snapshots may have different mark
payloads. The proof establishes a control comparison between
the two indexed realizations. Use the one-hash physical
certificate independently within each realization whenever a
full Payload or PairedHit is required.

## 5. Box application

To prescribe only on an existing trace, expose the ordered list
of first visits and the selected indices of its first successful
return. Keep public replies and all half endpoints fixed. At a
different allowed assignment install the full replies of §2 at
the recomputed packet addresses in this list. Packet separation
makes the prescription single valued. During the induction
the next left request fixes the right visit index before its
reply is read. Therefore each needed prescription is already
in that list. The terminal comparison proves equality of the
entire list and the same selected indices. Applying the argument
in reverse proves both inclusions of the trace conditions.
This avoids conditioning an independent right sample on an
extra successful run. It also supplies the visit and ancestry
hypotheses in ReaderVisibleGrants2752 §4 at a fixed reference.
Transport of these hypotheses to the chosen supported reading
uses the single-realization comparison in ReaderPhysicalAssembly
on each side. In particular no common-vector comparison is
applied across the two changed assignments.
