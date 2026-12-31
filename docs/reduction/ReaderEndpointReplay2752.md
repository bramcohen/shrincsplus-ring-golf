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
