# Occupied slots across a root sweep

This refines “Root cut and continuation” in SignLogCapChildInsert2752.md
and uses the input repair in SignLogCapMenuRebase2752.md. The claim is
conditional on the successful physical lists and a returning sweep. It
does not infer a successful list, a positive debit, or a return from the
installation. On an early exit there is no successor obligation.

## The invariant at seek

Write L for the installed layout, c for the current occupancy vector,
U(c) for L.used c, and P for L.occupiedSpace. In particular U(c) is a set
of **record starts**. Keep Running, Inputs, and the two equalities

    c(2) = (k+1)/2,    c(3) = k/2

with integer division. Retain the physical lists and their index function
across every rebase. The entry state used to interpret the menu may
change. Keep Point separately as in the sweep interface.

For side i = 2 or 3 retain the actual Planted P witness at L.limit i
for the prefix of length c(i), with pointer lists ps and terminals ends.
Add the following property of those very same lists, for every bucket r.

    x in ps(r) implies x.toNat = L.slot i n for some n < c(i).

Keep the cross-bank inequality of all terminals. Neither exact order
nor uniqueness needs to be proved a second time here. The directory
already carries the chain and its ordered labels. Initially the lists
are empty by Ready.clearBanks, Layout.planted and Layout.heads_apart.
This invariant is stronger than an existential TwoBanks P without the
slot witnesses. It also avoids a monotonicity assumption about LinkCell.
A gap disjoint from a smaller pool need not be disjoint from a larger
one. Keep the link cells relative to P throughout.

For either side, turn the slot equality into a word equality by applying
64-bit ofNat to both sides. Filled then gives Held U(c) at the pointed
slot, including live leaves. The depth is remaining h i = H−1, equal
to top(owner(profile p)) by routeHeight and H ≥ 4. The label is the
one at index n by Successful.atIndex. This argument also recovers
allocation of the entire subtree in U(c) without inspecting the chains.

## Transport to the ordered pair

Let the requested side be i, the other side r, j = c(i). The root draw
and RootHit give Progress to a state s with vector d. The equality for i
is explicit and r < 2i, r ≠ i gives d(r) = c(r). Thus the same slot
witnesses work for both banks. HeapKeep.bank covers every aligned head
word since the two 512-byte arrays end before L.base 4. HeapKeep.records
covers offsets 0, 8, 16 and 24 of every old pointed slot. Use the first
two for Record, and offset 24 for the pointer at offset 28. Apply
preserveChain and induction on the label relation. The frame pointers
at offset 8 follow from the new Placed.limits. Rebuild Forest directly
from Filled d and the slot witnesses as above, widening allocation to P
only for Planted. Retain allocation in U(d) for the cut. This proof
allows the walk to fill formerly empty menu cells.

## Insert with the bumped pool

Put D = bump d i and z = TopHash.slot s. The live index gives j < 12250.
The table gives z.toNat = L.slot i j. Consequently z belongs to U(D),
z is outside U(d), and U(d) is contained in U(D), itself contained in P.
Instantiate rootExtension with old pool U(d) and **result pool U(D)**.
It gives Held U(D) at z, both register and memory encodings, the stored
tag and zero next link, and OccupiedFrame U(d) through the pair stores.
For the insertion interface widen only its area field to P using
Allocated.weaken. Keep the original Held U(D) proof.

At the pending state t extend Filled immediately, before the link write.
PairMemory gives ExtensionMemory since addresses at least 0x100000 are
outside the hash buffer. OccupiedFrame, cache and frozen inputs discharge
the old slots of Filled.extend. For the fresh SlotData use the saved
Held, the Insertion record and x8 = z. Convert the pointer at z+24
to TopSeek.label by alignment. The tag is the full label modulo 128
because 128 divides 2^120, and parentMod is 128 at either root child.
Use Successful.atIndex for the label and the depth equality above.
Thus Filled D holds at t although END has yet to advance. No seek or
recursive call is made at this intermediate state.

## The append and the return

Transport both Planted witnesses to t by PairMemory.bank using the
old allocation in U(d), and use its terminal exclusions for the new
link. Follow Insertion.readyArrival through Planted.append. Keep its
two individual outputs in scope when applying TwoBanks.readyArrival.
The selected lists are exactly added ps (rowTag 0 y) z, the opposite
lists are unchanged. Membership in the appended singleton has witness
n = j < D(i). Old witnesses persist by d ≤ D. The new selected terminal
is z+28 and the other terminals persist, so cross-bank separation follows
from the opposite terminal exclusions. In the return continuation apply
Planted.move to each retained output with Boundary and Fixed. This way
one need never recover pointer identities from a new existential witness.
The appended label list is the prescribed next prefix by NewEntry.append.

For Filled D on the returning state w restrict the tree frame from
Inserted.treeFrame followed by Fixed.framePool to U(D) using U(D) ⊆ P.
This transports Held by frameHeld, including LiveLeaves, and Record by
its two payload equalities. Treat the tag separately. Let e be the
terminal written by Inserted and x any slot in U(D). If e ≠ x+28,
Pool.tag and Inserted.newTag preserve the tag. If e = x+28, the
aligned address is x+24 and setWord32 changes the high half only.
Extracting the low 32 bits still gives the old tag. The END update is
below 0x104000, and Fixed preserves the aligned slot word thereafter.
In particular, equality of the entire word at x+24 would be false in
the second case. These arguments apply to all depths and do not require
an assumption that the selected chain was empty.

Use afterKeep for the remaining frame words. The exceptions are the
root STEP/CUR word, handled by Boundary, and the selected child's
START/END word. The END write at frame+4 leaves START in the low half,
and afterEnd gives END = z+32. Thus Placed is extended at exactly i.
The child cursors in RootHit.waiting already describe D. They are
unchanged, as are moduli and headers, so Waiting and Static still hold.
The root is excluded from Waiting. The parity flip gives the two count
equalities at k+1 and the new side selection. Use afterReady and rebase
the old entry at 0x18f8. The position, degree, table, packet sources,
height and selector bytes used by successful lists are unchanged.
Selector addresses are in the high table since each valid index is below
its tip capacity. The rebased Inputs and Running therefore use the same
lists and labels. The return preserves the spent cursor terms, and the
bump adds 800 for this inner slot and no deep twin term. Charge the
existing draw, walk and insertion bounds once, with the sweep reserve
as in the original cut argument.

## Check and proof cost

The companion script checks the half-word cases with independent payload
and link values, both parities, alternating empty and nonempty chains and
the three heights. It is a regression check. The proof above uses
arbitrary buckets and slot indices. Transcribe in small lemmas for slot
membership, the two half-word projections, Filled on the cut and return,
and the two retained Planted witnesses. Reuse the existing execution
lemmas. No enumeration of states, heads or full layouts is needed in Lean.
