# Audit of the strengthened reset and ordered success

Conditional pass for ReaderSyntheticPrepared2752 at 6667580c2
including the change from c260fe09c to ChoiceKeep.dispatchAbove.
Use this route in place of the individual traversal premises of
FocusedOrders2752. The conditions are the joint construction
of ReaderNormalizedStart2752 §1, the focused port equations,
Good, no overflow and a win on the actual order. In particular
this does not upgrade an arbitrary isolatedStart witness.

## Register and memory audit

There are four distinct digit words, ending at 4352. The
remaining new writes at 4368, 0x1900 and 0x1908 are distinct
from them and from height, target, degree and metadata writes.
Recompute RingMeta.item against the strengthened source. No
assumption equating the resulting metadata to a different
reset is needed. Use a = 0 and sa = 0 in Primed. Its fields
do not include pick. In particular the row at 4368 is ownerRow
of this a, whereas the profile and the destination correspond
to p. These are separate fields of SavedSlots. PathWire.stored_zero
uses a zero pair for each earlier slot. The entire 36-slot range
including pads is [0x70d80,0x710e0), adjacent to the interval
of Omitted. The three salt limbs are disjoint from both.

For the table extract HasCounts on the count state at the first
projection of allCounts. SignHalfTable2752.countMemory evaluates
the projected memory at the same HalfDecode.ptr as Table.
Its largest required address is 0x28200 + 11*8192 + 435*8
= 0x3ef98, so the copy suffices. OfferWire.FieldsAt holds on
the source, including all four digits. It need not be derived
from OfferAt alone.

At a1238fcfea ChoiceKeep.dispatchAbove gives Steps, Dispatched,
Installation and Above at one endpoint. The last covers the
whole choice area, including [0x800000,0x800200) which Beyond
alone would omit. KeptCopy.inputs uses OwnerInputs from
SignSaltMenus and its interval [0x70000,0x80000) covers every
limb needed by RingFields. The i = 1 capacity follows by
the second entry of Wire2752Sig.layout. For 4 ≤ i < 48 set
j.val = i−2 in SignOwnerRanges.mark_capacity. Thus zero works
at every required index. Use primedContext exactly once at b.

## Ordered endpoint

In SignLogCapChildNormPrepared2752.normPrepared the parameter
origin occurs only in the prefix premise and Prepared conclusion.
Use b for origin, S for s and b for t. Prefix.refl and
normReserve with n = 0 supply the last two premises.
DebitReadback.credit inst is equality to 1150000, so its ge
has the right direction. Use the same extended assignment from
ReaderFocusedExtension2752 throughout the row and model
arguments, and rewrite order by the two evaluation equalities.

Prepared in SignLogCapOwnerHeap2752 hides a second initial state
s' and prefix length. Do not assume s' = b. Transport the win
to s' by its pad equality and the definition of Wins. The
answers in SignLogCapOfferModels2752 and SignLogInstalledOwner2752
reduce to the same packet on every index. Compose the hidden
prefix with the one from Ordered.run. Typed in SignLogOwnerReturn2752
provides OwnerCodec.Returned after the existential arguments.
The first two projections in SignOwnerCodec give the resume
address and register one, exactly the right alternative of
TreeExit. Apply at_return on the composed prefix starting at b.
This establishes the desired winning first exit without using
Ordered.loss or requiring ownerStart as the origin. Keep this
same strengthened reset in the comparison to the real invocation.
