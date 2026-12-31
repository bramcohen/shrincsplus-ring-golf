# Audit of the isolated Prepared witness

Conditional pass for ReaderSyntheticPrepared2752 at c260fe09c
using a1238fcfea for the Cap files, 113930c70 for A5 and
ReaderFocusedExtension at 5073babdc. The theorem normPrepared
itself is in SignLogCapChildNormPrepared2752. Use one strengthened
choice of the reset throughout, selected before drawing any answers.

## Same states for the extra fields

In the reset S the highest digit word starts at 4352, strictly
before the index at 4368 and the height at 4376. The saved path
words at 6400 and 6408 follow the target at 6384 and do not
meet the metadata ending at 5552. Recompute the metadata from
this S. FieldsAt needs position and the four digit writes.
Primed requires PC, stack, height, parameters, PathData.Table,
Buffers and SaltWords. In SavedSlots use key at 0x1900, path at
0x1908 and index at 4368 in constructor order. The first path
slot starts at 0x70d80, exactly the exclusive end of the omitted
interval. Both path words and the pad are zero since even the
last pad at 0x70000 + 24*179 + 16 lies below the high copy.
The salt words lie below the omitted interval and are also zero.
At the largest count pointer the offset is
8192*11 + 8*435, so even the last word fits the count copy.
Only Primed on S enters primedContext. It imposes no digest
preimage requirement.

For installation use ChoiceKeep.dispatchAbove as in FocusedStart
at b9515d419, inside seekHeaders at the actual AtSelect witness.
The steps have the same length and Dispatched the same endpoints
as the original call. Therefore retain ExtraFrame and KeptCopy
from extraInstalled and installed for this very b. In particular
ExtraFrame's third disjunct includes the bank base itself.
The last limb starts at 0x806a48. All these words vanish in u,
so Choices follows. A Beyond hypothesis alone would leave a gap.
At the largest ring index the last limb starts at 0x70478.
The third disjunct of OwnerInputs covers this whole region,
so KeptCopy.inputs transfers three zero words. Capacity is
positive at index one and mark_capacity applies at i−2 for
every 4 ≤ i < 48. This supplies RingFields at b.

## Applying the ordered proof

Use the extension y from focused_rows in both RowModel and
normPrepared. Equality of both evaluated physical lists gives
equality of rawPhys and hence of rootOf and the overflow test.
Transport Good and no overflow to y and rewrite the order in
the goal. Use the two side equations at y. The carrier and
model remain fixed throughout. DebitReadback.credit gives
exactly 1150000, whose reverse inequality supplies the slots
premise. Use primedContext on S,b. In normPrepared the origin
variable is independent of S, so origin b, length zero and
Prefix.refl satisfy the prefix field with normReserve at zero.

For the resulting Prepared tuple retain the prefix to s.
At pad zero, Wins uses 14, and the response at index zero is
the assumed answer on the ordered list. Apply Ordered.run at
s and compose the two prefixes. The Returned component of
Typed supplies both the exit PC and successful register at the
same endpoint. Apply the reverse implication of at_return.
No comparison of different resets or equality of completed
signatures is used. The construction still requires the cited
port read equations and the successful order hypothesis. Its
conclusion is the focused first exit on this reset.
