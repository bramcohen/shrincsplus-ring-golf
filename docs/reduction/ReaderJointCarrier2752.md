# One synthetic state for the two owner-start predicates

This note transcribes the joint-start construction of ReaderOwnerExit2752
in PR #679. It is the owner-carrier input to the R.13.2.2 winner test.

## Boot and dispatch evidence

Construct a counted fixed boot with the statement

    ∀ input, ∃ v, FixedBoot input v ∧ LogCap.HasCounts v.

Run Counts.run exactly as fixedBoot at PC 4332, using initialZero
on [0x10000, 0x40000). Its Done.pc gives the entry to Narrow.run
at PC 4372. At the output v, allCounts.from_rows takes those two
Done records and a reflexive memory frame. The width-54 table
for FixedBoot follows from row.tables using the two counted DP
witnesses, then HalfDecode.from_counts. An address at least
0x40000 is at least 163440, so Narrow.Done.frame followed by the
Counts.Done.frame preserves the original high memory.

Refine seekInstalled by keeping FreshCounters and the installed
join headers for its own result. Use the dispatchInstalled call
already present in that proof. The full run from its selection
state has length and charge height.total + 390. With that run
and the selection state's PC, stack and depth fields,
Counters.dispatchFacts gives the count and headers. Obtain the
zero pad from Counters.dispatchPad on the same Dispatched
record. Project out these extra conclusions for existing callers
of seekInstalled.

Likewise refine Synthetic.seek with the counters, headers and
the zero label words on [0x44000, 0x48000). Apply KeptCopy.labels
on the same dispatch, then wipeZero for the state wipe x, to
obtain the latter field. The existing InstalledCut and
SearchStart are still supplied by that same dispatch.

## Form both predicates from that one dispatch

Choose v from fixedBootWithCounts. Choose the dummy digest for p,
then use this v and digest for FixedBoot.clear at salt zero and
target c.val. Its strengthened Synthetic.seek returns b and all
the fields from the preceding section. The start state S is
(ownerStart v 0 digest p c.val).setPC 0x69cc.

For each CountCell its address lies in [0x10000, 0x40000).
Use the same frame argument as normTable for S versus v:
the installation's three writes and the pay state's six writes
are below the interval, and attached_frame' excludes the
remaining explicit write addresses. Use allCounts.preserve.
Then use SearchStart.storage on that interval, exactly as in
NonceIsolatedStart, and allCounts.preserve again to obtain the
all-counts property of b.

The existing jointIsolatedStart proof now yields PostSeek from
these same inputs. For LocalSeek, the start, target and count
fields are supplied already. The normalized FieldsAt.digitAt
at Fin 4 index 0 gives S at address 4328 as the machine word for
p.1.val. SearchStart.ready.fields transfers it to b and the
leaf bound shows that conversion to the natural number is
exact. The position field is Keys.pos p, which equals
Packets.pos p by expanding their radix sums. For the zero
labels use the same three-lane proof as localStart, with the
retained zero range from the strengthened seek. This completes
both predicates for exactly b.

Choose focusedEntry from this joint existence statement and
project its two specifications. In the ordered cache take
this focusedEntry at a carry below newCT 0, and the old
ownerStartAt at other Fin (2^64) carries. The below-bound arm
has LocalSeek from the joint specification and High from
PostSeek. The other arm uses ownerStartAt_spec. Use the same
function in withCarry, PointOffers and the two congruence
proofs. This preserves equality of starts at equal carries.
The old independent owner's word-5120 conclusion is not used
by any of these consumers, so the new function only claims
LocalSeek and High.
