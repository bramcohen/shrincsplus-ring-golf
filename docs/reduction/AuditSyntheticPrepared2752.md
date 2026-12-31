# From the strengthened reset to the first successful exit

Conditional pass for ReaderSyntheticPrepared2752 at 6667580c2
on bramcohen/astra-w21-measure. This supplies the previously open
physical traversal in [FocusedOrders](FocusedOrders2752.md).
Use the stronger reset throughout the decision. The result is
pointwise in the focused hash satisfying the port equations.

## Two different states in the premises

Let S be the metadata source and b the isolated seek. For p and
a word-sized target choose both before the draw. The strengthened
S stores the four digits at 4328, 4336, 4344, 4352 and the
owner row at 4368. The latter address is disjoint from 4376.
The two additional saved words at 0x1900 and 0x1908 meet neither
the target at 0x18f0 nor the cleared counter at 0x18f8.
Recompute RingMeta.item from this S. Changing S after computing
the records would require an extra proof of equality.

The following checks establish the extra fields.

* countMemory, the first projection of allCounts, uses exactly
  the HalfDecode.ptr indices k ≤ 11, j ≤ 435. The largest
  address 0x28200 + 11·8192 + 435·8 = 0x3ef98 lies below
  0x40000. Transfer this projection to S. For FieldsAt use
  the position identity and the four indicated digits.
* The pc, stack, height, parameters and path table give the
  first five fields of Primed. For its slots, SavedSlots uses
  the two pointers, owner row, Stored and ZeroPads. Slot 0
  starts at 0x70d80 and the last pad is 0x70d90+24·35.
  They are all zero by construction. Hence stored_zero applies
  in particular to the required prefix below ownerStart. The
  omitted interval ends exactly at the start of slot 0.
  SaltWords at salt zero requires precisely three zeros at
  0x70000, 0x70008, 0x70010. None of these equations requires
  that a zero digest select p.
* At b the installation and Choices come from the same dispatch
  as in [FocusedStart](FocusedStart2752.md). For RingFields the
  index 1 and indices 4 through 47 have their last limb at
  most 0x70000+24·47+16 = 0x70478. OwnerInputs in KeptCopy
  covers this entire region. The three zero limbs in u give
  value zero, strictly below each of the stated capacities.

Thus primedContext takes Primed at S, SearchStart from S to b,
and RingFields at b. It produces Context at b. The table and
FieldsAt supplied to normPrepared are at S. No transfer of
unrelated words from an actual signing invocation is involved.

## Using the prepared execution

Fix the zero loaded model M. Take the focused port equations,
apply focused_rows and move Good and absence of overflow to the
auxiliary answer as in [FocusedStart](FocusedStart2752.md).
Use both side equations on that answer. The order is unchanged.
Keep the actual g for all machine prefixes and for answer.

In SignLogCapChildNormPrepared2752 the variable origin occurs
in the prefix and the resulting Prepared. It is independent of
the source of SearchStart. Set origin to b and the prefix
length to zero. Reflexivity gives the prefix and normReserve
applies since 0 ≤ 33688580. DebitReadback.credit at the retained
installation gives slots b = 1150000. Together with the
constructed Context this instantiates normPrepared, including
the ownerSteps traversal and its initial state. The directional
use of the equality of orders is to transport the resulting
Prepared back to the original draw.

Write xs for that order. The precise consequence at b is

    lost (strictHit c) (matchOffer c) (response p g) xs 14 = false
      → first zeroExit g b.

Indeed, Prepared supplies an intermediate s with invariant I,
a prefix from b, pad s = 0 and xs.length ≤ slots s. Substitution
in Wins replaces 14 − pad s by 14. At index zero the answer
and response use the same packet. Apply Ordered.run with the
invariant, pad bound, size and this Wins. Compose the two
prefixes. From Typed at the endpoint t take the height and
OwnerCodec.Returned. Its pc gives the witness for TreeExit
and ok gives x10 = 1. Apply the reverse implication of at_return
on the composed prefix. The order budget in Prepared also bounds
this run since its extra 84845 is nonnegative.

This uses the ordered proof at one reset. The comparison to a
physical visit uses the original projections of that same reset.
Neither equality of writer outputs across resets nor equality
of the two initial machine states is a consequence.
