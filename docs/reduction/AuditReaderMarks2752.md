# Audit of the upper saved mark comparison

Reviewed W22 NonceUpperMarks2752 at 7b31a5b3871449785527fce6df81f6c2eedfce33.
The comparison passes on paper conditional on the retained bank
and the strengthened forward builder computation. These are
producer refinements. The weaker projected outputs alone would
not suffice.

* In pairedTurn, retain the two Completed and Back proofs under
  the successful tag. Reconstruct the query equality qu at the
  callback starts from rootPair's outer equation and the two
  RootAction.same proofs. Congruence under the single comparison
  hash identifies the answers. In the recursive case append
  leaves both final states unchanged. TwinAnswer has no hash
  parameter, so the physical replay and hit_unique substitutions
  preserve it. Attached.same_digit gives every required digit.
* Keep the actual ScanKept witness at the live scan. In
  dispatch_banked the none case has the frame from route, and
  the duplicate case the advanced frame after the history check.
  These are precisely the branches requiring a new scan proof.
  On failure retain the BankFrom for the same x.old and compose
  its Kept part with the earlier one before reentry. No claim of
  bank equality can be obtained by projecting TopBank alone.
* For ht2 use the pre-triples array equality of NonceFullPass.
  HT3Coeff.leaf_eq consumes the first getD at the common leaf
  below 412. The other two getD select chain and round.
  LeafMark.index is 945*leaf + (43*i−1) + k, with natural
  subtraction giving offset zero at i = 0. The last term
  k = width i−1−digit is below width since the latter is 42
  or 43. HT3Disclose.Stored fixes the full 32-bit word at the
  high address. This is exactly the width in selectedWords.
* At ht1 use .two with base 0x820000, width 54 and count 21.
  At ht0 use .one with base 0x810000, width 43 and count 22.
  The multiplier of the linear mark index is 24. The extreme
  values j = 0 and j = rounds are both needed. The save of
  the current live node handles the former and the final effect
  handles the latter. Retain the common forward node in the
  induction so MarkRead.move keeps it through the buffer and
  callback frames. FoldRound.Represents.parts gives equal full
  64-bit words at 0,8,16 for this fixed node. No converse
  inference from a common final endpoint is used.
* selectedWords takes the left source address on both sides.
  selected_record itself uses same_digit to compare these to
  the right addresses. Use the two fixedMark equations at the
  actual retained priors, then congruence under OwnerCodec.bytes.
  The intervals [69,91), [91,112), [112,134) have sizes
  22,21,22 as required. This does not cover any owner slot.
