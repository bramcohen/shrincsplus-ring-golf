# Terminal tests for the chronological schedule

The installed reader uses Answer = Fin (2^256), whereas the two
existing terminal bounds in ReaderResidual2752 count BitVec 256.
For P : BitVec 256 → Prop take the image of the filtered universe
under BitVec.toFin. At BitVec.toFin w membership is equivalent to
P w by applying BitVec.ofFin to the equality from mem_image. The
cardinality cannot increase under image.

At a present double terminal with specified (l,r), use
w.toNat % 2^119 = l and ((w.toNat / 2^128) % 2^64) % 131 = r.
At a present triple terminal with specified residue r, use
w.toNat % (2^128 / 5) = r. Use the empty target for an absent
query or missing specification. Apply card_target2_le and
card_target3_le and commute the factors. The empty case follows
from the same bound at zero with nonnegative cardinality.

For the service schedule, at any first free read with specified
address use installedAnswer to identify the response in the
terminal test with the destination hash, then apply the membership
equivalence. Thus there is no extra assumption of uniformity on a
conditioned destination table.
