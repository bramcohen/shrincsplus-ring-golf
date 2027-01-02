# Removing the tuple length fields (6.2.2.13)

For finite dates I and labels A, let E i ⊆ A have size at most n.
Write P i = (Fin (E i).card ≃ ↥(E i)). Encode p : ∀ i, P i as x p
by recording the exact length at i and forgetting label membership.
For any rational observation H on I → InjTuple n A,

    ∑ x, (∏ i, orderMass (E i) (x i)) * H x =
      (∑ p, H (x p)) / ∏ i, ((E i).card)!.

The encoding is injective pointwise. A tuple of nonzero weight
has nonzero weight at every date. At each date substitute the
required length and lift its labels to E i using membership.
The resulting injection is a bijection by equal finite sizes.
Choose the inverses to the encoding independently and use
function extensionality to recover the original tuple. Restrict
the sum to this image. On the image the length and membership
tests pass and the product of reciprocal factorials is constant.
This works for empty dates and for observations depending on
all labels jointly. In particular the denominators at four dates
are exactly the cardinality of the input order family in
JointInterleave.
