# Produced heads at 5.7.4

Conditional pass for NonceHeadAssembly2752 at
6cec775eaaf29222c833b9066dd5fdbd0b0d7619 on bramcohen/astra-w22-nonce.
This checks the final composition given the component comparisons
and tracedOf. It does not certify the existence of the physical inputs
or infer HeadAgreement on arbitrary receipts.

The five ranges are precisely the disjuncts of ReaderFieldsAgreement2752
savedSlot. The order in SignHeadValues is ht0, ht1, ht2, top.
Apply four twice, once to nonce and once to leaf. In the leaf case
map each equality by the function taking the quotient by newCT at
that same index as in ReaderFieldsRetained2752. No division lemma
and no equality of the entire prior records is needed. The two side
values, bank and ring complete the non-sibling fields. The remaining
salt and root projections of Reads.Agree are already supplied by
Shared.reads in Uniform2752NonceReturnFields.

For siblings there is a shorter version of the proposed transport.
Split PathWire.cover at the left key and index directly, as in
SignOwnerPathInputs source_at. Transport just the bound and slot
equation along Shared.place to the right key. For each disjunct
instantiate the Source constructor twice with that index, the
respective concrete node and reflexivity. In the lower disjunct
retain the layer as well as the offset. Applying each retained
source equation leaves comparison of the two node values, supplied
by the three stated component results. This version avoids dependent
rewriting of either earlier record and avoids both source_eq invocations.

In the proof of bytesOfHeads in Uniform2752NonceReturnBytes, replace
the two receiptOf eliminations by triples from tracedOf. The ticket
rewrites affect At only. After constructing shared the last application
is exactly

~~~lean
exact common.sameBytes
  (ok w v a b m n z y left k right h q eq other l r al br tl tr common)
  al.bytes br.bytes
~~~

Here tl and tr are the two trace proofs and ok is ProducedAgreement.
Use a variant of returnsOfShots taking this predicate instead of
HeadAgreement. The first projection through transfersOfShots has no
fields argument and is unchanged. This avoids strengthening a result
about produced heads to one about arbitrary witnesses.
