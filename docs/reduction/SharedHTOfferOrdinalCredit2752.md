# Recover the native root offer ordinal from the credit

The native offer tape records the root-hit state for each offer.
At the start of a round let the remaining physical credit be
(B). Ordinary seek steps preserve the credit, so the first
root-hit state has credit (B). If the callback resumes, the
credit at the next seek is exactly (B-1):
`RootAction.resumeAt` gives the one-unit debit, and
`SearchSpan.transfer.slots_eq` identifies the pre-callback
credit with the round-entry credit.

Induct on the actual round recursion. An empty tape satisfies
the statement vacuously. In a final-offer tape the sole offer
has index zero and credit (B). In the resumed case, the first
offer has index zero. If the tail's offer at index (k) has
credit (b), the induction gives (b+k=B-1). Its index in the
full tape is (k+1), so (b+(k+1)=B). In particular, every
issued root offer has ordinal equal to the original credit minus
the credit at its hit state. No inequality about the priced offer
cap enters this inference.

The exact installed initial credit is part of the lower builder's
ready witness. Use that equality to express the result on the
whole lower tape with `Offers.credit l` as the origin. `RootAction.same.word32` preserves the
counter from the root hit to the callback entry. Inside the
callback, however, `Called.debit` shows that the debit happens
**before** the ECALL, during the 22-instruction setup. The
subsequent 17-instruction packet packing only writes its input
buffer and keeps the counter at address `0xb2010`. Therefore
the actual ECALL sees one less than the credit at the root hit.
If it sees (b), the offer ordinal is (B-(b+1)). The
callback-entry and ECALL formulas differ by this one debit.

The counter identifies the physical offer ordinal. Connecting
that ordinal to the priced root-key list still uses the common
prefix theorem. An ordinal beyond the priced width is classified by
the existing priced-miss condition, rather than assigned an
out-of-range priced site.
