# From placed tables to the installed marginal at 2,752

## Approach

In [ReaderMixture §2](ReaderMixture2752.md) the normalized draw and
the physical table share random choices. Their free cells can have
different addresses. Keep a common completion index, but compare the
two readouts only after averaging. For the exchange, retain the entire
installed sample, including the key, raw table and coins.

## Estimate

The transfer is exact. For each fixed pair of key halves, let the
exterior be uniform on I and the completion at i uniform on L(i).
A completion c at i has weight

    1 / (|I| |L(i)|).

Adding a uniform q-word tape multiplies this by 1 / |Tape q|. An
equivalence of completion indices for each tape value preserves the
weight. In particular the larger completion fibres do not receive a
larger share of the exterior.

## Proof

Write b for the normalized base draw, p for its target law and F for
installation at the fixed key. On a placed table T, restoring an
arbitrary word at each coefficient request and then installing again
recovers T on the finite domain. At a request this follows from the
genuine-address condition and the corresponding raw entry. Everywhere
else installation leaves T unchanged.

Let z be the physical installed sample before the exchange. If the
restored base also has law p, applying a test function after F proves
the required equality of averages. A weaker sufficient condition is

    Pr[F(p) = t] = sum over i,c of [z(i,c) = t] / (|I| |L(i)|)

for each installed sample t, where F(p) denotes the image draw. This
allows arbitrary choices of restored words. Indeed, the normalized
base law gives the same equality for F(b). Sum both sides against an
arbitrary rational test on the union of the two finite images. This
works even if the ambient coin type is infinite.

Now average over the common tape. At an inactive pair the installed
sample is unchanged. At an active pair use the joint exchange on the
dependent sum of placements and free assignments, fixing the four
initial words and summing over the suffix. This preserves the mean of
every test on z. Transitivity gives the required destination law for
the normalized source. No conditioning on the normalized table enters
the exchange.

The two input calculations still have to establish the normalized
base law and the physical installed probabilities. Equality of the two
readouts at a particular exterior is unnecessary.
