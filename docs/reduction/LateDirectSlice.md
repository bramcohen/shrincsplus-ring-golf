# Summing a stored range of rate digits

## Approach

In each of the four output lanes replace the full sum against a
rate row by a sum over the contiguous stored interval. Read the
head once. Force the indices and the rate digit before evaluating
the continuation.

## Estimate

A row with start a, length c and test limit N uses
`min c (N-a)` terms in place of N. An absent row has zero
length. Exercise all 32 possible starts and lengths against all
limits up to 29.

## Proof

Induct on N. At zero both sums are empty. At the successor,
if N belongs to the interval then the shortened length grows by
one. Its new index is N-a and the continuation receives N.
Otherwise the shortened length stays fixed and the original
summand is zero. Sum this equality over both outputs and both
tags. No assumption on the contents of the bank is needed.
