# Keep scratch requests in the exchange and project the priced marginal

A double-tip leaf makes a first request whose answer is part of the second
packet. The first answer must be available to the causal replay even
though the priced tree residue uses the second answer. Give first-tip
scratch requests their own site indices. The full site set is the disjoint
sum of priced tree and offer sites, and scratch sites. A chronological
physical replay can read either summand and can use either kind of answer
to select later requests.

The existing ordinal exchange is a permutation of the full finite answer
space, so the output array on the disjoint sum is uniformly distributed.
Restriction to the priced summand has the original uniform law. Indeed an
array on a sum is equivalent to the pair of arrays on the two summands,
and averaging a function of the first array over the second leaves its
expectation unchanged. There is no need to assume the chronology is
independent of the scratch answers.

Apply the pointwise physical cost bound after the full exchange, projecting
the resulting array to the priced tree and offer sites before evaluating
`WShape` and `tries`. Transfer the expectation using the full permutation,
then use its uniform priced marginal. The numerical argument and constants
from the original HT estimate apply to that marginal. Scratch requests
remain charged in the physical tape and in the leaf weight; only their
answer coordinates disappear from the priced expectation. The argument
requires the distinct site and physical query conditions on the actual
prefix being exchanged, including scratch sites.
