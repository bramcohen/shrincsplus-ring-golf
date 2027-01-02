# RL-12. Select the seed and salt before freezing the reader record

A fixed policy would need the posterior comparison for every seed
realized at a full slot, as in ReaderSnapshotPosterior2752. The exact
flat seed/salt marginal lets the measured construction instead work at
a fixed pair of words. This uses the installed splitSlots rather than
a new draw law.

Fix a raw table b and a table x. Write dk for the installed decoder,
N for its slot count, and m for the common size of each seed/salt
fiber. Marginal.slots identifies Fin N with (SeedWords × SaltWords)
× Fin m on this exact table. Because this is an equivalence of finite
sets, it sends uniform slots to independent uniform seed, salt and
rank coordinates. The same description works at a second table y,
with the rank equivalence for that table. It does not assert that the
two rank equivalences put the payloads in the same order.

Now fix a seed/salt pair p. Assume equal kernel weight only for the
payloads realized at old slots whose label is p. For an old slot in
this fiber, use DecodedKernel.fiberEquiv at its decoded payload. The
new slot has the same payload, so it belongs to the new fiber of p.
Two old slots with the same image have equal payloads. The fiber
equivalence at that one payload is injective, with proof irrelevance
identifying the equality witnesses used by the two applications.
Hence the map on the p-fiber is injective. The two p-fibers each have
cardinality m by Marginal.fibre_card; the map is bijective. Conjugate
by Marginal.rank on the old and new tables to obtain a permutation
of Fin m. This gives exact uniform rank transport at the fixed words.

For the installed kernel, equal weights on this fiber require the
paid decision equality only for the fixed seed. The cleaned carry
and observed message comparisons are unchanged. They can be
established before the rank is decoded. In particular the paid
placement proof need not reserve the union of footprints of all
seed words.

The present Factory stores a single Policy before its private coin.
Using this argument in one combined factory requires either a
policy selected by the already sampled seed, or a finite mixture
of the separate factories for each pair. In either formulation the
paid failure function used on the measured projection must still
be the same paidBase when comparing with the installed law.
The exact per-seed footprint cover, message agreement and the
measured-to-installed grid coupling remain open. Keeping every
coordinate by setting Policy.extra to true would make all sends
empty; it would not supply the genuine placed free-word relation.
