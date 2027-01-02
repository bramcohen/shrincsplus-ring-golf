# Retain a phase guard in the metered search

The existing metered induction joins a priced physical segment
to a typed stop and records the remaining budget and the
continuation on an `Again` outcome. The induction needs the
same endpoint for both the charge proof and first-stop reasoning.
A separate later state witnessed only by a fixed charge bound
cannot establish which state was reached first.

Parameterize the metered certificate by the relation used for
its physical segment. For the existing certificate use
`FixedSegment`; for the guarded certificate pair that proof
with an exact stopped `Prefix` to the same endpoint. The join
lemma takes the relation's concatenation law. For a guarded
join use the usual fixed-segment bind at the identical middle
state, and concatenate the two prefix lengths by addition.
The budget inequalities, preservation, and continuation facts
are entirely unchanged. Forgetting the prefix recovers the
old certificate directly.

The fresh root descent exercises the guarded join. Its punctured
eighteen-word slice already covers every fetch of the thirteen
ordinary instructions. Convert each fetch from the slice both
to the installed ordinary step and to the guarded one-step
prefix. The three source windows begin at 0x4f2c, 0x4428 and
0x3954. They exclude 0x1238 and the corresponding phase handoff
PCs even after adding 72 to each start. Consequently the exact
prefix and the priced steps share the same descendant and
preservation witness. Move the charge account to its existing
next phase and join with a guarded continuation.

To finish the search induction, each of the other physical
transitions must supply its own prefix to its priced endpoint.
This applies also to the charged row match and save, the root
callback and return, and the final report path. The generalized
certificate changes none of those local proof obligations.
