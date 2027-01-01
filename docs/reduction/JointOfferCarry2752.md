# Propagation of a live alternative (6.2.2.13)

For a list of changes write keys for its first projection.
For a single qaddChange Z d f v, a key e is in the result iff
it was in Z or e=d. On a hit, find? supplies membership of d,
and the map changes only second coordinates. On a miss this
is the append of the new key. Thus folding qaddChange preserves
every old key and includes each key in the update list.

Apply twice. In a block B with B.first=false, if fi occurs in
B.flags and d occurs in either the incoming changes or fi.locals,
then d occurs in the changes output by qblockStep. Indeed
qflagStep returns precisely the concatenation of the two lists
with first projections unchanged. Use the inner fold to insert d
at fi and both folds to preserve it through subsequent flags.
No positivity of the computed vectors is needed.

For actual Dated inputs suppose b ≤ t < 11 and d is local to a
flag at block t. For each index from b through t require a flag
and that the block is not first. Then d belongs to stateAt b.
Induct backwards using Inputs.state_step at each step. At t use
the emitting flag. At each earlier index choose a flag to
propagate d. A first-block alternative at index a is thus offered
if it is zero, local to the current flag or emitted at a later
block with the stated propagation hypotheses for b=a+1.
