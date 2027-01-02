# Lower-tree root offers advance through distinct rank pairs

For a realized root hit, write `s` for `STEP(1)`. The drawn rank is `s/2`.
The partner rank is an occupied slot of the appropriate tag list. By the
root shape invariant that list is drawn from a partner prefix of length
`s/2 + s%2`. The physical registers contain the two ordered child slots.
If `s` is even, the left rank is `s/2` and the right rank is strictly
smaller. If `s` is odd, the right rank is `s/2` and the left rank is at
most that rank. Consequently the pair `(li, ri)` determines the half-step
as `2*li` if `ri < li`, and `2*ri+1` otherwise. At that half-step the
pair determines the saved root link cell address as well. The other
coordinate is the partner rank, and the frame addresses and their
32-bit link fields fit at every live slot.

Order root search positions lexicographically by `STEP(1)` and the
unsigned saved root `CUR(1)` word. Root exhaustion advances STEP. On a
root hit from zero the new link is positive. On a root hit from a saved
link, `RootCur` identifies a split `U ++ old :: V` of the tagged list and
`rootRest_row` gives the remaining suffix `V`. The new hit is the first
entry of `V`. The tagged list is the increasing slot range filtered by
tag. The unsigned link addresses at its occupied slots are
`START + 32*rank + 28` with no overflow, so the new link is strictly
larger than the old link. Thus every `rootNext` advances the position.

Nonroot insertions and nonroot row steps update their own frame only.
Seek changes only the active frame, and a pop changes only the active
frame unless it then performs the row transition. A realized leaf tip
or matched hash is below the root. A realized resume from frames 2 or
3 performs the already treated root transition. A stopped configuration
has no transition, and after a declined judge callback `repeatAt`
resumes at seek with exactly the same logical heap as the hit. Hence
the position is nondecreasing over the entire native traversal, and
the last logical step leading to each offer is a strict increase.

If two offers carried the same ordered ranks, the decoder in the first
paragraph would recover the same position. That contradicts progress
at the second hit. To use this for physical query uniqueness one must
also establish that the two payloads in an offer packet identify those
ranks in their live child prefixes. Rank uniqueness alone does not
exclude an equal payload created at distinct ranks.
