# Actual pair replies in HT3 batches

For a fixed oracle h use the following strengthening of HT3.FixedBatch.batchLive.
Keep the existing Batch and LiveSegment witnesses, with the same final state,
items, and cost. Also require

    ∃ u c, Steps im s (Loop.setup g) (Loop.setup g) u ∧
      Exact h im b g p m g.r u [] t ys c ∧
      cost = (ExecCost.mk (Loop.setup g) (Loop.setup g) 0 0).add c

where Exact has the indices and three constructors of Loop.History.
In the insert constructor with source v and reply a add both premises

    a = h (TopHash.packet (TopHash.pairWords v))
    TopCombine.read v (v.getReg .x17 + 24) =
      TopCombine.read v (v.getReg .x18 + 24).

Prove this during the live walk. At a comparison which issues a request,
the two labels read via x29 and x31 agree. The cursor invariant rewrites
these registers to the two list addresses. Adding zero and applying
TopBatch.word_read identifies the pointed words with Query.left and
Query.right. The old-pair lookup misses on this branch. Its frame keeps
x17, x18 and all memory, so the equality holds at the request state.
Record this fact in Branch.request.

Fix h before the induction on remaining comparisons. Filter terminates
both histories by finish. At a turn prepend the same action and steps to
both continuations. In the request case use the reply h (hashInput t)
at the call state t for the post-call steps and the two continuations.
The call input equation gives the required packet identity by congruence.
Append the record once using Loop.updated and recurse on the advanced
cursor or terminate by filtering. The remaining-turn bound is unchanged
because the comparison has already advanced the column. Prepend insert
with the retained equality and the congruence. Finally prepend the setup
steps of begin_walk to the paired result, leaving the common end state
and returned cost intact.

An unindexed History alone cannot give this conclusion. The insert
constructor accepts an arbitrary reply even when h is constant. The
strengthening concerns the witness constructed for the live execution.
It does not assert that arbitrary histories are faithful.
