# A sparse list implementation of the forward bound at 2,752

A contribution list consists of pairs (state, natural weight). Its value
at F is the sum of weight times F(state). At a transition, append the
new entries to the expanded old entries, sort by a numerical index,
combine adjacent identical states and finally divide each accumulated
weight by the positive stage unit, rounding up.

The [forward calculation](scripts/RetainForward2752.py) measured only
4168 distinct states per width at the last load-six transition, and
88822 at load twelve. Repeatedly querying each state against the full
list would multiply the work by these counts. A single sort followed by
a linear pass replaces those queries.

A sort preserves value by permutation. Replacing adjacent pairs with a
single pair preserves it by distributivity. Compare the states themselves
before merging, so an index collision can at worst leave separate entries
and introduce extra upward rounding. The ceiling bound follows from
division with remainder on weight + unit - 1. Multiplying it by a
nonnegative continuation and adding gives exactly the natural forward
inequality. In particular no separate proof that all targets occur in
a proposed support set is required for this implementation.
