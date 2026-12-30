# Averaging a local retry bound over the full redraw

## Approach

Fix a live history, a digest and the selected unused place. For each
stage use its own block of redraw coordinates. For every old redraw
table require a local bound after replacing that block. The event
must describe failure on the actual refreshed frame, including its
locked coordinates. Other stages may use different blocks.

## Estimate

At stage i a local row costs at most share i. A union bound gives
sumShare for a fresh selected place. Charge a reused place its entire
digest weight and an unselected digest zero. The resulting ceiling is
the existing acceptance cap times sumShare plus the reuse cap for the
history length.

## Proof

Adjoin an independent uniform block. Exchange that block with the
chosen coordinates of the full redraw using Placement.exchange.
The exchange is an involution, so the full redraw after replacement
still has the uniform law. For fixed old table the hypothesis bounds
the inner average. Average over the old table, sum the four stage
bounds, and finally average over digests. No independence of failure
events across stages is needed. A block must avoid the locked queries
to realize a fresh row on the painted frame. This remains a condition
on any concrete row construction.

## Scalar interfaces

The same argument gives all three generic estimates. For retry,
selection is part of the event and the selected place is unique by
injectivity of some. Transfer the scalar bound for that place by
event inclusion. Substitute the acceptance and reuse caps, using
nonnegativity of sumShare. For a decision frame, use the event that
its retry indicator equals one. Its probability is the rational
expectation cast to the reals because the indicator takes only zero
and one. This specialization needs no condition on successor states.
