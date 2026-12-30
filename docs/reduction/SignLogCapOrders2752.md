# Ordered offers at active capped stages

## Approach

Freeze the earlier stages by installing zero in the selected region.
The existing replay theorem shows that a failure in any installation
forces this reference execution to reach the selected stage. At that
point only the stage's own table varies. Preserve the full packed order
when interpreting local failure.

## Estimate

A root with distinct child lists and a sufficient original prefix
produces distinct packed indices. The unchanged layers need no enlarged
shortage event. On the two enlarged layers use the event that the actual
order is shorter than the cap. A good original prefix can coexist with
this event, so the proof uses separate allowances.

## Proof

Root.size bounds the length of a take. The actual order is at least as
long. Root.unique supplies the full embedding. On the complement of the
additional event the longer bound is immediate. CapPriced.pass converts
the resulting actual failure implication, using the same refreshed
table in the replay and in the simulation. If the reference never
reaches this stage, failed_local contradicts any purported failure.

The construction assumes a root on the nondraw table and a local
execution law for its order. In particular, a termination bound alone
does not yield that order or the status of its last offer.

## Lean

SignLogCapOrders2752 gives the conversion for any fixed region and tape.
The script checks all reduced interleavings of unequal child lists
including empty children.
