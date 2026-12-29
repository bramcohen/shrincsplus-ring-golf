# Supplying the three lower searches at 2,752

## Approach

Use the common search statement at each layer. Bind the existing
HT1 and HT0 row theorems to their exact successor predicates,
then connect the ring entry to the owner segment.

## Estimate

No extra work is charged. The three launch and handoff paths are
already included in their respective row bounds.

## Proof

Specialize Supply to HT2 to obtain the search field. HT1 and HT0
each take the incoming request and their own supply. The existing
owner hypothesis is applied directly at AtRing. The constructed
PaidRows object uses AtHT0 and AtRing for its two indices.
