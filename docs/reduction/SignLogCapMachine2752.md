# Machine witnesses for the three lower capped rows

## Approach

For each installation keep the carry, root order, and overflow event
on the nondraw coordinates. The earlier stages determine the target
from the reference hash. The selected stage runs its own filtered hash
starting from the canonical base place. Require an ordered search only
for good roots outside overflow.

## Estimate

The order is truncated by the actual stage cap. This equals the slot
credit at each lower layer. Even on an enlarged shortage the shorter
order therefore fits. The first-pass proof uses that actual length.

## Proof

Projection leaves every draw packet in the selected header unchanged.
The projected stopped run must miss whenever the selected stage reports
a local failure. Apply the machine implication from the prepared
request. This supplies the simulation field in CapLocal. The same
nondraw root and exceptional events work for all installations.

This lemma still requires physical preparation, including identification
of the list with the ordered heap search. The owner has a separate
callback and is outside this lemma.

## Lean

SignLogCapMachine2752 defines LowerMachine and its conversion to CapLocal.
The script compares the three upper slot counts with the installed caps.
