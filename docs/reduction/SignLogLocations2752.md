# From logged query lists to replay

## Approach

Record the three stage query lists on the comparison table. Each
query must be in the finite domain and either common or assigned to
one of the addresses of the current stage or above. Keep the fixed
stage flags separate from these query facts.

## Estimate

No probability estimate is used to transfer the traces. The retry
rate stays bounded by the sum-of-shares calculation on the physical
filter.

## Proof

Induct on an oracle computation to turn membership of its dynamic
calls into a within-set proof. Apply this at each of the three tree
stages and combine it with the six flag and carry equations and
message separation. The resulting replay facts instantiate the row
input structure with the common and stage regions already specified.
The only remaining local estimate is the first pass on the eligible
part of the selected visit.
