# Restrict the original-prefix obligation to a reached stage

## Approach

Take the all-zero reference row. Only require a search certificate
for failure of the isolated stage when the reference reaches it.
The producer may use the fixed incoming carry in that certificate.

## Estimate

Outside reachability the installed failure event is empty. Choose
a false defect and the first O distinct coordinates in index order.
On reachability the producer's original defect bound is unchanged.

## Proof

A logged failure implies reachability and isolated failure by
`failed_local`. On a reached reference, keep the search data and
apply this implication before the producer's simulation. On an
unreached reference the same implication yields a contradiction.
Apply the original-prefix rate theorem to those two cases.
