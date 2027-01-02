# Necessary congestion at a missed copy

## Approach and estimate

For R.12.5.u3 test each visible key independently before
attempting a joint allocation. The estimate is one Lean module.
The exact capacity is the row 7 value from FitsRow, measured
from the source as 2^256 times physicalCap 7.

## Worked argument

Let M be the copies missed by the minimizing family and m the
launch multiplicity. Any admissible table covering every
positive nonsignalling copy outside M must still miss each
positive member i of M. Otherwise delete M minus i. The table
gives an allocation outside this smaller set, hence the optimum
is at most the weight of M minus m(i). The weighted identity
gives the optimum as the weight of M, a contradiction.

At key k form the support of answers occurring at k in any
positive nonsignalling clause. If the support fits, replace the
chosen table at k by the whole support. Each previously covered
positive nonsignalling copy keeps a witness, either unchanged
or now present by definition of support. Thus a positive miss
cannot have an edge at k. This holds simultaneously for every
fitting key, without counting any answer more than once at a key.

Bound the optimum by the total launch mass of nonsignalling
copies for which every eligible key has support above capacity.
Empty clauses are included by vacuity. This removes the target
table from the sufficient numerical test. The bound on that
mass is a gap. No independence of the weights is assumed.
