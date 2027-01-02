# Finite visible clauses and their discarded assignment weight

This is the R.12.5.u3 accounting inequality for the exact
weighted grid of ReaderWeightedGridClauses2752. It follows
the assignment proof of ReaderVisibleTail2752 (#674).
Keep a fixed chosen row function r and a fixed target family.
This proof only changes how the residual is expressed.

## Finite clause at a copy

Use the same copy, leaf and atom from sharedGridCopy.
For each suffix index j let k(j) be its visible snapshot key
together with the copy's tag, and w(j) the full tape word at
Suffix.idx j. Filter the finite suffix index set by

    j ∈ row7FreeSet
    (actionTable2752 (r (k(j)))).k ≤
      funds ... (Suffix.idx j).val + 1,

where funds uses the same row function and empty target
stream as Edge. Take the image under j ↦ (k(j),w(j)).
This is the finite available clause at the copy. The
image need not be injective.

Membership in this image is equivalent to the corresponding
Edge and tag equality. In one direction right_route_iff
reconstructs the route from the free snapshot and key,
giving Available with the retained affordability proof.
The tape word is w(j). In the other direction the Edge
index and route give the free test and identify the same
key, and its equality of tape words gives the image tuple.

By copyCovered, a copy is missed precisely when it has no
terminal signal and its clause has no word in the chosen
target at that key. Thus use zero weight on terminal copies
and the full-grid launchWeight on the others. All these
weights are nonnegative.

## Discarded assignment bound

For a finite copy index set I, write J i for the clause of i and
let Pick choose one pair in J i whenever J i is nonempty. Make
Pick total as I → Option (K × Answer), using none exactly on
empty clauses. Let E be the sum of weights of the empty clauses.
For p = (k,w) define A(p) to be the sum of weights of the copies
with Pick i = some p. The support of A is contained in the
image of Pick with none removed. The exact bound is

    missed weight ≤ E + Σ p in image support, if p.2 ∉ L p.1 then A(p) else 0.

Pointwise, a missed copy with nonempty clause has its assigned
pair discarded, since its assigned pair is a clause member.
Its indicator is therefore bounded by the indicator for an
empty or discarded assignment. Multiply by its nonnegative
weight and sum. Regroup the right side along Pick using a
finite image. The none fibre contributes E. In a some p
fibre, the discard test is constant and factors outside, yielding A(p).
This argument counts each missed copy once, even when it has
multiple occurrences or many potential marks.

For the actual population take the weights and covered
predicate of weighted_full_grid_misses. This proves the same
bound on U with the same target family and actual retained
halves, without changing any price or rate. It reduces the
remaining quantitative statement to a bound on the discarded
weight plus E. As a check that this last bound needs an input,
take one nonsignalling copy of weight one with an empty
clause. Its missed weight is one for every possible bid and
target, including the total full-fee bid.

## Direct specialization to eligible answers

The estimate is one Lean module. We can avoid materializing
the entire clause image. Use the relation eligibleAnswer itself
with the copy tag attached. Classical choice picks a witness
exactly when one exists, independently of targets. Its image
on the full finite copy type is finite even for an infinite
answer type. Include none in the same image sum, so its fibre
already accounts for E when present. A terminal signal makes
both the missed indicator and charged weight zero. Otherwise
a retained choice supplies the witnesses in copyCovered and a
discarded choice costs the entire launch weight. Summing and
grouping by the option gives the stated bound. The quantitative
bound on this sum remains a gap.
