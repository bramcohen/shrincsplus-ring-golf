# A common capacity constrained family for row seven

## Approach and estimate

Minimize the discarded assignment weight over actual admissible
answer families. The estimate is one additional Lean module.
The objective is the upper bound from ReaderWeightedClauseTail2752,
not the number of missed copies itself.

## Worked argument

Use the measured source definition of FitsRow. Its exact bound
at row 7 is 2^256 times physicalCap 7. The empty predicate
satisfies it at every key. Keys include histories of unbounded
length, so taking a finite product over all keys is unjustified.

Instead form the image of the finite copy type under pick.
Each admissible family retains a subset of this image. Filter
the powerset by existence of a realizing admissible family.
This is nonempty by the empty predicate. Charge each member
of the image outside a subset its entire fibre weight, including
the none fibre. A minimizer exists by finiteness. Choose a
realizing family. Its cost agrees term by term with that subset
cost, since each summation index already belongs to the image.
It follows that its cost is no larger than the cost for every
admissible competitor, including competitors varying just one
key. Filtering the finite answer universe by the chosen predicate
at each key gives the exact bound by definition. Pass those same
sets to the installed grid test and use membership equivalence
to preserve the covered predicate.

The matching premise of the installed fee comparison and the
quantitative upper bound for the minimum remain gaps.
