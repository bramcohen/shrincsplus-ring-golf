# An optimal admissible family for row seven

## Approach and estimate

Minimize the actual missed count over all admissible answer
families. The estimate is one Lean module. Optimizing only the
discarded assignment weight can lose a copy that has another
eligible answer outside the chosen assignment.

## Worked argument

Use the measured source definition of FitsRow. Its exact bound
at row 7 is 2^256 times physicalCap 7. The empty predicate
satisfies it at every key. Keys include histories of unbounded
length, so taking a finite product over all keys is unjustified.

Form the predicate on natural numbers that a count is realized
by some admissible family on the whole grid. This predicate
has a witness from the empty family. Choose the least natural
witness and one realizing family. For any admissible competitor,
its count witnesses the same predicate, so the chosen count is
no larger. The discarded-weight bound for the competitor now
bounds the chosen count, even if some assignment choices would
have been poor for the chosen family.

Filtering the finite answer universe by the chosen predicate
at each key gives the exact bound by definition. Pass those same
sets to the installed grid test and use membership equivalence
to preserve the covered predicate.

## Population normalization

The exact constants come from ReaderGridPPop2752 and Windows93.
The two half coordinates have cardinalities 2^128. Summing the
indicator on the full product gives the cardinality of the
filtered set. Since floorQ is 1 / 2^128, the two factors cancel
its square. Hence the required hL_pop estimate for the installed
family holds if and only if some admissible competitor misses
at most 6 times (Q minus 6) times the size of the carrier.
The existence of a competitor satisfying this last inequality
is a gap. Selecting the optimum alone does not imply the bound.
