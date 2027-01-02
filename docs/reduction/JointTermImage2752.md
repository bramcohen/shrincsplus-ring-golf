# Positive terms at a fixed draw (6.2.2.10)

Keep case, trace, initial set, offsets and one column tag fixed.
The index is a roster f and a TermIndex i. Give it mass zero
when forcedDraw vanishes and orderedTerm at the changed draw
otherwise. The sum is the roster sum of forcedDraw by forcedTerms.
The weights are nonnegative. On positive support the center list
of f is (centersAt k a r 44).toList. Indeed fixedProjected yields
a rosterHit with Records on the changed draw, and centerPins at
44 transports this equality. Consequently equal guard projections
and equal i recover the entire index by recordsUnique, on this
one draw. Equality of tag or of placement across draws is unused.

For any finite record type, let encode a r carry the summand
index to a record. Assume that equal codes on nonzero indices of
one draw determine i and the guard projection. Then the function
sending a record to the sum of the weights in its fibre has the
same total. Moreover a nonzero fibre has a unique nonzero index
and its weight equals the fibre sum. This is the needed support
form for recordMean. The map may take different values on
different draws and the uniqueness conclusion is per draw.
Interchange of finite sums with startMean is by distributing over
its three finite sums and its constant divisors.

## Forecast revision at 54aafa84

Local rows 136635 B, prefix 14400 B, staging 24821 B, extraction
100562 B. Total 276418 B in 96 files, or 312.864 s by the old
proxy. The remaining 73582 B allow about 25 files at the observed
mean. This exceeds the 107-file central forecast in JointListLaw
if more than eleven further files are needed. The cost risk is
now the number of remaining physical connections, particularly
constructing records with the real slot and prefix witnesses.
No production generator is included in these estimates.
