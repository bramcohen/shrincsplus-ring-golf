# Caching first-block ranks at width 64

Even a single retained count at degree four can exceed six GB when
all the direct ranks are reduced inside one evaluation. Use the
[rank table method](RetainRankTable2752.md) at the first scale.
For fixed counts $k,e,l$ and the two false input flags, form a word
for each output flag and tag. Digit $s$ is the coefficient of
destination count $s$ in the rank expansion. The digit stride is
512 bits. Check each word against the direct matrix before widening.

An entry replaces the matrix at just its own input triple. The eight
equalities give equality of the replacement function by cases on
the output flag and tag. At all other inputs use the original
function. Substitution into the vector renderer leaves the band
unchanged. This allows any subset of the triples to be cached,
including just the high-degree triples that exceed the memory target.
