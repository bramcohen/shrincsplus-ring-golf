# Padded Late budget transcription check

The exact statements and argument are in LateBudget2752.md at
4dee5b87b9e8b9894c25bfe7f4efd2109ecd223d. At main cee444f0a the
definition of cdiv is (P+D−1)/D on natural numbers. Set n=cap−pad.
For D positive, cdiv P D≤n is equivalent to P+D−1<(n+1)D,
and expanding the successor product gives P≤nD. A bound on the
padded expression entails pad≤cap and conversely this side condition
permits subtraction without losing the original cap. For D=0, P=1
and pad=cap=0 the quotient test passes and the product test fails.
For D=1, P=cap=0 and pad=1 the product test alone passes while the
padded bound fails. Keep both conditions. The numerator is the exact
nested sum from lateKernel, so specializing the first equivalence
proves the second without a new rounding or an outside-menu claim.
