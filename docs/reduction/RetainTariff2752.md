# Factoring a selected terminal tariff

Use sections 4 and 5 of Uniform2754WorkerThreeWalkBill2752 at a single
selection. Treat the front and rear tickets, last ranks and price
columns as separate supplied arrays. This separates the finite sum
identity from the catalogue and lane constraints. Test nonconstant
arrays at small loads with all shift lengths nonzero. The useful
saving is that each rear mask uses a single correlation for all the
possible final warm counts. Actual savings depend on reuse across
these counts.

Use B(i,y) truncated at D+i. For fixed i form the polynomial
H^(a-i) B(i) by the recurrence on its coefficient list, with missing
entries zero. This increases the degree bound by one per step.
Multiplication by H on the coefficient side is adjoint to
f(x) ↦ 2048 f(x) + 8 f(x+1) on a column, by separating the constant
coefficient and reindexing the rest. Multiply by the falling factorial
and sum over i. On the other side form the rank-weighted sum of the
price columns shifted on-j times with H, retaining the factor 2048^j.

Move the final L shifts through each finite sum by induction, and
move the a-i shifts from the polynomial to the column by adjointness.
H and C commute since they are linear combinations of the identity
and the same shift. Thus at (i,j) the result is the original shift
of length L+(a-i)+(on-j), with z+(a-i)+(on-j) warm shifts. Multiply
the resulting dot by G and D! and round only once. The identity
applies independently to each rear mask before summing and rounding.
