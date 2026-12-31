# Packed age lanes at 2,752

Fix the advanced window and one position d. Use four Boolean flags
for the cold choices and two for the hot choices. For the cold
choices let N = q-k-x, let a,b mark the two special factors in y
and c,e those in z. The effective counts are

    Y = min(y,N-c-e)
    Z = min(if d ≤ 1 then z else 0,N-Y).

Use the same legal-flag test as billFlag with E=L=0. Special factors
have price 4 or 8. For the hot choices the cold flags are all false.
For the cold choices the hot flags are all false.

Let R = 2^128. Encode a factor with prices i and j as
i R + (j R^29 + 1). Raise each factor to its multiplicity and
multiply. The cold multiplicities are N-Y-Z for (1,1), Z-c-e for
(1,2), c and e for (1,4) and (1,8), Y-a-b for (2,2), and a and b
for (4,4) and (8,8). The hot factors have prices (2,2), (4,4)
and (8,8). For the quiet part replace the last by (0,8).
This agrees with jointPack because the two choices of age shift
give exponents 29+0 and 28+1 respectively.

At q at most 28 the total coefficient mass per lane is at most
17^28 < 2^128 for feasible windows. To agree with the original
calculation it suffices to use its exact limb operation regardless
of this bound. Read the coefficient at x+29y separately for each
flag. Maximize the cold, quiet and hot-minus-quiet coefficients
individually. The last subtraction precedes maximization. The four
or sixteen choices cover all the corresponding functions on Fin 2
or Fin 4. Filtering the choices and taking the supremum agrees
with taking the maximum after replacing excluded entries by zero.
