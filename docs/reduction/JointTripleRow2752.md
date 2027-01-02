# Triple row in the first sieve (6.2.2.12)

Let M be a finite collection of monomials, each with coefficient one
and cardinality three. Assume an injection from M to the complete
lists triples. In its image every arc has age at least a and some
arc of age j : Fin 6 has coordinate 2^j. Then for any q, r, K,

    ∑ m ∈ M, Model.falling (r : ℚ) 2048 m.card
      ≤ ((upperRef q r a true K).getD (j.val+1) 0 : ℚ) / 2^224.

The near arc is unique in each list. The three (minimum,near)
age pairs are (0,1), (0,0), (1,1). Filter triples using minimum
threshold min a 2 and the exact near test. The six possible j
and three thresholds give cardinalities 1[a=0] for j=0,
2∸a for j=1 and zero otherwise. Injection gives this same upper
bound on the number of monomials. Clipping at two leaves both
expressions unchanged.

By Small.fall_le a summand is bounded by r(r∸1)(r∸2)/2048³.
Writing n for the numerator, ceildiv (n*2^224) (2048³) is at
least n*2^224/2048³ by the remainder bound. Multiply by the
cardinality bound and divide by the positive scale. The product
in the numerator is precisely entry j+1 of the triple branch.
No large numerical table and no computational equality of rational
expressions is needed.
