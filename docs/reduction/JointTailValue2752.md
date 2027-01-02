# Tail value at arbitrary natural argument (6.2.2.13)

Use Horner evaluation poly B [] = 0, poly B (a::v) = a + B * poly B v.
Then

    theorem stepValue (v : List Nat) (x y B : Nat) :
      poly B (step v x y) = poly B v * (x+y*B).

For a nonempty list the zipped suffix of step consists of the
coefficients of the tail times x plus the coefficients of the
original times y, with zero at the end of the tail. Prove the
zipped evaluation by induction on the original list, separating
empty and singleton cases. Distribute and commute products in
the head equation. Induct on repeated to obtain powers.

Thus the polynomial passed to tailCell by tailRows evaluates to

    (1 or 16−2·2^(force−1)+2·2^(force−1)*B) *
      (15+B)^c * (xx+zz*B)^m.

With runMarginal these are precisely the unnormalized weights
before multiplying by one radix per helper. Evaluation is over
the naturals, without numerical rounding. Equality for all B
also identifies each coefficient: the head is the value at zero,
then cancel the head and positive B. For formal extraction one
can instead evaluate once above both total weights and read the
digits with readMass.
