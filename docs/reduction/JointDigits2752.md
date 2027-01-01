# Digits of a weighted mask distribution (6.2.2.13)

An atom is (mask,degree,weight) in Fin 16 × Nat × Nat. It records
the exact unresolved mask and exit count. Let emit B xs map atoms
to (mask,weight * B^degree), and let counts h xs retain the weight
at degree h only, replacing other weights by zero.

    theorem readMass (xs : List Atom) (s d i h : Nat)
        (bound : (xs.map fun x => x.2.2).sum < 2^s) :
        (mass (emit (2^s) xs) d i >>> (s*h)) % 2^s =
          mass (counts h xs) d i

Here mass is JointInversion's selector, so the theorem covers both
the input totals and the output fields of pack. Use a single bound on
the sum of weights before selecting. At base B define down by replacing
each degree e by e ∸ 1 and zeroing weights at e=0. Then

    mass (emit B xs) = mass (counts 0 xs) + B * mass (emit B (down xs)).

Prove by list induction, splitting the head degree. The first term is
bounded by the sum of weights since the mask selector is zero or one.
The sum cannot increase under down. Thus reduction mod B reads degree
zero and division by B reads the down list exactly. Iterate h divisions
and use counts h (down xs) = counts (h+1) xs. Convert B^h to the shift
by the power law. This proof uses no bound on the maximum degree.
Truncation modulo B^(after+1) can precede extraction whenever h ≤ after
by the same division argument or modulus divisibility. The latter
operation is separate from readMass.
