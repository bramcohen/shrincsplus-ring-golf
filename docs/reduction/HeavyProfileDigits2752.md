# Extending the profile polynomial to the H3 grid

Use the existing ProfileFit.Packed polynomial and digit functions
unchanged. Its proof uses 9^i below the 96-bit radix for i≤28.
On the actual H3 grid, high<4 and mid<2. Only indices i<4
can have a rate above 2. Bound every digit after i steps by
3^(i+min(i,4)). The initial bound is one. Multiplication by
1+rateN(i)·radix increases a digit by at most a factor nine in
the first four steps and three thereafter. This is exactly the
increase in the stated bound. At i≤45 the latter is at most
3^49 < 2^96. The existing carry lemma therefore applies at all
steps and all positions. The same factorial rescaling induction
gives coeff(n,d)=digit(poly(n),d)·fact(d)/2048^d. Substitution
at every joint cell, including in the tail sum and the maximum,
preserves routeTicks exactly. The high and mid restrictions are
needed here because 9^45 does not fit the radix.
