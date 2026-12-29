# Reading the forward plan from Setup at 2,752

The existing Light.Setup stores u, q, the two cutoffs and the two
cubes. For each j and marked state w read the occupancy at all seven
coordinates and add the old count indexed by w.k. This is prescribed
by definition for the binding of the source books.

Use stage j=b-1 at b=1 through 6, followed by the terminal valuation
at the second flag true. Separately enumerate the full marked population
at j=6 and charge it with the first-position tariff at both flags false.
Do not combine these populations before applying their tariffs.
At q=6 there are 833 marked inputs before filtering, so even the
separate enumeration is small at the first load.

The stage divisor is den(u,b)^q times 8 times (16 radix(b))^(q+1).
Substituting this expression gives the natural forward unit. The
initial term agrees with the position-zero numerator by the marked
sum identity. Thus a calculation using only Setup and terminal
prices supplies the mass in the width comparison.
