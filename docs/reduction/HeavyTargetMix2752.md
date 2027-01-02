# Reflected target average for the front coefficients

Fix j<36. Select the seven bits at j through j+6 from the uniform
44-bit core. They are independent uniform bits by exchanging
these positions with an independent seven-bit word. This also
holds for the marginal under a uniform core since the starting
owner is a separate product coordinate.

Number the six subsequent bits from zero. Write B_i for bit i+1
if bit zero is one, and its complement otherwise. This is the
turnBit reflection of firstFrame. Define Z_d by the first d
reflected bits being zero and E_i by Z_i with B_i one. Among
128 words, Z_d occurs 2^(7−d) times (0≤d≤6) and E_i occurs
2^(6−i) times (0≤i<6). Fix the first bit in either of two
ways, giving exactly one choice of each constrained raw bit,
with all remaining positions free. These two tiny finite counts
can alternatively be checked directly in the kernel.

Use 0 for the no-near tag and d+1 for a near tag with d from
0 to 5. For this tag, E_i for i≤d makes j+i+1 free. Z_(d+1)
allocates half to normal and half to forced at j+d+1. This
is a disjoint exhaustive split before the last half weighting:
Z_0 is true and each Z_i splits as E_i or Z_(i+1). Thus at
each word the normal coefficient is H_0 plus the sum of
H_(d+1)/2 over its all-zero cases. The coefficient for a
particular free turn t is the sum of H_(d+1) over (d,i)
with E_i, i≤d and t=j+i+1. The forced coefficient at t is
the sum of H_(d+1)/2 over d with Z_(d+1) and t=j+d+1.

Average these three formulas by finite distributivity using
the counts above. They give WordTariff.normal, free and force
respectively, with the same front integers H used by mass.
Consequently for any fixed table of values indexed by settings,
the mean of the conditional linear combination is Histories.mix.
This step applies after the fixed-target bound has eliminated
dependence of the history product on target bits. No independence
of the physical event and the observed near alternative is used.
