# Exact local rows at maximum load

Run python3 -I -B docs/reduction/scripts/JointWideRows2752.py from
the checkout. The SHA256 is for stdout. The initial wide pilot indexed
past the available coefficient table. The corrected pilot implements
Helpers.A by intersecting q with 33,18,12 entering and 18,12,12
ending limits respectively at block 0, block 1 and later. It keeps
the 14-arrival cap including compulsory. This leaves the original
three pilots' stdout SHA256 unchanged.

| width | triple | j | previous | cap | operators | keys | exact positive ties |
|---:|---|---:|---:|---:|---:|---:|---:|
|16|no|1|4|28|79|4425|92|
|64|yes|3|4|28|73|3699|0|
|32|no|1|0|4|81|2213|0|
|16|yes|5|0|2|73|1695|0|
|32|yes|4|6|28|73|3743|0|
|64|no|1|4|28|83|4705|0|

All 61,440 crossed comparisons on 20,480 keys pass. 2,110 have zero
denominator and zero demand. Among 2,896 merged keys, 298 strictly
need crossing for the maximum of the two sides separately. Mixed keys
have minimum relative room 8.066e−14 rounded, folded entrances 0.14106.
The **core minimum is exactly zero**, e.g. width 16, j=1, block 1,
flag 0, unchanged, c=h=0, unmarked, right and sum. There are no
tokens, so the unresolved mask is full and its law is exactly one.
All tests use integers. One run took 18.14 CPU user seconds and 297140224
peak resident bytes. These measure the pilot only.

## Uniform comparison for the matrix part

Assume the four-date profiles count the actual shared-target words,
the arrival inequalities of InteriorHistory §5, compatible mode and
spill constraints, and successful core decoding with the prescribed
constants. For each key (min c k,min h l,tag) let X and Y be **sums**
over c,h of the two physical demands in matrix numerator units, after
multiplication by 16^((h∸l)−(c∸k)) in rational arithmetic. For the
three gathered entries A,D,T of InteriorBandMatrix.matrix prove

    X ≤ A+T,   Y ≤ D+T,   X+Y ≤ A+D+T.

This suffices for crossed maxima over c by nonnegativity. Core and tail
are disjoint by c<k and m<5 for extra count m. With empty support the
only extra count is zero. Book 0 has k=29>q so no missing entering row.

**Core.** For one forbidden subset, expand the target multiplicity
times the optional forced factor times enter^c times arrive^r, where
r is the law index in weights. Each linear polynomial counts exits at
degree zero and survivors at degree one. Its total is at most 16n for
one day, at most 4·16n for a sum of days. Thus every coefficient of
every partial product, including the sum over target words, is bounded
by n (16n)^(k+count−2+forced) 4^(count−1), strictly below 2^stride
in Core.masks. Modulo width discards only higher degrees, which cannot
return. At each inversion bit the subtrahend at **each degree** counts
a subset of the minuend, because previously processed bits have been
fixed and the new bit is additionally required. So no packed borrow
occurs. The final digits are exact mask counts. The cdiv at that point
rounds each up. Core.cell's sum bound prevents any carry for the
weighted sum, also for either tag separately. Since free is disjoint
from required, the quiet mask has unchanged cost. Thus splitWith's
subtraction is precisely the sum on the complementary masks, monotone
in their digits. On last blocks use all masks on the left. coreParts
now pays each side separately with scale MASS/R.MASS and destination
factor 16^(h∸l). The entering factor is one.

**Tail.** Bound the slot product by cap and each extra price by
(max sites − 32 min(c,k))₊. Recover the sum over all supported day
strings before singling out a day, or equivalently sum over the m
choices of distinguished position with factor 1/m. The joint mask law
summed over disjoint sides has mass at most the unrestricted law.
Summing its survivor polynomial gives (15+z)^c times the optional
forced factor and m copies of the sum over supported days of
(16−2·2^i)+2·2^i z. Divide by 16^(c+m+forced). Core.step multiplies
by each linear factor. The remaining price divisor is (2·2048·32)^m m!.
Including the folded entering discount, the power of two in tailCell
outside m! is

    4(c+m+forced) + 4(c∸k) + 17m ≤ 406, 410, 374

respectively for (max c,k)=(28,29),(18,7),(12,4), using m+forced≤14.
Thus it divides 2^416 and m! divides 14!, so the scale is exact.
The mark comparison uses c+m+forced−h, before folding. Summation into
tailParts pays the total once, proving all three inequalities.

This addresses the post-arrival matrix step. It leaves the concrete
profile interpretation, first mixture and continuation transport, and
successful evaluation on all inputs open. The pilot shares the reference
price and weight routines, so it cannot independently validate them.
