# One interior column per age at the later first slot

Fix a view, a head b, and an age i between three and eight.
Let n be the offset and d = n−(i+2) with saturated subtraction.
For each coordinate j take the weight (2^(10−d)−1)/2048 if all of
the following tests hold, and zero otherwise.

* The window for b holds, n=i+d+2 and d≤9.
* The coordinate j is strictly inside (0,2^i).
* The oriented point 1024+j reaches the residue of b in d+1 steps.

This is defined even at an unavailable date. There is no need to
manufacture a physical site for every possible coordinate. If an
actual first site has this age and oriented coordinate, the only
case to check is nonzero excess. Its strict date increase gives the
equation for d, the donor window gives the first test, and transfer
gives the last. The excess divided by 2048 then equals this weight.
A reciprocal discount at least one can only decrease the edge.

Write u for the mixed interior part divided by 26·2048. The column
sum is at most (2^(i+1)−1)u. Outside the window it vanishes. Inside,
for ordinary destinations use Columns.column with c=1/2048, since
all the tests give Supports. For guard destinations sum over just
the passing coordinates, take the common denominator outside the
sum, and apply Guard.interior. This includes the special ratios at
nine and ten.

For a fixed large list, enumerate the remaining named heads once.
Use the weights above at ages 6, 7 and 8 on the corresponding marker
coordinates. Each small donor is identified with a distinct list
place. The preceding bound supplies the three hypotheses on columns
of Small.residual_bound, so a family of length k lists and l named
heads costs at most

    (k)_l (3 |G|)^(k-l) (3·1024)^l product_heads u

after weighting the lists by their gap intersection products.
Here (k)_l counts injections, hence the cost is zero if l>k.
The statement also handles k=l=0 and an empty gap. It assumes no
uniform ordering of sites across different lists.
