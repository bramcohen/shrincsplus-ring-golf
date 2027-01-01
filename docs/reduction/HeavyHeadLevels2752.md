# Eight normalized rows suffice for the mixed price

Let i denote the number of large deletions and l the number of named
small places. Following the eight levels of InteriorBandLevels, retain
the ordered vector g of deleted ages as the last argument of each rate.
For h=min(7,i+l) require a nonnegative rate r(h,i,R,g) covering

    choose(i+l,i) · Lists.price(l) / 26^(i+l)

for each actual deletion with remnant R and ages g. Only l at most
the length of the small list is needed, since larger falling counts
vanish. The row sum over R and g, weighted by the products of 15,31,63,
and then over i up to the maximum donor count, must be at most H at
each of the eight levels. The last row can maximize over l separately
at each i,R,g.

Use r times 26^(i+l) divided by choose(i+l,i) as the unnormalized
completion bound in HeavyHeadErase. The denominator is positive.
The binomial in the residual budget cancels this same factor inside
every summand. For total n the remaining row at min(7,n) is multiplied
by 26^n. Terms with i above the maximum donor count vanish since
no injection exists, and omitted terms for i>n are nonnegative.

For numerical specialization take an integer ceiling r₀ on the gross
first price. The scalar scale for an m-site large set with k small
positions is bounded by the integer falling product at r₀ times the
endpoint premium divided by 2048^(m+k) and by the product of the k
successive demand denominators. Multiplying by the weight factors of
Lists.price gives exactly premium / 26^i times Small.levelValue by
Sieve.level_eq, provided a zero gap implies k=0. In particular there
is no division by the gap at zero. These are sufficient comparisons
with the same eight rows, independent of the number of physical sites.
