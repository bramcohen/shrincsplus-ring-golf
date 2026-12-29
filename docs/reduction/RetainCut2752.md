# Removing the last two terminal degrees

In the terminal lane sum put c = k+E+L and b = q-c. Every tariff
argument D satisfies D ≤ b-p ≤ b. Hence when b < 2, the low price
criterion in [small fees](RetainSmallFees2752.md) applies throughout
the lane sum, provided both front panels vanish in degrees zero and one.

For q = 6, enumerate b in {0,1}, the four positions d, the eight words
m with bit d present, the incoming bit, and the two versions of the
front panel. Use r equal to the population of the due word. These 256
cases include both start modes since the start guard can only remove
a term. In each case the three entries at (0,0), (1,0), (1,1) are zero.
This test does not assume any bound on r from the early and late counts.

The lane price is therefore zero for each mask that passes its bit
guard, independently of all other state components. Summing over masks,
digits and positions still gives zero. The selector for c ≥ 5 can be
omitted, removing 1,246 of the 2,047 projected rank pairs at load six.
