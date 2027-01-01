# From word prices to the H2m matrix rates

Use the tariff fields of FirstCover at af03faba05 and the front
split of FirstMix at 7ffe19d081. No import from either branch is
needed. Slots are indexed by t=4z+a. Support is 11≤4+k+t, exactly
1024 < 2^(4+k)·2^t. For flag f take the ceiling of the maximum of
the four arrival numerators at group floor(f/2), in units of 1/32.
An unsupported turn is never a draw. For the mask toll use numerator
units 2^−88 and enforce unit price at j.

Apply the predicate on the original exact mask M: the bit at j
must be present when it belongs to the block, and the outgoing flag
must be twice the incoming flag plus the indicator of a miss strictly
after j through 35, reduced modulo eight. This test is unchanged by
a free turn. It is applied before erasing a free turn from the fee
product. A forced turn keeps the whole product and changes the
word law by installing the compulsory arrival. Thus summing
HeavyWordEntry.pay_bound against these nonnegative products gives
a bound for each of the three entry types, using one common
direction word b. Changing the word multipliers cannot harm the
bound after summing over masks.

For front masses H[0…6] in units of 2^−224 put normal equal to
H[0] plus Σ_{d=1…6} H[d]/2^(d+1). Each d contributes H[d]/2^i
to the free coefficient at j+i for 1≤i≤d and H[d]/2^(d+1)
to the forced coefficient at j+d. The latter two changes vanish
for slots ≤j, hence the whole change entry vanishes before the
first block floor((j+1)/4). At the head the existing localRates
adds normal times the ordinary entry. Together with the unchanged
nonnegative terminal guard these fields give MiddleBook.Rates for
the existing scalar comparison. The tariff numerators and their
physical contact bounds remain separate obligations.

## Lifting entry bounds without subtracting rounded prices

First set enhanced to false. For each direction b, the raw entry
then equals the ordinary bill summed over exact masks. This follows
from exact_eq and the cardinality of Positions on feasible entries.
On an infeasible entry both sides are zero. Hence for a fixed
timeline the exact scalar calculation does not depend on b.

Compare these exact rates to the requested tariff (which may also
be exact). The ordinary and change coefficients are nonnegative
and only increase, by raw_bound, termwise on front choices. Normal
and terminal guard are fixed. For nonnegative x,y and V,Z the pair
(Vx, Zx+Vy) is increasing in all four inputs. Induct along the
timeline, then multiply by the terminal guard. Apply this comparison
only on individual realized timelines inside the peak class selected
by route_value. Neither term of a difference of cumulative prices
is individually enlarged in this argument.
