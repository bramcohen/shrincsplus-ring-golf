# Upper interpolation for the oldest Walk age

This sharpens upward rounding of z to a single representative. It
also handles the kink from the age budget in the terminal cold
price. Use the definitions of [WalkBill](Uniform2754WorkerThreeWalkBill2752.md).
No change to the terminal hot lanes or tariffs is required.

## Chords and the clipping correction

Fix everything except z, in particular y,ty,tz. Write d=q−k−x−y.
Let r=0,1,2,1 for tz=0,1,2,3 respectively. Keep z≤a=max(r,h)
and z=d unchanged, for an integer h≥0. At a<z<d replace the
ordinary step by the mixture of its values at a and d with
weight (z−a)/(d−a) on d. All old flags then fit at a.

Indeed for fixed e,l the admission coefficient A(z) is extracted
from a fixed nonnegative product times

    B^(z−r) F^(d−z),   B=1+v(E+H), F=1+num(E+H).

Its first and second forward differences have extra factors B−F
and (B−F)² respectively after removing one and two F factors.
They are coefficientwise nonnegative because num≤v. Thus A is
increasing and discretely convex. For an increasing sequence of
first differences, the mean over the initial z−a differences is
at most the mean over all d−a, proving the chord bound. No other
factor of the ordinary transition or the successor depends on z.

At block seven with n=e+l use the larger weight

    b = min(1, (z−a)/max(1,d−n−a))

on d, on the entire summand including both cold price and admission.
For d-group indices 2 and 3 the cold price is already independent
of z. For the remaining indices put N=q−k−x−n and D=d−n, here
using signed subtraction. If D≤a, the sets of feasible flags are
fixed on the interval because z≥r, and the clipped z count is
max(D,number of z flags), independent of z. In this case b=1.

Otherwise, for a≤z≤D there is no clipping. Every feasible cold
flag choice gives a fixed nonnegative product times

    (1+U+2V)^(z−j) (1+U+V)^(D−z)

for j selected z flags. Its coefficients are increasing and convex
by the same difference argument. A coefficientwise maximum over
the same choices satisfies the same chord inequality by bounding
each endpoint by its maximum. From D onward every choice remains
constant, since j≤a<D. This proves that each cold price C(z) lies
under the chord of C(a), C(d) with weight b. In all cases A(z)
also lies below its chord with weight b by monotonicity.

For the product, the difference between the weighted mean of the
two endpoint products and the product of the two weighted means is

    b(1−b)(A(d)−A(a))(C(d)−C(a)) ≥ 0.

Thus two prices suffice even though their cold and admission
dependences clip at different indices. Keep the original ceiling
inside each endpoint tariff. In contrast, using the ordinary weight
for both chords is in general false. With no flags, y=0, d=2, n=1
the cold V coefficient at z=0,1,2 equals 1,2,2. The midpoint
would give only 3/2.

At stages one through six both endpoints have the same successor
for each outcome. At seven there is no successor. Backward
induction therefore proves the upper comparison for every start.
The replay rounds each of the two weights independently **up**
on a 54-bit grid. The factors need not sum to one after rounding.

For each fixed context through stage six only the total weight and
first z moment of the intermediate states are needed. At seven
use prefix sums of these two statistics through D and the total
weight above D, for each n. This follows by expanding the linear
weight before dyadic rounding. For a proof using these statistics
use the exact rational mixture and round the aggregate shares up
once. The resulting upper sum is bounded by the separate dyadic
roundings on integer input masses.

## Two other comparisons

For the filled model, z≥h is replaced by d with its tag unchanged.
Every added age-three position replaces a spare with a larger
factor, and extending a tag-two singleton can also add a badge
of weight two. The cold y count for each old flag choice remains
unchanged and additional ordinary z positions replace free factors.
The next state does not depend on z. This proves domination even
when h=0 and r>0 by keeping all the original mark choices.

The count model modifies [AgeTail](SourceAgeTail2752.md). At total
t=k+x+y+z≥h keep T=y+z. Use its sorted upper admission list up
to T instead of M=q−k−x and M−T spares. Use y=z=T as cold upper
limits, and take min(T,M−n) as the new age three. The representative
total becomes min(q,t+n), so the tail remains closed. Relate states
with actual y+z≤T. Their badges are covered in sorted order, and
any extra positions in the list replace spares. In the cold group
any ordinary z positions lost to the enlarged y count are replaced
by dominating y factors. More explicitly for j z flags and budget
N the new Y=min(T,N−j) is at least the old Y, and Y+Z=min(Y+T,N)
is at least the old total. The old z flags fit at Z. The next
combined count is bounded by x+min(T,M−n) and the old tag order
is preserved, proving the same induction as for AgeTail.

## Checks and scale

Use [SourceAgeTail2752.py](scripts/SourceAgeTail2752.py) with load
12 and the respective options below. The upper costs are differences
from the baseline of 0.599609169 µG after the three width ceilings.

| Model | h | Excess µG |
|---|---:|---:|
| filled | 2 | 0.252327152 |
| filled | 3 | 0.019802449 |
| filled | 4 | 0.001360664 |
| chord | 0 | 0.070446956 |
| chord | 1 | 0.011219274 |
| chord | 2 | 0.000966362 |
| chord | 3 | 0.000059586 |
| chord | 4 | 0.000003457 |
| count | 8 | 0.010338590 |
| count | 10 | 0.000135077 |

The respective SHA-256 values of the raw upper replays are

* `12 0 1 2 3 4 5 6 7 --model filled` gives
  `e8816c44c9b9586d6826c2e74ad33a707ab02c04f0c85340210fb4e8086d3944`.
* `12 0 1 2 3 4 --model chord` gives
  `1ea88ac4296080ca08065a1b6220886e357cb060708d82f9b22e7459aba58358`.
* `12 0 2 4 6 8 10 --model count` gives
  `1b456462dbfca38f1112f7f8ad39604d1fd498752e7e6e0dd56a3268c6080ecf`.

At q=28,h=2, summing the number of legal endpoints z≤a or z=d
over k,x,y and tags gives 659057 keys per mode versus 1700357.
At 0.1 ms per key that still projects to 66 s per mode, width and
stage at this load alone. Estimate 20–45 kB of source for the chord
proof and 10–25 kB for prefix statistics apart from the evaluator.
This reduction alone is insufficient. The three experiments are
separate upper bounds. Their individual excesses cannot be added
to infer the cost of a composed approximation.
