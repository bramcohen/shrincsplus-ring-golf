# Mix direct front tickets at each entrant count

Use [DirectFactorFees](DirectFactorFees2752.md), the variables of
[GroupedPair](Uniform2754WorkerThreeGroupedPair2752.md), and K<5,
h=j+b<6. There is a smaller fine contraction using at most K+1
left factors instead of fifteen. Keep the sixteen rear masks.
For the coarse part, materialize a common table per K across
all j,b. These changes require no extra rounding budget.

## Where to mix

Let α(n,m) be the integer charge at (K,n,j,m) on shift 32+8n,
and g(n,l) the grouped column at (K,n,p+b,l). For each n=0..K
put aₙ=∑ₘα(n,m), omitting zero totals. Write

    Lₙ = aₙ 2^(−32−8n) ∑_l g(n,l) (8+Z)^(L−l) (8+4Z)^l,
    xₙ = (∑ₘ α(n,m) x_m)/aₙ.

Use this xₙ for the **already pooled** front ticket coefficients,
separately in both regions. These are exact rational definitions.
Lₙ has denominator dividing 2^64 because K≤4. At this point no
left weight has been rounded upward after summation over n. In
the original left_rows the divisor 2^232 cancels against
2^(8(25−n)) to give exactly 2^(32+8n). Thus summing the Lₙ
corresponds to the sum over masks of the pre-ceiling left weights.

For a fixed fee digit write P(x,z) for the unrounded scaled
bilinear expression. Let Wₘ be the unrounded left polynomial
for mask m and Uₘ the old one with coefficientwise upward
rounding **before** the powers in Z. For each v,s,p, by
distributing first over n and then over the masks,

    ∑ₘ Wₘ P(x_m,z_v) = ∑ₙ Lₙ P(xₙ,z_v),
    ∑ₘ Wₘ = ∑ₙ Lₙ,     Wₘ ≤ Uₘ.

The first equality also holds for a digit independent of m
with constant value one in place of P. In particular it applies
to the bias itself. It generally fails for ceil(P).

## Sandwich

For each xₙ use P' from DirectFactorFees and add one at each
allowed digit. Since P≤P'≤P+1, the resulting weighted sum
dominates ∑ₘ Wₘ ceil(P(x_m,z_v)). That expression suffices for
the original source by [DirectGroupedTransfer](DirectGroupedTransfer2752.md)
before the optional left ceiling. Conversely the new sum is
bounded by ∑ₘ Uₘ (ceil(P(x_m,z_v))+2). All later factors are
nonnegative. Thus the same N+2J upper estimate holds. The
new comparison need not dominate N itself.

For the factor order bound M₀ use the original bounds on A.
The A formed with xₙ is their weighted average. In
[DirectOverlapShift](DirectOverlapShift2752.md) apply the
B+98 upward division to the base with denominator aₙ included,
then use the identical recurrence and digit scaling. No intermediate
division of the tickets is required. Store Lₙ scaled by 2^64,
and include those 64 extra bits in the fee product stride and
final denominator. Its unscaled sum over n is bounded by the
sum over the fifteen original Uₘ, even when some aₙ vanish.
This gives the same total coefficient bound. Separate partial
product checks are still needed.

## Reuse the coarse table

With the coarse masks already chosen, both tickets at fixed K
are independent of j and h. In particular the isolated rear
charge is already maximized over allowed count keys. For each
p≤q−K and s≤K compute the nonempty
fee as the sum of the products from DirectFactorFees over
d+w=p, including binomial weights and the single bias. For each
a=0..K form its full F* by multiplying each s≤a by the scale
polynomial and summing. The empty fee depends only on K,p
before its s=0 scale. For every coarse tuple apply the two
fee polynomials to their respective right columns and contract
their sum against the aggregate U. The same computation works
with the original per-digit ceilings if those are generated.
All high and low switches remain unchanged.

## Counts before sparse filtering

    python3 -I -B docs/reduction/scripts/DirectTicketMixture2752.py

SHA-256 of stdout with LF is
`83cffb87981ba55df061ebb3f5409738b663733063bf9ad1eadc196c089ed656`.
For each d,w with fixed s, both front order ranges contribute
exactly when d≤12<d+w and w+s≤12. Summing gives 260793
base products for the coarse table. There are 237315 scale
applications and 645984 final products. This counts the empty
fee as already scaled in the final application.

The fine front products go from 3719205 to 834662. The
mixtures require at most 530625 scalar times ticket-vector
products, then 537381 Pascal words including bases and
3900936 final digit scalings before removing empty orders.
The fine rear requires 1209264 applications, 75579 scales,
and the last pairing uses 247947 products. For the rear the
same mixture trick on survivor counts would use 279563
applications but up to 1989568 extra ticket weights. Hence
these counts support keeping the rear separated unless the
extra weights can be applied very cheaply.

The main product count with the front mixture and coarse reuse
is 3511544, excluding mixture setup, digit operations, creation
of inputs, additions and scale constants. This is an operation
model. It supplies neither the actual kernel timing nor a proof
that the retained resource allocation fits.
