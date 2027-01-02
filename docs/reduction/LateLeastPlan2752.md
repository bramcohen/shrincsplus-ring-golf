# Generating the weighted late witnesses

This is a companion to [LateLeastFrame2752](LateLeastFrame2752.md).
Use the original high-load direct cells and the original incomplete
price. This alternative does not identify projected mass with
direct mass or extend a selected class.

## Input and output of one step

Use the group factors and the definitions in
[Uniform2754WorkerThreeLateProjection](Uniform2754WorkerThreeLateProjection.md).
At a group with maximum load M and date j, start with Table.last
and previous ratio one. Descend from t=j to zero. Store only
the integer excess and tail proposed for each step, or compute
them by Uniform2754WorkerThreeLatePlans.propose. In either case
retain checkGrowth. For each allowed key (k,p,d,f), put
y=M−k−2p, e=excess/65536 and take q(x)=a+bx+cx² from
Frame.full y at the current successor table. Choose v by rounding
the following quantity upwards using the original 53-bit mantissa,
8-bit exponent and base unit 2^−160.

    max(0, max_{0≤x≤y} q(x) / (1 + x e + choose(x,2) e²))

The maximum is over integers. Clear denominators before comparison.
The denominator is positive. Thus the residual

    r(x) = (v−a) + (v(e−e²/2)−b)x + (ve²/2−c)x²

is nonnegative at all required integers, including the endpoints.
For nonpositive quadratic coefficient the endpoint tests suffice.
For positive coefficient take the first i in [0,y) with
r(i+1)−r(i) ≥ 0, default y. Consecutive differences increase, so
both adjacent slope tests of Poly.check hold, omitting the missing
neighbor at either endpoint. The i field fits in seven bits since
y≤28. Fail if the mantissa and exponent cannot represent the
rounded value. The script checks representability for every step.

This gives a deterministic generator for the 42 possible fields
of Recipe.data, zero on unused keys. Use Recipe.grid and nextRatio
even at the entering step. Reify only the resulting integers.
Stage.step still verifies Recipe.check, including growth, separately
at each step. A bound at one load does not validate another load's
receipt. Generate the rational maximum over profiles afresh at
each of the 447 loads with its own opening cap and ceiling. Keep
packedReceipt, sharedCharge, full projected key coverage and the
original small-load zeros. Reallocate the projected total before
invoking the outer inequality. An old per-key maximum need not hold.

## Replay

Run python3 -I -B docs/reduction/scripts/LateLeastPlan2752.py from
the project root. The price bank is read from 23bac3640, decoding
its base-89 integers. The script uses the exact producer under
docs/reduction/scripts, checks all keys and evaluates 64992 profile
comparisons per schedule. For the reduced schedules split dates
32–35 at widths 16 and 32 as listed and give every other pair just
endpoint 28. Use the factors at each right endpoint.

| Endpoints or schedule | Plans | Stages | Cell checks | Native candidates | Projected ticks |
|---|---:|---:|---:|---:|---:|
| original groups | 50 | 1762 | 36984 | 848952 | 89133172 |
| 20,24,28 | 40 | 1428 | 29832 | 703584 | 118059891 |
| 22,28 | 32 | 1152 | 24024 | 587880 | 175253352 |
| 28 | 24 | 876 | 18216 | 472176 | 725953992 |

The 50-group result is an independent regeneration of the published
price. It overlaps the w21 weighted route and the mantissa trade.
No extra credit for either. The 24-plan choice costs too much under
the existing suggested splits. At the published direct limit
723609753, incomplete 384789314 and tight J = 4271/2, the unchanged
balance with F=1136 leaves L≤1440. For each schedule L is at most
(723609753 + 384789314 + projected ticks)/2^20. The first three
schedules satisfy this test. The old outer bound therefore survives
**if** the tight joint supplier is available and this slack has no
other user. Otherwise use the actual incremental ticks in the
joint budget. The original 50 groups need no additional slack.

This is a producer proposal. No assumed agreement between stage
calculations is a theorem premise. Recheck all generated values
through the original kernel tests, and transport their sums using
the same argument as weightedLateTicksAt with the updated constants.
Remaining risks are executable arithmetic for growth and rounding,
peak memory at generation, kernel reduction of the group records
and the integrated cost of the replacement proofs.

## Optional faster producer

For the objective q(x)/D(x) above the sign of the next difference
is the sign of

    q(x+1) D(x) − q(x) D(x+1).

This polynomial has degree at most two because the degree-four
terms cancel and the two degree-three terms agree. It is enough
to compute the coefficients with a common positive denominator,
then split [0,y−1] at the sign change of the affine first difference
of this polynomial. Each piece is monotone, so a binary search
finds the endpoints of its nonnegative run, including ties. Test
the ratio at 0 and y and at x+1 for each last nonnegative x of a
run. Every interior maximum is at the end of such a run or ties
an endpoint. This avoids rational division at every x. At y=0
use just zero. The cost table conservatively uses the full scan.
