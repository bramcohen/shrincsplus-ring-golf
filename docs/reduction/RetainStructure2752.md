# From the installed retain account to a binomial split

The pre-fee target is **1136 µG**. Use the
[refined grouped estimate](Uniform2754WorkerThreeGroupedPair2752.md)
with the second free selection priced by width and the empty rear
mask separated before taking the maximum. The conditional subtotal is

    1016.573717 + 117.578906 = 1134.152623 µG.

This leaves 1.847377 µG before the separate 0.123 charge. The
terminal number is a sufficient bound. Its comparison with the
installed account still needs the corrected admission rule. The
earlier allowance of 105.096406426 µG cannot be used here.

The structural proof uses the unpooled width and rear masks. The
arithmetic below works unchanged with the two refined comparisons.
It does not establish the numerical subtotal.

## Target

Use Joint2752.zRow with Joint2752.jointTable on the left of
Retain2752.row_le. On the right, groupedRow uses the same
widths, root mixture and seven initial transitions. The only
replacement is the last state function. The local target
LastScans is the comparison between Adjusted.pooled evaluated
on the joint table and grouped on every sound marked state.
It has no free choices of tariff, book, guide or cutoff.

In the local comparison retain the actual front and rear library
polynomials at both degrees. For a fixed number p of assignment
picks replace the cost kernel by its response at p. Sum its
contributions before taking a positive part. This is harmless
because an assignment has nonnegative weight. At last live count
c, write h=j+b. The input to the marked assignment has common
q−K−b, extra K−j and dark q−c. The first argument of sleepers
is h−c. In the last argument subtract the actual assignment hits
from recent. Of the i age-one positions, the ones not activated
at eight and not hit by the assignment contribute precisely l.
Thus the last argument is K+b−c+l−s. The dependence on the
split of the i−l hits has gone. This identifies response before
any pooling of masks or of c≥6. The limit in the rear lookup
uses blockLimit(h) exactly as in the terminal cell. The later
numerical comparison still has to bound these response values
using the grid fees.

## Three choices

In the following identity X is the list of rates on the older
positions and Y the list on the i age-one positions. Each pick
preserves the order of the survivors. A position of rate u is
either retained with weight one or selected with weight u.
For a function f of the two counts write

    D(0,f) = f(0,0)
    D(r+1,f) = D(r,(i,j) ↦ f(i+1,j)) + D(r,(i,j) ↦ f(i,j+1)).

Pascal's identity gives D(r,f) = ∑ₙ choose(r,n) f(n,r−n).
For two successive picks on one list, inspect the first position.
If unselected both times, it is retained. Otherwise it contributes
u times one of the two increments of D. Induction on the list
therefore replaces the two picks by one pick of r followed by
D(r,·), keeping the final survivor list. The same proof works for
arbitrary rational continuation values.

Interchange independent picks by distributivity. After choosing
at seven from X, the remaining X positions and all of Y can each
be picked twice. Apply the two-pick identity separately to these
lists. D(t,D(a,·)) on the sum of the arguments equals D(t+a,·)
by induction on t. The two remaining X choices can now be joined
by the same identity, giving exactly the two binomial splits of
[RetainGrouped](RetainGrouped2752.md). The number selected from
Y determines l and the final total determines p. Put the
assignment divisor 2048^p in the continuation, once.

## Deletion checks

For n ordinary assignment places write G for the number of bonuses
and m for the number of marked bonuses among them. Use word(n,G,m)
from RetainDelete with X=2^72. For y=min(n,G), z=min(y,m) this is

    (1+4X)^z (1+2X)^(y−z) (1+X)^(n−y).

Expanding by the marked and ordinary counts gives picks(n,G,m,r)
in degree r. At X=1 the value is at most 5^n ≤ 5^28 < 2^72,
so shifting and reducing modulo 2^72 gives the exact coefficient.
The check compares digits before multiplication by the deleted
rate. It requires no carry bound for that multiplication.

For each n=0,…,28 and G=1,…,28 consider 0≤m≤min(2,G). Delete
an ordinary bonus when m<G and a marked one when m>0. There
are 136 legal deletions at each n, including the cases G>n.
Checking every r=0,…,n gives 136·435 = 59,160 inequalities.
The number of checks at n=3 is 544 and at n=28 is 3,944.
The two marks suffice because the two surviving age groups had
at most one mark each. The meaning of the checks and why their
product pays for the reassignment of bonuses are given in
[Moving an old bonus](RetainGrouped2752.md#moving-an-old-bonus).

## Checking the arithmetic independently

The arithmetic imports Mathlib only. In `Uniform2752.Retain`,
`three` preserves the residual lists until the last selection and
`three_eq` evaluates the two splits by Pascal's identity. In the
`Retain2752` namespace, `mass_rates` identifies the resulting
weight of a fixed number of choices with the natural coefficient
`picks`. The proof of `read_picks` uses the bound at 1 and the
evaluation at the radix to recover that coefficient.

Import `Uniform2752RetainDeleteAll` and `Uniform2752RetainTransfer`
for the finite and symbolic parts together. The former gives
`Uniform2752.Retain.Delete.checked_all` by cases on n, using
one kernel decision per degree. The latter proves `transfer`
with a hypothesis `check n = true` supplied by that result.
It removes the marked bonuses first, then the ordinary bonuses.
Its Boolean argument includes the case where the starting tariff
already omits the age-three bonuses. Monotonicity handles that case
before the two deletion bounds are applied.

The isolated one-job sample builds at n=3 and n=28 took 15.39 and
14.93 seconds respectively, each below 840 MiB resident. The final
groups end at n=3,9,15,20,24,28. Their six compiler runs took 120.13
seconds combined, with a maximum resident size below 919 MiB.
The case split took 35.13 seconds and less than 1358 MiB. The
subsequent isolated build with all 65 arithmetic probes and cached
dependencies reported 1476 MiB peak, zero failures and zero private
imports. These are local wall times under shared load, including
module imports. They measure proof checking, separately from the
numerical contraction.
