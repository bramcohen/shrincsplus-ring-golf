# Three picks from one polynomial at 2,752

For each load q from 3 through 28, the [joint row](RetainJointPort2752.md)
satisfies **zRow(q−1) ≤ B(q)**, where B is the rational sum below.
Use the same unit 2^500, shared library and installed guide. This is a
paper bound conditional on the input identification and forward
expansion in [RetainDelta](RetainDelta2752.md). The change in the
first six transitions is just width pooling. The last two transitions
and the assignment now use a single choice of older positions.
No height, mask or lag is dropped at zero cost.

The numerical estimate is **1029.936213 µG** upward for the sum of B.
This **requires a new booking**. It does not prove the former 26
dyadic targets. With each row rounded upward to millionths the
calculation gives the following values.

| Quantity | µG |
|---|---:|
| Direct | 1029.936224 |
| Natural terminal allowance | 103.713903664 |
| Before fee | 1133.650127664 |
| Including the single fee | 1133.773127664 |

Thus test F = 1134 before the fee. The upper endpoints use the
arithmetic assumptions in RetainDelta. Neither an exact evaluation
of these rational sums nor a kernel timing is claimed.

## Early transitions

Use the notation of RetainDelta, with f,m,h the three marks. Do the
root and step one separately at each width, then add their output
weights by state. The marked root has only age one positions outside
the lit and free groups, so only free positions activate at step one.
From step two the lane books agree. Use the successive rates
16/15, 31/30, 481/480, 1, 1 for the free positions. Each is the maximum
over the three widths at that step. Increasing a rate increases every
coefficient of the activation polynomial weakly. All subsequent maps
are positive linear maps on state weights, so these five transitions
give a common upper distribution W at the input to seven.

For an implementation, at fixed lit count k, ages i,g and marks f,m,
first sum over age three c and its mark h the polynomials

    W(k,i,g,c;f,m,h) (1+4z)^h (1+2z)^(c−h) (1+Rz)^(q−k−i−g−c).

Here W denotes the current distribution and R the step rate. Extract
the unrestricted activation count e only after summing. The new
age three count depends just on g and its activations. Thus c,h do
not occur in the lane or the destination. This applies to steps
two through six.

## Moving an old bonus

Define P(N,G,M) as the generating polynomial on N rates obtained by
taking the first N entries of M fours, G−M twos and infinitely many
ones. Each entry a contributes 1+az. This includes G>N.

Deleting one of the G bonuses, of rate a, gives a polynomial P' with
**P ≤ a P' coefficientwise**. Indeed remove that entry from the
sorted list. If outside the first N there is no change. Otherwise
the first N entries retain the other N−1 factors and take one new
entry b≥1. Then 1+az ≤ a(1+bz). Repeating proves the result for
any number of deletions, including a marked bonus replaced by an
ordinary one when the list was full.

Use the older group in [the offset scans](RetainDelta2752.md#the-two-offset-scans).
After seven, U positions from age two survive with M marks and V
from the previous age three with H marks. Always retain V,H even
when the least mask bit is at least two. This weakly increases both
counts in the sorted list. At eight, select a subset of the U positions
with w marks and u ordinary positions. Among the other positions
select a subset of size a at unit rate. This expands the binomial
choosing a in that scan. Write N for the number of older positions
remaining after both selections. The old assignment polynomial is
bounded by

    P(N, U−w−u+V, M−w+H).

The two minima in the terminal rule are exactly the truncations in
P. Delete from V,H the positions in the size-a subset. The new list
is precisely the actual surviving positions with their own rates.
The deletion bound pays for the original polynomial by multiplying
by the rates of the deleted positions. Charge these rates **on their
step eight selection** instead of one. This proves domination for
each subset and each assignment degree. The U selections were already
charged their own rates. Positions from age one are separate and
are unchanged by this argument.

## One choice, three destinations

For the last two books use these two upper lanes.

* A(K,n,j,M) is the maximum over t=0,…,n of the sum of the two
  flag charges at nonempty mask M. The new flag cannot enter
  the final cell. The true charge at j=K vanishes.
* D(h,b,c,v) is the maximum over t=0,…,b of the final lane at
  second mask v. At c=6 sum the outputs 6 through h **before**
  taking the maximum. These have the same pulse and only y=0
  contributes. Set this bucket to zero for h<6.

Both maxima ignore how many activations came from age two.
Fix k,i and f at the input to seven. Use the polynomial

    T(z) = ∑_{g,c,m,h} W(k,i,g,c;f,m,h)
                 P(q−k−i, g+c, m+h).

The rates on the older positions are now identical whether chosen
at seven, eight or assignment. The selected subsets are disjoint.
Pick r positions with coefficient [z^r]T. Choose n of them for
seven, with n≤25. Of the i positions of age one let l survive.
Their coefficient is [z^(i−l)]P(i,i,f). Thus add

    choose(r,n) [z^r]T [z^(i−l)]P(i,i,f)

to G(K,n,d,l), where K=k+n and d=r−n+i−l. Use 0≤r≤q−k−i,
0≤n≤r and 0≤l≤i. There are d selected positions left, any b
of which can go to eight, with b≤25. This choice has multiplicity
choose(d,b), leaving p=d−b assignment picks. In particular, the
factor 2048^−p stays in the fee. No age one position can go to
seven. This bijection reproduces the enlarged sum with no product
of separate upper bounds for the numbers of selected positions.

## Contracting the price

For each K and 0≤j≤K put

    U(M,d,l) = ∑_n A(K,n,j,M) G(K,n,d,l).

Take 0≤d≤q−K, 0≤b≤min(25,d), h=j+b, p=d−b, L=q−K−d,
0≤s≤K−j. Use the fee vector F(s,p,y) in RetainDelta for M,v,K,h,
including p!/2048^p and excluding (K−j)↓s. If K≥5 **or** h≥6,
replace the front coefficients by their maxima over M at this K
and the rear coefficients by their maxima over v and all attainable
count keys at this q. Keep the two high flags separate and apply
the original degree test to each product. This increases the fee
termwise. In that region the fee is independent of both masks,
so use one lane with U summed over M and D summed over v.
Else sum the 15 by 16 lanes with their own fees.

Write E for forward shift divided by 2048 on the terminal vector
price(c,·). Define B(q) to be the sum over these indices and lanes
of choose(d,b) (K−j)↓s times

    ∑_{l,c,y} U(M,d,l) D(h,b,c,v) F(s,p,y)
        [(1+E)^(L−l) (1+4E)^(K−j−s+l) (1+8E)^(h−c) price(c,·)](y).

Here l≤L, c≤min(6,h), y≤s+p. At the pulse interpret the bracket
as the indicator y=0. The powers count unselected low, medium
and hot slots respectively. Their sum is q−p−s−c. Consequently
no argument exceeds q−c. All replacements were increases before
positive summation, proving the proposed comparison.

## Integer evaluation plan

There is no need for a thermal table indexed by four counts. Write
R_c(X) = ∑_{i=0}^{q−c} price(c,i) 2048^(q−i) X^(q−i). In each lane use

    U* = ∑_l U(M,d,l) (1+X)^(L−l) (1+4X)^l
    D* = ∑_c D(h,b,c,v) (1+8X)^(h−c) R_c(X)
    F* = ∑_s (K−j)↓s (1+4X)^(K−j−s) ∑_y F(s,p,y) (2048X)^y.

Then add choose(d,b) [X^q](U* D* F*) / 2048^q. In degree q the
shift order is i−y, so the net power of 2048 is y−i. For the
pulse R_6 has only degree q. Discard degrees above q. Cache U*
independently of b and v, D* independently of d,K and M, and
F* independently of d,b at fixed p and rear key. Alternatively
pack all s in the fee loop using [WarmSeries](WarmSeries2752.md)
with the keys here. Counting even structural zeros over q=3,…,28
gives 5,271,840 fine and 215,328 coarse triples before sharing.
This counts (q,K,j,d,b,lane) and includes neither input generation
nor a timing assumption.

For exact arithmetic clear positive denominators before packing.
At the first transition the factor (u−1)^n cancels against the
root weight since n≤q−lit. Use 64^q and the common denominator of
the three width weights, and a factor 2^500 per book. In steps
two through six multiply by the step rate denominator to power q
and 2^500 at each step. T and G require no new denominators. The
two remaining books each use 2^500. For the menus a push at one
degree uses at most 21 denominator bits and its share of the
rounded draw or repetition uses at most 32. A degree-a ticket
therefore admits denominator 2^(53a), also for the extra anchor
push. The fee has at most 2q ticket degrees and the additional
2048^p. R uses the common terminal denominator from
[Moments](Uniform2754WorkerThreeMoments.md). All these bounds
can be used with integer addition, multiplication and maximum.
For smaller words, at each positive sum choose a common dyadic
grid for its output vector and round each entry up once. Grids
for distinct cached vectors may differ. Align them by shifts
before adding, and compare with the same final cap again after
any such rounding. The numerical estimate below does not test
a particular fixed grid.

For nonnegative integer inputs the product of the three coefficient
sums bounds every digit in the untruncated product. Take a power
of two strictly larger as radix, evaluate the polynomials there,
multiply and extract digit q. Clearing the denominators and the
2048^q factor gives the stated rational. If multiplying two words
first, one may truncate after degree q provided the intermediate
radix also bounds that two-factor product, including when the
third factor vanishes. The formula uses only degree-q polynomials
in this final contraction.

## Reproduction

Generate the input files up through RetainLanes2752 as in
[RetainDelta](RetainDelta2752.md#reproduction), keeping all 26
loads in the menus file. Use the same binary64 environment and
strict rounding assumptions. From the repository root run

    S=docs/reduction/scripts
    c++ -std=c++17 -O3 -ffp-model=strict -ffp-contract=off "$S/RetainGrouped2752.cpp" -o "$B/grouped"
    "$B/grouped" "$B" > "$B/endpoints"
    python3 -I -B "$S/RetainGrouped2752.py" "$B/endpoints"

The [trial](scripts/RetainGrouped2752.cpp) uses the displayed
thermal sum directly. The [integer check](scripts/RetainGrouped2752.py)
checks 59,160 single-deletion coefficient inequalities independently
of the inputs. It compares the radix product to direct shifts on
429 synthetic cases, then sums hexadecimal endpoints as rationals.
The upward fine and coarse subtotals rounded separately to
millionths are 1017.380479 and 12.555735. A second numerical
expansion retaining the two activation loops separately with
the enlarged rates agreed to relative error below 5 × 10^−13
on all 26 rows. The deletion checks and endpoint sums do not
certify the floating point operations or the source tables.
