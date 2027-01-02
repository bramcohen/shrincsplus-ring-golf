# RP-2. Share positive coefficient rows within a page

Fix n, width, block and the deck. Use the exact
quotient test and shaped states from
LateDirectQuotientEnvelope2752 and
LateShapedUpperCertificate2752.

## Two further exact groupings

In a low summand with total d = e+l, set j = k+d.
The next lookup depends on (j,o,a,s) through
depth, shift and Badges.raise a. The channel
a in Fin 3 therefore has two successor classes
0 and {1,2}. Combine the exact nonnegative
coefficients of channels 1 and 2 before
multiplying by the page value. If s > 10,
the lookup is pool o s, so both the channel
and j can be dropped from that part of the
successor index. These changes use equality
of the looked-up value and distributivity.
The available coefficients still include all
three original channels.

For a fine state let f = n−k−x−y−z.
The finite rate list depends on the following
parameters under the shaped-state conditions.

| Age | Parameters determining rates |
| --- | --- |
| 1 | z, f |
| 2 | y, ty on y > 0, z, f |
| 3 | y, ty on y > 0, z, tz on z > 0, f |

These follow directly from rates and
Packed.detail. A length-zero cohort ignores its
tag. The old first tag tx is absent from all
three rate expressions. Fixing these parameters,
the input bit and k fixes the complete grouped
coefficient vector, since the deck, width,
cut and scale are fixed. This statement is about
coefficients. The successor may still use tx.
For a given coefficient group, evaluate the
vector once and check all of the group's state
rows against the next-page ticks. A row check
uses no values from its own page. Consequently
the order within that page can follow coefficient
groups and the vector can be discarded afterward.
There is no need to save a page-wide bank of
large integer coefficient vectors.

## Paper kernel count

For non-opening blocks define
J(k,x) = min(10, n−x). The proved low transition
bound gives k ≤ j ≤ J(k,x), and 0 ≤ s ≤ j.
After grouping the channel there are at most

    4 · Σ_{j=k..J(k,x)} (j+1)

value multiplications in a fine row. The factor
four accounts for the two output bits and two
raised tag classes. The bound is zero when
J(k,x) < k. A single suffix row has at most
264 such multiplications. This leaves out the
cost of constructing the coefficients.

For q=28 the stated shaped family has 17,272
fine rows per shared suffix page. Summing the
displayed bound over the choices of age, k,
x, y, z and tags gives 4,322,928 per page.
There are eight continuation pages in the
shared suffix, since page 10 is terminal.
There are at most 173,184 per page at block one
and three widths. In the opening, bound each
j by 4·(min(j,10)+1) fine destinations and add
2·(28−10) pooled destinations once per source.
Over 29 origins this gives 19,304 per width.
These sum to a loose 35,160,888 low products
for the three-width q=28 control. Zero terms
and further equal successors can reduce it.

Grouping by the stated rate parameters, input
bit and k gives at most 7,804 coefficient
groups on each suffix page. The same bound
summed over these groups gives 1,951,792
coefficient positions before omitting zeros.
That count is for construction and storage
reuse. The per-row continuation checks can
still multiply by different page values.
A kernel cost estimate still needs positivity
counts, bit lengths and reduction cost of the
cohort coefficients. The grouping preserves
the exact proof bounds and spends zero μG.
