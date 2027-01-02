# RP-2. What one endpoint inequality actually buys

Use g6elm's #629 proposal (8296047711) and the alternative splits in
JointReceiptFrontier2752. This is an estimate conditional on a common
page. No such page is assumed to exist for the installed recurrence.

## Sharp inequality

Fix a width u and loads n ≤ m in one block, 7 ≤ n ≤ m ≤ 28.
Write v = u-1, U_n = 2^(38n-151), and use P_n(k) for the nonnegative
opening coordinates of LateDirectCheck.opening. Suppose

    P_n(k) / U_n ≤ X(k) for every n in the block and k ≤ n,
    w(k) = choose(m,k) v^(m-k) X(k),
    sum_{k=0..m} w(k) ≤ B = Six.numerator(m) / U_m.

Here X is nonnegative. For a threshold 1 ≤ j ≤ m assume also
sum_{k<j} w(k) ≤ α B with 0 ≤ α ≤ 1. Then the opening at n is at most

    Six.numerator(m) / (2^38 v)^(m-n)
      * (α + (1-α) choose(n,j)/choose(m,j)).

Indeed let r(k) = choose(n,k)/choose(m,k), extending by zero for k>n.
It starts at 1 and the next ratio is the current ratio multiplied
by (n-k)/(m-k) for k<n. Thus the weighted sum of ratios is at most
r(j) times the total mass plus (1-r(j)) times the prefix mass.
Multiply by U_n / v^(m-n). This is the desired inequality.

For rational pages this is sharp simultaneously for all n. Put
α B at k=0 and (1-α)B at k=j, recover X by division by the positive
endpoint weights, and take P_n(k)=U_n X(k) at all present coordinates.
In particular with α=1 no improvement over g6elm's factor follows
from endpoint mass alone, even after aggregating the charges.
This witness does not claim an integer page reachable by the recurrence.

## Exact conditional prices

scripts/LatePrefixMass2752.py applies the bound, multiplies by the
actual directFee coefficient, and takes one ceiling per load. The
weight function already includes Load.unitCap and the tick scale.
For each width take the minimum over all last block starts, indexed
by the total number of blocks so far. Carry the previous width's
costs to the next width. This enumerates all contiguous partitions
without moving a block across widths. Keep q below 7 and both
other late components unchanged. For 24 and 25 blocks the α=1
extra costs reproduce 195974276 and 166991343 ticks.

Minimum late block counts in this model follow. The low blocks are
separate. The α=1 column requires no extra prefix bound. The other
columns are sensitivity tests requiring additional hypotheses.

| L cap | α=1 | j=1, α=1/2 | j=2, α=1/2 | j=3, α=0 |
|---:|---:|---:|---:|---:|
| 1326 | 25 | 24 | 23 | 21 |
| 1327.2 | 25 | 24 | 23 | 21 |
| 1350.9 | 24 | 23 | 22 | 20 |
| 1398.4 | 22 | 22 | 21 | 18 |
| 1445.9 | 21 | 21 | 20 | 17 |

At 1445.9 with no prefix improvement the best 21-block extra is
300486319 ticks, compared with 348617297 at 20. Inclusive endpoints
at width 16 are 11,13,15,16,17,18,19,20,21,22,24,26,28. At width
32 use 14,17,19,22,25,28 and at 64 use 20,28.

The α=0 scenario requires actual zero prefix mass, which would fail
even for one small positive entry. A pilot should first check the
endpoint condition on the coordinatewise maximum of the proposed
normalized pages. If it fails, no larger page can work for those
inputs. A scalar total for each page separately does not imply the
common condition. The certificate must still handle the complete
backward recurrence. These are budget comparisons, with no claimed
byte or runtime savings. The simultaneous F, J and Heavy choices
for the last four rows are those of JointReceiptFrontier2752.
