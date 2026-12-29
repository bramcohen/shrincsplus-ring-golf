# Independent terminal selection lists

The terminal selector in the [Walk bill](Uniform2754WorkerThreeWalkBill2752.md)
depends on the incoming bit and start flag, prefix count k, and the early
and late counts E and L. It can be checked independently of both the
window tail and the table prices.

At load six the [unpooled generator](scripts/RetainRawSupport62752.py)
gives the following nonzero list sizes before testing reachability of
individual inputs. Each degree c includes the three start modes and all
nonnegative triples k+E+L=c.

| c | lists | nonzero entries | maximum per list |
|---:|---:|---:|---:|
| 0 | 3 | 1 | 1 |
| 1 | 9 | 50 | 28 |
| 2 | 18 | 238 | 47 |
| 3 | 30 | 753 | 74 |
| 4 | 45 | 1780 | 115 |
| 5 | 63 | 3532 | 150 |
| 6 | 84 | 6556 | 200 |

For each d, s and m in that order compute the due word from the prefix
of m. Apply the bit and start guards, then emit (d,s,m,r) with the mask
weight if positive, where r is the due population. At an arbitrary
cell function, evaluating a singleton reproduces the weighted cell
and an empty list contributes zero. Summing over s and m by
concatenation gives the terminal row at d. Concatenating the four
rows gives the four-tag sum. This uses the original word m, so there
is no need to identify front rows that agree after removing a prefix.
