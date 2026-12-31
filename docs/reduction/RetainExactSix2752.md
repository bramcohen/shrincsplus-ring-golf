# Exact forward snapshots at load six

[Replay](scripts/RetainExactSix2752.py) checks the three load-six prices in
[the Walk bill](Uniform2754WorkerThreeWalkBill2752.md). Run it with
`python3 -I -B docs/reduction/scripts/RetainExactSix2752.py`.
The script uses the same digit and tariff functions as the forward model.
It checks the arithmetic and supplies inputs for the Lean certificates.

For all three widths the counts agree. A column includes the early count
as part of its key. The last column of the table gives the largest bit
length of a merged coefficient across the three widths.

| Step | Ordinary | Fresh | Merged | Destinations | Bits |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 182 | 182 | 267 | 215 |
| 2 | 1469 | 861 | 1582 | 1405 | 403 |
| 3 | 12008 | 1435 | 3598 | 3558 | 610 |
| 4 | 34096 | 1435 | 4345 | 4164 | 837 |
| 5 | 40732 | 1435 | 4349 | 4168 | 1015 |
| 6 | 40816 | 1435 | 4349 | 4168 | 1181 |

Write D(b) for the product of stage denominators from b to the end.
An ordinary row keeps its integer coefficient. A fresh row at b acquires
the factor D(1)/D(b), an integer by construction. Thus after each step
the coefficient represents a mass with denominator D(1)/D(b+1).
Indeed, a new start has denominator one and the transition multiplies
the common denominator by D(b)/D(b+1). Equal keys can be added before
the transition because their outgoing coefficients are identical.

At step seven charge the terminal tariff to all ordinary outputs and
the final start scaled by D(1)/D(7). Multiply their sum by the width
weight and divide by 2^192 D(1). Rounding upward once in billionths
gives 218599, 13499 and 111 for widths 16, 32 and 64 respectively.

For the certificate, sort destinations by total degree and then by
state. Split the ordinary expansion at those boundaries and subdivide
long lists further as needed. Concatenation preserves expansion and
the sum against any test function, so the independent list checks
compose without an extra rounding allowance. The width-16 replay checks
the first two destination maps against the respective generators.

## Combining columns inside a block

For step three, the seven degree blocks of the preceding state list
produce 0, 2632, 3385, 3830, 1716, 410 and 35 ordinary contributions.
Sorting each block independently and combining equal columns leaves
0, 392, 614, 916, 573, 207 and 35 entries. This reduces the stored
ordinary input from 12008 to 2737 entries.

The sorting key packs four three-bit counts, two two-bit tags, two
flags and a three-bit early count. A collision cannot change the
weighted sum because the radix fold checks equality of the whole
column before merging. Each block must also show that the fallback
expansion is empty. Both properties compose under concatenation.
Apply the weighted-sum equality with the downstream per-column price
to substitute these shortened lists in the forward recurrence.

At steps four through six, degree two alone produces up to 13062
ordinary contributions. Split the input list before the next state
would take its block past 3000 contributions. For an input list X and
a split point n, concatenate the certificates for take n X and drop n X.
Their concatenation has source X by the take-and-drop identity.
No assumption on the split point is required for soundness.

## The seventh start

For the direct terminal contribution, enumerate states in order of the
four counts and then the three tags, using the same bounds as the
initial sum. Emit a singleton of weight equal to the stage-six prefix
mass when that mass is positive, and the empty list otherwise. Use an
incoming bit of false on the singleton. Evaluate it at the direct
terminal function with the seen bit forced to false. The empty case
contributes zero. In the singleton case, evaluation multiplies the mass
by exactly the direct charge. Applying the concatenation identity once
per loop gives the initial sum. This certificate is independent of the
ordinary destinations and can be checked before their prices are known.
