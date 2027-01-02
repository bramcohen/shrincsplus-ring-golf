# What fits in the mask-table forecast

InteriorJointClosure §4.3 budgets under 350 KB for four mask books
and mentions 192 valid keys. Only **20** keys are needed by the
reference schedule. Explicitly spelling out even those twenty tables
in hexadecimal would exceed that budget. It is important to distinguish
definitions evaluating Core.masks from literal MaskTab results.

## Support

A site has positive numerator exactly when u·2^s>1024. The zero
branch of site is explicit. In the other branch basic≥q>0, and all
added terms are nonnegative, with positive scale. Hence the arrival
support does not depend on the flag or band cutoff. The first live
day is 7, 6 or 5 at widths 16, 32 or 64.

| book | four-bit support | possible distinguished days including none |
|---|---|---|
| 0 | 0 | none |
| 1 | 8 | none, 3 |
| 1 | 12 | none, 2, 3 |
| 1 | 14 | none, 1, 2, 3 |
| 2 | 15 | none, 0, 1, 2, 3 |
| 3 | 15 | none, 0, 1, 2, 3 |

In weights without a compulsory day, no distinguished day is used
only for zero arrivals, and positive counts use a supported day and
law index m−1. With a compulsory day the index is m. The core uses
m<5. In book 3 a compulsory operation is possible only in block 8,
days 0 or 1, since j+6≤33. Thus one can also omit the cells at
positive index for none, and at index 4 on days 2 and 3 in book 3.
A zero weight does not require a table lookup identity.

## Measured payload

Run python3 -I -B docs/reduction/scripts/JointMaskStorage2752.py.
The SHA256 covers stdout. Across 3540 pairs of packed mask and sum,
the positive integers require 2490737 B in ordinary whole-byte binary,
or 4991929 B using hexadecimal literals (0 for zero, 0x prefix
otherwise), before any delimiters. Charging only once per distinct
pair and dropping the unused indices above leaves 2363 pairs and
3607865 B of hexadecimal. This is an estimate of particular formats,
not a lower bound on compression.

The four existing CoreCheck profile rows alone take 323474 B by
JointWordLaw. They contain inputs to Core.masks and do not include
its outputs. For a compact source, use the 20 computed applications
to shared profile definitions, deriving the profiles from the
alphabet if necessary. A lookup proof can be by cases on book,
support and distinguished day with definitional equality on a hit.
Retain Option failure at the table level. This saves source bytes
but does not ensure reuse of kernel reductions across declarations
or shards. Kernel costs remain unmeasured here.

One further sizing correction is that the full schedule has 204
load/coverage pairs even after skipping slots 0,1. The largest count
per load is **11 at q=28**, exceeding the eight anticipated in §4.3.
This affects shared tariff budgeting only.
