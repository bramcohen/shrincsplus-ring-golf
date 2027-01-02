# Exact pair estimate at width 64, load four

**The apparent deficit comes from the ceiling. No parameter change is
needed. Candidate byte cost is zero.** This is a replay of the proposed
matrix, conditional on the physical estimate. It is not a Lean result.

The [reproducer](scripts/JointExactFour2752.py) reads the 52 selected
cases and the old numerators from their checked-in manifest. Use
InteriorFold.value with its exact slot exclusion, matrix split, advance,
and integer block ceilings. Retain the count compression, use the
strict-growth terminal (private false) and the shared sampled front
from Cheap.blend. Compute the 20-bit affine version separately. All 52
unsigned comparisons matrix ≤ affine ≤ book pass.

| Sum of numerators | Integer | Weighted ticks before handoff |
|---|---:|---:|
| X, old book | 248724531855505139086187862 | 1.2283199023472682 |
| Y, matrix | 232533349495025129002171573 | 1.1483601517446802 |
| A, affine | 232567571744246589622185448 | 1.1485291574696412 |

The common positive weight is W(2,4)/(64⁴·2²⁰⁰). Before rounding,
256X − 257Y = **3912409334787857452505998411**. After scaling the
net margin is **+0.07547396875983522** tick. The conservative affine
comparison has +0.07530430285626116 tick. Replacing the weighted price
by its integer ceiling 2 before multiplying by 257/256 yields −0.779492598
tick against the unrounded book. That last comparison is unnecessary.

Use the existing BookTests inequality on integers. The final rounding
is already paid in the book. The physical history hypothesis still has
to be proved at these rates, irrespective of this arithmetic margin.
