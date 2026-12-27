# Three thresholds on 33 ordinary cells

Use one scalar root on **all 84 cells** and the empty aligned set.
Keep the [proved two-literal cell](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Uniform2752ColumnsScalarCell.lean#L160-L196) on 51 cells.
On the other 33, the following **99 inequalities are open inputs**.
Together they suffice for all three [ordinary columns](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Uniform2752Security2752.lean#L85-L90).
The arithmetic below checks their right sides and the resulting sums.

## 1. Exact targets

Write q = i.val + 1 and u = 16 · 2ᵏ. Take q = 9…27 at u = 16
and q = 12…25 at u = 32. Write W = [Moment.width](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/MomentGrid.lean#L13) = 39/50,
C = [Load.unitCap k](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Alias29HeavySum.lean#L7-L8) and
T(θ) = rd k i (ordFeeAt θ). For **each** row require

    T(0) ≤ C m,       T(39/200) ≤ C H₂,       T(39/50) ≤ C f.      (1)

The [rational table](scripts/Uniform2754WorkerThreeTargets.py) gives
q, u and the three numerators in order. Their common denominator is

    u^q · 2^244 · 40^(q−1) · (82 if u = 32 else 1).

To get (1) directly, run from this directory

    python3 -IB scripts/Uniform2754WorkerThreeTargets.py --targets

Each of the 33 lines has eight space-separated fields
`q u m H2 f Cm CH2 Cf`. The last three are the exact bounds in (1),
in reduced fractions. Equivalently, `targets()[q,u]` returns the triple.
This export is self-contained. Its SHA-256 with LF endings is
`21681331970c581e6595c0f157aac1cacf42b38984334700ad4b8206d4957316`.

For the origin of the numbers, use B from [Columns §3.1, equation (3)](Uniform2754WorkerThreeColumns.md#31-root-weights-and-interpolation).
Set E(r) = B(r) for u = 16 and E(r) = (15 B(r) + 67 B(r+1))/82
for u = 32. Then (m,H₂,f) = (B(0),E(14),E(16)).
The interpolation only selects the right sides. Both tiers use
W/4 and W in (1). C includes 4002 through [scale](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Alias29Heavy.lean#L29).
Apply 5713/4002 only in the column sums.

## 2. One root per cell

Copy [scalarCell](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Uniform2752ColumnsScalarCell.lean#L160-L196) with weight 1 on Unit, the
[uniform Bucket q law and score Z = C · ordinaryMass](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Uniform2752ColumnsScalarCell.lean#L35-L56), a = 1,
b = 0, t16 = W, st false and the same [zero data](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Uniform2752ColumnsScalarCell.lean#L141-L158).
Only L and its scalarLane proof change on the 33 rows. Use

    L(r) = m     for r < 14,
           H₂    for r = 14,15,
           f     for r ≥ 16.

By [fee1_eq and fee1_anti](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Uniform2752ColumnsScalarCell.lean#L58-L66), the single fee is T and
decreases weakly on nonnegative thresholds. The [threshold](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Uniform2752FinalPProductCellBounds.lean#L52-L53)
is zero at r = 0 and W · 2ʳ / 2¹⁶ otherwise. It is
[nonnegative everywhere and at least W from 16](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Uniform2752ColumnsScalarCell.lean#L116-L138).
For r = 14,15 it is W/4,W/2 respectively. Thus (1) gives
T(Th W r) ≤ C L(r) in each range, as required. There is no
nontrivial Product model or rootCost premise in this construction.

The [mean and fee readouts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Uniform2752FinalPProductAssemblyC.lean#L61-L63) are m and f.
Indeed [Phi](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Uniform2752FinalPProductCellBounds.lean#L110-L111) reduces to L(16−d).
In the [diagonal minimum](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Uniform2752FinalPProductCellBoundsB.lean#L86-L88), d = 0,1,2
give f, 2H₂/3, 4H₂/7. Each d = 3…15 gives m/(2−2⁻ᵈ) ≥ m/2,
and m/2 is itself a candidate. In all 33 rows
4H₂/7 < min(f,m/2), so d = 2 wins strictly. The other 51 rows
use [the original lanes](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Uniform2752ColumnsScalarCell.lean#L113-L114) and give min(fLit,mLit/2).

## 3. Sums

Multiply each readout by 10⁶ · (5713/4002) · commonPrice · C
as in [Columns §4](Uniform2754WorkerThreeColumns.md#4-adding-the-columns). All entries are μG, rounded up
separately after exact summation.

| Cells | Mean | Fee | Diagonal |
| --- | ---: | ---: | ---: |
| 33 from (1) | 27457.278252872 | 9385.596148620 | 6835.064009136 |
| 51 literals | 622.218472717 | 238.390634535 | 199.218994611 |
| All 84 | 28079.496725589 | 9623.986783155 | 7034.283003746 |

Add 30980811/151000000 μG once to fee, giving ≤ 9624.191954089.
At the [repair allowance of 10375 μG](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Uniform2752Security2752.lean#L101-L115) the resulting bounds are

    hm   ≤ 38454.496725589 ≤ 40000,
    hr   ≤ 19999.191954089 ≤ 20000,
    hc   ≤  7034.283003746 ≤  7046.28.

These use the [same repair rate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/48ca7919c5ec531e066d214244bad722a4a1357b/src/Uniform2752Security2752.lean#L47-L62) in mean and fee.
Diagonal has neither repair nor reserve. The high bound is separate.

Run the script without options for the column checks. Add
`--replay` to regenerate the triples from the public Product definitions
through [Columns](scripts/Uniform2754WorkerThreeColumns.py).
Both modes need the pinned Git objects. Neither evaluates T.
