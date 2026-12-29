# Exact forward totals for loads seven through nine

The [integer replay](scripts/RetainExactNext2752.py) takes the load
as its argument. It applies the refined Walk bill in `Uniform2754WorkerThreeWalkBill2752.md`
directly to each width. Use the same [forward recurrence](RetainForward2752.md)
as at load six, changing the ordinary digit radix to $2^{16q}$.
The terminal degree cut is $q-2$ at seven and $q-1$ at eight and nine.
The short terminal word is shared across widths because the seventh
scale is always $(4096,1)$.

## Calculation

Write $U_b$ for the deck unit at block $b$ and $P_b$ for the
unscaled fresh columns. At the first block the ordinary list is empty.
For each block up to six, add $(U_1/U_b)P_b$ to the ordinary columns
arising from the previous output. This ratio is integral by the deck
recursion. For a column of total new count $n$ with retained count $k$,
apply the rank terms with multiplier
$D_b^{q-n} R_b^{q-k-n}$, where $D_b$ is the block denominator and
$R_b$ is 4080 at the first block and 23120 thereafter.
Combining equal output keys preserves the sum against every continuation.
Induction thus puts all six contributions over $2^{192}U_1$.

Let $S$ be the terminal dot product of those outputs and $J$ the
unscaled direct contribution. Put $F=U_1/U_7$ and write $A/B$ for
the positive width weight. For a proposed tick count $T$ the check is

$$
 S+FJ\le F\left\lfloor\frac{T 2^{192}U_7 B}{10^9 A}\right\rfloor.
$$

Multiplying by $A/(2^{192}U_1 B)$ gives the required bound. Separately,
the script takes the ceiling of the exact rational cost in ticks to
confirm that the specified integer is tight for this calculation.
Only the printed slack uses floating point.

## Results of the integer check

| Load | Width 16 | Width 32 | Width 64 | Smallest slack in ticks, rounded down |
| --- | ---: | ---: | ---: | ---: |
| 7 | 1563959 | 104190 | 844 | 0.09112 |
| 8 | 7884025 | 568936 | 4594 | 0.44763 |
| 9 | 30398747 | 2383077 | 19227 | 0.05798 |

These Python checks supply estimates and exact targets for the
formal proofs. At the last ordinary block, each width has 8,382,
15,254 and 25,646 output states respectively. In particular the
load-nine replay has 499,188 ordinary input terms at this block,
so a formal check can separate the column sums from the output
lists and verify each in consecutive pieces.
