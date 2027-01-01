# The 75-pair interior certificate

For L.3.4.1 the target module is `Uniform2752InteriorPairAll75` and
the declaration has type

```lean
theorem pairBound_all_75 : PairBound fastJointKernel cs75
```

The definitions and the integer-to-rational bridge are in
`Uniform2752InteriorPairBridge2752` at `b85406219b`. The bridge
is required on the bundle before the certificate module can import it.
The bundle already contains the corrected `bookOf` source of
`6d36b31dc2`: the representative in the final radix class is 8,
with matching radix and lookup lemmas.

## Arithmetic for one row

For each `k : Fin 3` and `4 ≤ q ≤ 28`, take the numerator
`a` and positive denominator `b` from the existing
`weight_k_q` equality in `Uniform2752InteriorBandTicks_q*`.
Let `D = (16 * 2 ^ k.val)^q * 2^200`. The finite check to prove is

    a * pairY fastJointKernel k q ≤ cs75 k q * (b * D).

Prove the displayed closed integer inequality in the kernel,
using `decide +kernel` or a kernel-checked exact value and inequality.
Generated numbers may supply a candidate, and the proof still checks
the actual `fastJointKernel` at the corrected definition.
Apply `pairBound_of_nat k q a b` using positivity of `b` and the
weight equality. It gives the rational row for the dated kernel.
Rewriting `fastJointKernel_eq` at the target changes it to that
dated-kernel row.

## Coverage

Split `k.val` using its bound `k.isLt` and `q` using the two
bounds in `PairBound`. This gives three classes and 25 degrees
per class. In each resulting goal use the corresponding checked
row. The existing symbolic bridge then applies `exactSum_le_of_pairBound`
to the closed table. This enumeration checks all 75 rows even if
two rows have identical weights or ceilings.

## Inputs still to verify

The available `(2, 4)` probe at `b85406219b` predates the book
fix and its queued build was withdrawn. Reuse its statement pattern
and the stock weights. Validate every numerical inequality on the
corrected kernel. In particular, `fastJointKernel_eq` only equates
two kernels that share the same inputs. The physical source and
slice obligations must independently justify those inputs, including
the successful rounded-value branch. This certificate is limited to
L.3.4.1's stated numerical bound.
