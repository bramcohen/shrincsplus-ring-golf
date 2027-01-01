# Regenerate the 1,024 OutsideTriple edge values

In Uniform2754OutsideTripleEdgeTable use the same token menu, value
at 1024, skip coefficients and inequality. Work backwards. For
i = 4 through 9 put t = 2^(9−i). The first x is floor((b+t)/(2t)).
Then 2t(x+1) > b+t implies (2x+1)t > b. All larger x also advance,
and clipping at 1024 preserves strict progress for b < 1024.
At the last x, 2tx ≤ b+31+t, so nextPos ≤ b+31+2t ≤ b+95.
Only the next 95 values can matter.

Use fresh names outside the noncomputable section for the proposal,
implementing the same formula with natural subtraction for the lower
endpoint, including x zero. The actual checker still uses the original
integer definition. Before b, the packed word has the proposed value
at b+1 in the least significant field. At the first step this is base.
Extract successor j at offset j−b−1. Add the weighted terms and round
up *once* after summing. Prepend that result in 171 bits. For positive
D the exact arithmetic fact is

```lean
theorem ceiling_pay (P D : ℕ) (h : 0 < D) :
    P ≤ D * ((P + D - 1) / D)
```

Use the quotient and remainder of P+D−1 modulo D. Since the remainder
is at most D−1, subtracting it leaves at least P. Here D = 13^36·2048².
Induction on the number of prepends identifies all suffix values
provided the proposed fields fit. The generator verifies the fit
separately. Materialize the complete packed word as a proposed numeral
and supply block i by extracting 32 fields at offset 32i. Leave value,
checkRow, all chunk statements and proofs as before, so no trust in
the proposal or additional proof premise is needed. Retain a check
of value 0 against 1001573581218878 to pin the downstream price.
The original threshold, menus, return argument and exceptions stay
unchanged. This costs zero μG when the checks hold.
