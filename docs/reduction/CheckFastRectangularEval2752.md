# Rectangular evaluation lemmas for Alias29CheckFast

This is the paper subpart of RS-38 for `Alias29CheckFast.lean`. The proof can share the rectangular arithmetic while keeping the existing `trinom`, `fastPolyCoef`, its degree-six list recurrence, its fallback, and the public checker equalities. All operations below are on naturals. The proof uses the existing `summ` and needs no new imports.

## Block decomposition and digit recovery

For any sequence F, prove
```text
summ F (s + n) = summ F s + summ (fun i => F (s + i)) n.
```
Induct on n, using associativity in the successor case. Fix row stride W = 29 and let Q(i) be P(i mod W, i div W) when i mod W ≤ A, and zero otherwise. Assume A < W. For a full row at offset Wj, apply the split lemma with s = Wj and n = W. For i < W the quotient and remainder of Wj + i are j and i. The new summand is therefore P(i,j) times R to the power i + Wj for i ≤ A, and zero for i > A. Split this row again at A+1 and drop the zero tail using `summ_congr` and `summ_zero`. The full-row identity works at j = 0, since the initial prefix is empty. Induct on the number of rows to obtain `eval2D_eq_eval1R`. No partial-row induction is needed.

The digit statement can share the in-box and out-of-box cases. For P with all in-box coefficients below R, and a < W, it is
```text
coef (eval2D P A C) a c =
  if a ≤ A ∧ c ≤ C then P a c else 0.
```
Use block decomposition. If c ≤ C, then a + Wc < W(C+1), so apply `coef_eval1R` to Q, where each slot is an in-box value or zero. The row quotient and remainder identify that slot. If C < c, then `eval1R_lt` bounds the packed value by R to the power W(C+1), which is at most the divisor R to the power a + Wc. The division is zero before taking the remainder. The caller of `fastPolyCoef_eq` has a + c ≤ 6, which supplies a < W. The column hypothesis is essential. With A = 0, C = 1 and P(0,1) = 1 as the only nonzero entry, a = 29 and c = 0 read that same digit.

## Shift identities

Let E(P;A,C) be the existing rectangular evaluation. Define X(P)(a,c) as P(a−1,c) for a > 0 and zero otherwise. Define Y(P)(a,c) as P(a,c−1) for c > 0 and zero otherwise. Then
```text
E(X(P); A+1,C) = R * E(P; A,C)
E(Y(P); A,C+1) = R^29 * E(P; A,C).
```
For X, use `summ_shift_one` on each inner sum. The new index is a+1 and the power rises by one. For Y, use the same lemma once on the outer sum. The new index is c+1 and the power rises by 29. Move the common power through the sums by `summ_mul_left` or `summ_mul_right`. The shifts are equalities of integers evaluating finite sums. The width restriction is only needed by digit extraction.

For `eval2D_mul_pair`, let P₀ be P on the old box and zero outside it. Linearity of E follows from `summ_add` twice. On the enlarged box with both dimensions extended by one, the evaluations of P₀, X(P₀), and Y(P₀) are respectively E(P;A,C), R times that value, and R^29 times that value. For the two shift terms the extra inapplicable row or column is zero, and for P₀ both new boundaries are zero. This yields the evaluation of P₀ + w X(P₀) + w Y(P₀) as E(P;A,C) times `pair w`. Identify the three summands pointwise with their original counterparts using the existing boundary hypotheses. In detail, P needs the new right column and top row to vanish including the corner. X(P) needs the new top row at a−1 ≤ A and Y(P) needs the new right column at c−1 ≤ C. These are precisely `hA` and `hC`. The Y-only caller uses the same argument with only the top row extended, yielding `eval2D_mul_Y`.

For the repeated scalar bounds in `fastPolyCoef_eq`, apply `iter_stepN_bound` once in the form
```text
(∀ j, f j ≤ B^m) → w + 1 ≤ B →
  ∀ j, (Nat.iterate (stepN w) k f) j ≤ B^(m+k).
```
Monotonicity of natural exponentiation under the base bound gives the step factor B^k, then multiply by B^m and add the exponents. With B = 8065 and the same degree counts, apply the lemma in sequence for a1, a2, a3, b1 and b2. The convolution term estimate and the 720-bit bound can then follow the existing proof. This changes the derivation of coefficient bounds only.

## Scope

The four existing declarations `eval2D_eq_eval1R`, `coef_eval2D`, `eval2D_mul_Y`, and `eval2D_mul_pair` occupy 8,180 raw source bytes at `4898dcfc8`. This is the gross body under review. The generalized statements and the two shifts still require proof code. The `fastPolyCoef_eq` digit and scalar bound sites also become shorter if they use the general statements directly. RS-54 removed five axiom-print lines from this file and did not edit these bodies. Take any byte credit from a matched source measurement after transcription. The public equalities, fallback, and kernel reduction cost of the checker still need verification after the proof edits.
