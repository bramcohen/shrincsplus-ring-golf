# Exact integer budgets for a padded Late step

In Uniform2754.LateBlockFold use the existing Bank, Block and Window.
Test one undivided total against a padded cap. This permits breaking
the sum into subranges with no per-range rounding.

```lean
theorem pad_iff (P D pad cap : ℕ) (pos : 0 < D) :
    cdiv P D + pad ≤ cap ↔ pad ≤ cap ∧ P ≤ (cap-pad)*D

def numerator (bank : Bank) (B : Block) (F : Vec Window ℕ) (w : Window) :=
  ∑ a ∈ range (B.cut w + 1), ∑ e ∈ range (a+1),
    B.arrive w e (a-e) * B.factors w a * thin bank B F w e (a-e)

theorem late_iff (bank : Bank) (B : Block) (F : Vec Window ℕ)
    (w : Window) (cap : ℕ) (pos : 0 < B.den) :
    lateKernel bank B F w ≤ cap ↔
      B.pad ≤ cap ∧ numerator bank B F w ≤ (cap-B.pad)*B.den
```

If pad exceeds cap both sides fail. Otherwise put n = cap−pad.
The rounded test becomes (P+D−1)/D < n+1. By positivity of D this
is P+D−1 < (n+1)D, equivalent to P ≤ nD. Apply this equality of
predicates at the displayed numerator. Do not erase the denominator
hypothesis. At D=0, P=1, pad=cap=0, totalized division accepts the
left side but the right side fails. With pad=1, cap=P=0 and D=1 the
product test alone also gives a false positive. The existing proof
for states outside the menu remains required. There is no μG change.
