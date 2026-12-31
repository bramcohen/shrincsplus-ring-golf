# Constructing the rate word with no literals

Use Uniform2754.LateProduct.Fast and LateFormula2752. In particular
the new carry result is named diagonalCarry to coexist with the
executable diagonal. Define the word by a single traversal of its
digits, so the proof needs no transpose lemma or lookup bank.

```lean
def formulaCount (u b k d e : ℕ) (i : Bool) (r : ℕ) :=
  let o := decide (r%4 ≥ 2)
  let f := fun t => Raw.readRate (formulaRate u b e (d-e) i o t) k (r/4)
  if r%2 = 0 then f 0 else f 1 + f 2

def formulaDigit (u b k d : ℕ) (i : Bool) (p : ℕ) :=
  let L := 4*(k+d+1)
  let D := Dot.unit b (k+d)
  let x := formulaCount u b k d (p/L) i (L-1-p%L)
  ((x <<< 304) + D - 1) / D

def formulaBank : Bank := fun u b k d i =>
  Raw.digits (fun p => formulaDigit u b k d i p <<< (768*p)) ((d+1)*(4*(k+d+1)))

theorem bankOK {u b k d : ℕ} {i : Bool} (hb : b < 8) (hk : k+d ≤ 28) :
    RateOK u b k d i (formulaBank u b k d i)

theorem formulaValid : ValidRates formulaBank
```

For any position p below (d+1)L, p/L ≤ d and L−1−p%L < L.
Apply formula_read separately to tags 0, 1 and 2, using
k+e+(d−e) = k+d. By laneCap the ceiling is at most 2^425.
For positive D, ceiling(x/D) ≤ a iff x ≤ aD by Nat.div_lt_iff_lt_mul
at a+1. Taking a equal to the ceiling gives the reverse payment
inequality. The denominator is positive at every block.

Use sum_digits and the shift identity to obtain Alias29.Radix.encode.
DirectKernel.encode_lt proves the word length. For a charged lane r
at split e, let p = eL+(L−1−r). Its quotient is e and remainder
L−1−r. Apply read_eq and Alias29.Radix.extract at p and the ceiling
inequalities. The resulting RateOK is stronger than ValidRates needs,
since it works without width and block-zero restrictions.

This proves adequacy of an executable bank. The finite continuation
comparisons still need to use it at their actual arguments.
