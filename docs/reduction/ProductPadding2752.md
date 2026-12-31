# Two tests for the padding in a Product row

Work in Uniform2752ProductBorrow with the same opens as ProductPacked.
For a word X, test whether its first n base R = 2^144 digits are all v.

```lean
def rep : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 2^144 * rep n

def copies (X v n : Nat) : Bool :=
  decide (v < 2^144) && decide (X % ((2^144)^n) = v * rep n)

theorem copies_ok (X v n : Nat) (h : copies X v n = true)
    (i : Nat) (hi : i < n) : fieldAt 144 X i = v

def pads (x : Nat × Nat) : Bool :=
  copies x.2 x.1 4 &&
  copies (x.2 >>> (144*52)) (fieldAt 144 x.2 51) 20

def originalPads (x : Nat × Nat) : Bool :=
  (List.range 72).all fun k => decide (fieldAt 144 x.2 k =
    pairLane x (if k < 4 then 0 else min 48 (k - 3)))

theorem pads_ok (x : Nat × Nat) (h : pads x = true)
    (k : Nat) (hk : k < 72) : fieldAt 144 x.2 k =
    pairLane x (if k < 4 then 0 else min 48 (k - 3))

theorem pads_eq (x : Nat × Nat) :
    (pads x || originalPads x) = originalPads x
```

For copies_ok use fieldAt_eq and induct on the digit index, generalizing
X and n. Zero length contradicts the range. At length m+1 the residue
modulo R × R^m equals v + R × (v × rep m). Taking the remainder modulo
R gives v. Dividing instead by R gives (X / R) % R^m = v × rep m by
Nat.mod_mul_right_div_self and v < R. Apply induction to this quotient.

Below index 4 the first copies test gives the top. From 4 through 51
the lane index is k − 3, positive and at most 48, so the equality
is reflexive. For k ≥ 52 use the second test at k − 52 and the shifted
lemma to read the original word at k. The desired lane is 48, stored at
51. Hence a true shortcut makes every original equality true and the
disjunction is exact even for arbitrary input. Replace the last conjunct
of quickWell by this disjunction and rewrite by pads_eq in well_exact.

The numerical construction adds four low copies, the masked 48-digit
payload shifted by four places and twenty copies of its last digit
starting at index 52. The recorded bounds in ProductNative prevent
overlap. This shortcut covers 514,436 × 72 = 37,039,392 field equalities.
