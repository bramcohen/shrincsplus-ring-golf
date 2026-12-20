import Uniform2754ChainWarmProofTraceWideBits

/-!
UNTESTED draft (not built by the author).

Carry-free packing: a polynomial with coefficient list `cs`, evaluated at the radix
`B = 2^1024` (as `foldAge` does with `R = large`), has `Bits.part 1024 _ m = cs.getD m 0`
whenever every coefficient is `< B`.  Together with the (monotone) coefficientwise
description of `foldAge` this turns the packed integer statements (`sample`, `read`) into
coefficientwise statements.

* `evalL_part`: digit extraction for a coefficient list.
* `part_evalL`: the same for `Bits.part 1024` at radix `2^1024`.
* `evalL_mono`: evaluation is monotone in the coefficients (compared by `getD`).
-/

namespace WarmCore.Bits

/-- Evaluate the coefficient list `c0 :: c1 :: ...` at the radix `B`. -/
def evalL (B : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => c + B * evalL B cs

theorem evalL_part (B : Nat) (hB : 0 < B) :
    ∀ (cs : List Nat) (m : Nat), (∀ c ∈ cs, c < B) →
      (evalL B cs / B ^ m) % B = cs.getD m 0 := by
  intro cs
  induction cs with
  | nil => intro m _; simp [evalL]
  | cons c cs ih =>
    intro m h
    have hc : c < B := h c (by simp)
    have hcs : ∀ d ∈ cs, d < B := fun d hd => h d (by simp [hd])
    cases m with
    | zero =>
      simp only [evalL, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hc
    | succ m =>
      have hdiv : (c + B * evalL B cs) / B = evalL B cs := by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hc, Nat.zero_add]
      rw [evalL, Nat.pow_succ', ← Nat.div_div_eq_div_mul, hdiv, ih m hcs]
      simp

#print axioms evalL_part

theorem part_evalL (cs : List Nat) (m : Nat) (h : ∀ c ∈ cs, c < 2 ^ 1024) :
    part 1024 (evalL (2 ^ 1024) cs) m = cs.getD m 0 := by
  unfold part
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact evalL_part (2 ^ 1024) (Nat.two_pow_pos 1024) cs m h

#print axioms part_evalL

theorem evalL_mono (B : Nat) :
    ∀ (cs ds : List Nat), (∀ i, cs.getD i 0 ≤ ds.getD i 0) → evalL B cs ≤ evalL B ds
  | [], ds, _ => by simp [evalL]
  | c :: cs, [], h => by
    have h0 : c = 0 := by simpa using h 0
    have ht : ∀ i, cs.getD i 0 ≤ ([] : List Nat).getD i 0 := fun i => by simpa using h (i + 1)
    have ih := evalL_mono B cs [] ht
    simp only [evalL] at ih ⊢
    have h1 : evalL B cs = 0 := Nat.le_zero.mp ih
    rw [h0, h1]
    simp
  | c :: cs, d :: ds, h => by
    have hcd : c ≤ d := by simpa using h 0
    have ht : ∀ i, cs.getD i 0 ≤ ds.getD i 0 := fun i => by simpa using h (i + 1)
    have ih := evalL_mono B cs ds ht
    simp only [evalL]
    exact Nat.add_le_add hcd (Nat.mul_le_mul (Nat.le_refl _) ih)

#print axioms evalL_mono

end WarmCore.Bits
