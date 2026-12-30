import Uniform2752InteriorBandPriceFour

/-! Digit windows at the original column width. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandPrice
set_option autoImplicit false
set_option maxRecDepth 10000

def window (z w j m : Nat) :=
  let step := fun i a => mx a (Nat.mod (Nat.shiftRight z (Nat.mul w (Nat.add j i))) (Nat.pow 2 w))
  let a := step 3 (step 2 (step 1 (step 0 m)))
  step 7 (step 6 (step 5 (step 4 a)))

theorem window_eq (z w j : Nat) :
    window z w j (highest z w j) = highest z w (j+8) := by rfl

def eightWindows (z w : Nat) :=
  let a := window z w 24 (window z w 16 (window z w 8 (window z w 0 0)))
  window z w 56 (window z w 48 (window z w 40 (window z w 32 a)))

theorem eightWindows_eq (z w : Nat) : eightWindows z w = highest z w 64 := by
  have step (j : Nat) := window_eq z w j
  unfold eightWindows
  rw [← step 56,← step 48,← step 40,← step 32,← step 24,← step 16,← step 8,← step 0]
  rfl

private theorem keep (z w n k : Nat) (h : k ≤ n) :
    highest (z % 2^(w*n)) w k = highest z w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [highest,highest,ih (by omega)]
    have e : w*n = w*k + w*(n-k) := by rw [← Nat.mul_add,Nat.add_sub_of_le (by omega)]
    have d : 2^w ∣ (2:Nat)^(w*(n-k)) := Nat.pow_dvd_pow 2
      (by simpa using Nat.mul_le_mul_left w (show 1 ≤ n-k by omega))
    have digit : ((z % 2^(w*n)) >>> (w*k)) % 2^w = (z >>> (w*k)) % 2^w := by
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,e,Nat.pow_add,
        Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ d]
    exact congrArg (mx _) digit

theorem extend_highest (z w n N : Nat) (h : n ≤ N) :
    highest (z % 2^(w*n)) w N = highest z w n := by
  induction N with
  | zero =>
    obtain rfl : n = 0 := by omega
    rfl
  | succ i ih =>
    by_cases e : n = i+1
    · exact e ▸ keep z w n n (Nat.le_refl _)
    have hi : n ≤ i := by omega
    have bound := Nat.lt_of_lt_of_le (Nat.mod_lt z (Nat.pow_pos (by decide : 0 < 2) (n := w*n)))
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w hi))
    have digit : ((z % 2^(w*n)) >>> (w*i)) % 2^w = 0 := by
      rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt bound,Nat.zero_mod]
    rw [highest,ih hi,mx_eq]
    change max _ (((z % 2^(w*n)) >>> (w*i)) % 2^w) = _
    rw [digit,Nat.max_zero]

def topDigit (z w n : Nat) :=
  let v := Nat.mod z (Nat.pow 2 (Nat.mul w n))
  if n = 1 then Nat.mod z (Nat.pow 2 w)
  else if n ≤ 8 then window v w 0 0
  else if n ≤ 64 then eightWindows v w
  else highest z w n

theorem topDigit_eq (z w n : Nat) : topDigit z w n = highest z w n := by
  unfold topDigit
  dsimp only
  split
  · subst n
    rw [highest,highest,mx_eq,Nat.zero_max]
    change z % 2^w = (z >>> (w*0)) % 2^w
    simp
  split
  · rename_i h
    exact (window_eq _ _ 0).trans (extend_highest z w n 8 h)
  split
  · rename_i h
    exact (eightWindows_eq _ _).trans (extend_highest z w n 64 h)
  rfl

#print axioms topDigit_eq
end Uniform2752InteriorBandPrice
