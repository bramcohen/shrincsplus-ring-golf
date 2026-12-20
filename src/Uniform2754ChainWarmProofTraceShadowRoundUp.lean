/-! Upward rounding to a multiple of `2^s` (UNTESTED).
The certificate stores upper-rounded numerators: every stored entry is `>=` the exact one and
exceeds it by less than `2^s`; with `2^(s+63) <= a` this is a relative error below `2^-63`.
Consumer: the rounded upper entries of the class recurrence (ShadowClasses, ShadowUpper). -/

namespace WarmCore.Intake.Shadow

/-- Round `a` up to the next multiple of `2^s`. -/
def upN (s a : Nat) : Nat := (a + 2 ^ s - 1) / 2 ^ s * 2 ^ s

theorem upN_ge (s a : Nat) : a ≤ upN s a := by
  have hd : 0 < 2 ^ s := Nat.two_pow_pos s
  have h := Nat.div_add_mod (a + 2 ^ s - 1) (2 ^ s)
  have hr := Nat.mod_lt (a + 2 ^ s - 1) hd
  unfold upN
  generalize 2 ^ s * ((a + 2 ^ s - 1) / 2 ^ s) = x at h
  rw [Nat.mul_comm ((a + 2 ^ s - 1) / 2 ^ s) (2 ^ s)]
  generalize 2 ^ s * ((a + 2 ^ s - 1) / 2 ^ s) = y
  omega

theorem upN_lt (s a : Nat) : upN s a < a + 2 ^ s := by
  have hd : 0 < 2 ^ s := Nat.two_pow_pos s
  have h := Nat.div_add_mod (a + 2 ^ s - 1) (2 ^ s)
  unfold upN
  rw [Nat.mul_comm ((a + 2 ^ s - 1) / 2 ^ s) (2 ^ s)]
  generalize 2 ^ s * ((a + 2 ^ s - 1) / 2 ^ s) = y at h ⊢
  omega

theorem upN_mono (s : Nat) {a b : Nat} (h : a ≤ b) : upN s a ≤ upN s b := by
  unfold upN
  exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))

/-- Relative error: if `2^(s+63) <= a` then `2^63 * upN s a <= (2^63 + 1) * a`. -/
theorem upN_rel (s a : Nat) (h : 2 ^ (s + 63) ≤ a) :
    2 ^ 63 * upN s a ≤ (2 ^ 63 + 1) * a := by
  have h1 := upN_lt s a
  have h2 : 2 ^ (s + 63) = 2 ^ s * 2 ^ 63 := Nat.pow_add 2 s 63
  have h3 : 2 ^ 63 * 2 ^ s ≤ a := by rw [Nat.mul_comm]; omega
  have h4 : 2 ^ 63 * upN s a ≤ 2 ^ 63 * (a + 2 ^ s - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  generalize 2 ^ 63 * 2 ^ s = z at h3
  rw [Nat.mul_add] at h4
  omega

#print axioms upN_ge
#print axioms upN_lt
#print axioms upN_mono
#print axioms upN_rel

end WarmCore.Intake.Shadow
