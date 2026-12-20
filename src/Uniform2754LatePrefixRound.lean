import Uniform2754LatePrefixFoldLaw
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Arithmetic of the integer prefix fold. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

theorem choose_eq (n i : ℕ) : choose n i = n.choose i := by
  induction i with
  | zero => simp [choose]
  | succ i ih =>
    unfold choose at *
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        ←Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos i)]

theorem ceilDiv_spec (a : ℕ) {d : ℕ} (hd : 0 < d) :
    a ≤ ceilDiv a d * d ∧ ceilDiv a d * d < a+d := by
  have h := Nat.mod_add_div (a+d-1) d
  have e := Nat.mod_lt (a+d-1) hd
  unfold ceilDiv
  rw [Nat.mul_comm]
  omega

theorem ceilDiv_bound (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (a : ℚ) / d ≤ (ceilDiv a d : ℚ) := by
  apply (div_le_iff₀ (by positivity : (0:ℚ) < d)).mpr
  exact_mod_cast (ceilDiv_spec a hd).1

theorem fixed_bound (a b : ℕ) {d : ℕ} (hd : 0 < d) (hb : 0 < b) :
    (a : ℚ) / d ≤ (ceilDiv (a*b) d : ℚ) / b := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (ceilDiv_spec (a*b) hd).1

theorem initial_bound (u n k : ℕ) (hu : 0 < u) :
    (n.choose k : ℚ) * ((u-1 : ℕ) : ℚ)^(n-k) / (u : ℚ)^n ≤
    (ceilDiv (2^256 * choose n k * (u-1)^(n-k)) (u^n) : ℚ) / 2^256 := by
  rw [choose_eq, Nat.mul_assoc, Nat.mul_comm (2^256)]
  exact_mod_cast
    fixed_bound (n.choose k * (u-1)^(n-k)) (2^256) (d:=u^n) (by positivity) (by positivity)

theorem emit_bound (a d p : ℕ) :
    (a : ℚ) / 2^d * ((p : ℚ) / unit) ≤
      (ceilDiv (a*p) (2^(d+48)) : ℚ) := by
  rw [div_mul_div_comm, unit, pow_add]
  exact_mod_cast
    ceilDiv_bound (a*p) (d:=2^d*2^48) (by positivity)

#print axioms choose_eq
#print axioms initial_bound
#print axioms emit_bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
