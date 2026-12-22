import Uniform2754IncompleteD1SelectedPrice

namespace Uniform2754.D1.Fresh
set_option maxHeartbeats 3000000
set_option Elab.async false

def upperScale (u q : ℕ) := (u-1)^(28-q) * Nat.factorial 28 * 2^256

def upperCost (u q c cap : ℕ) :=
  cap * u^(28-q) * q.descFactorial c * (28-c).factorial

theorem upperScalePos {u : ℕ} (hu : 1 < u) (q : ℕ) : 0 < upperScale u q :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos _)) (by positivity)

theorem upperExact {u q c : ℕ} (hu : 1 < u) (hq : q ≤ 28) (hc : c ≤ q) (cap : ℕ) :
    selectedPrice u c q [] (fun _ => (cap : ℚ) / 2^256) * upperScale u q =
      (upperCost u q c cap : ℚ) := by
  have pu : (1:ℚ) < u := by exact_mod_cast hu
  have pos := basisPos (c:=c) pu (hc.trans hq)
  have base : basis u 28 c * (upperCost u q c cap : ℚ) =
      basis u q c * cap * ((↑(u-1 : ℕ) : ℚ)^(28-q) * (↑(Nat.factorial 28) : ℚ)) := by
    have fac : ((28-c).factorial : ℚ) * (↑(Nat.descFactorial 28 c) : ℚ) =
        (↑(Nat.factorial 28) : ℚ) := by exact_mod_cast Nat.factorial_mul_descFactorial (hc.trans hq)
    have rat : (((u:ℚ)-1)/u)^28 * (u:ℚ)^(28-q) =
        (((u:ℚ)-1)/u)^q * (↑(u-1 : ℕ) : ℚ)^(28-q) := by
      rw [Nat.cast_sub (by omega : 1 ≤ u),Nat.cast_one]
      conv => lhs; lhs; arg 2; rw [←Nat.add_sub_of_le hq]
      rw [pow_add,mul_assoc,←mul_pow,div_mul_cancel₀ _ (by positivity : (u:ℚ) ≠ 0)]
    rw [basis,basis,upperCost,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,←fac]
    calc
      _ = ((((u:ℚ)-1)/u)^28 * (u:ℚ)^(28-q)) * (q.descFactorial c : ℚ) *
          cap * ((↑((28-c).factorial) : ℚ) * (↑(Nat.descFactorial 28 c) : ℚ)) := by ring
      _ = _ := by rw [rat]; ac_rfl
  simp only [selectedPrice,bracket,if_true]
  rw [upperScale,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    div_div,←mul_div_assoc,div_mul_eq_mul_div,div_eq_iff (by positivity)]
  rw [mul_comm (2^256) (basis _ _ _),←mul_assoc (upperCost _ _ _ _ : ℚ),
    mul_comm (upperCost _ _ _ _ : ℚ) _,base]
  ac_rfl

#print axioms upperExact
end Uniform2754.D1.Fresh
