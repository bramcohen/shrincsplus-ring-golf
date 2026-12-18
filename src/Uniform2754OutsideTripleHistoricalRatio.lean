import Alias29ContactsDrawAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Historical
noncomputable section
set_option maxHeartbeats 1200000

theorem ratioStep (x : ℚ) (m : ℕ) (hx : 0 < x) (lo : (m:ℚ) ≤ x) :
    (1+1/x)^m ≤ (1+1/(x+1))^(m+1) := by
  have h : -2 ≤ -(1/(x+1)^2) := by
    have a : 1/(x+1)^2 ≤ (1:ℚ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have b := one_add_mul_le_pow h m
  have reach : 1 ≤ (1+(m:ℚ)* -(1/(x+1)^2)) * (1+1/(x+1)) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (by positivity : 0 ≤ x+2)]
  have enough := reach.trans (mul_le_mul_of_nonneg_right b (by positivity))
  have eq : (1+1/x)*(1+ -(1/(x+1)^2)) = 1+1/(x+1) := by
    field_simp
    <;> ring
  calc
    (1+1/x)^m ≤ (1+1/x)^m * ((1+ -(1/(x+1)^2))^m * (1+1/(x+1))) :=
      le_mul_of_one_le_right (by positivity) enough
    _ = _ := by rw [←mul_assoc,←mul_pow,eq,pow_succ]

theorem ratioMono (c : ℚ) (hc : 1 ≤ c) :
    Monotone (fun n : ℕ => (1+1/(c+n))^(n+1)) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [Nat.cast_add,Nat.cast_one,←add_assoc]
  exact ratioStep (c+n) (n+1) (by have := Nat.cast_nonneg (α:=ℚ) n;linarith)
    (by push_cast;linarith)

#print axioms ratioMono
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Historical
