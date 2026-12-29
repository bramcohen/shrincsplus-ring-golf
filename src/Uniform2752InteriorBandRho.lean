import Uniform2752InteriorBandLifts

/-! The age-eight ratio dominates every interior column. At
offset ten only the far endpoint can reach the allowed destinations. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
open scoped Classical
set_option autoImplicit false

variable {i d n : ℕ} {x y z : ℤ}

def rho (n : ℕ) : ℚ :=
  if n = 10 then 0 else 2^(n-12) * (2^(20-n) - 1) / 511

theorem rho_nonneg (n : ℕ) : 0 ≤ rho n := by
  unfold rho
  split
  · exact le_rfl
  exact div_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) (by norm_num)

theorem ratio (eq : n = i+d+2) (lo : 11 ≤ n) (hi : i ≤ 8) (lag : d ≤ 9) :
    (2:ℚ)^(10-d) - 1 ≤ (2^(i+1)-1) * (2^(20-n)-1) / 511 := by
  have x : (2:ℚ)^(10-d) ≤ 2^(i+1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have y : (2:ℚ)^(20-n) = 2^(10-d) * 2^(8-i) := by
    rw [← pow_add,show 10-d+(8-i) = 20-n by omega]
  have z : (2:ℚ)^(i+1) * 2^(8-i) - 1 = 511 := by
    rw [← pow_add,show i+1+(8-i) = 9 by omega]
    norm_num
  have p : (1:ℚ) ≤ 2^(8-i) := one_le_pow₀ (by norm_num)
  rw [le_div_iff₀ (by norm_num),y,← z]
  nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr p)]

theorem ten (eq : 10 = i+d+2) (lo : 0 < x) (hi : x < size i)
    (dest : 1536 ≤ y ∧ y ≤ 2048) (hit : reaches (1024+x) (d+1) y) : False := by
  obtain ⟨z,a,b,e⟩ := lift hit
  have g := interval (d := d) (z := z) ⟨a,b⟩ lo hi eq
  change 0 ≤ z ∧ z < 512 at g
  unfold same at e
  omega

#print axioms ratio
#print axioms ten
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
