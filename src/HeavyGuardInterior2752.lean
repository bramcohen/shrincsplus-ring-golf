import HeavyGuardNine2752
import HeavyGuardTen2752
import Uniform2752InteriorBandRho

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {S : Finset Arc} {r : ℤ}

open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns

theorem guard_interior_sum {i d N : ℕ} (T : Finset (Fin N)) (eq : 10 = i+d+2) (lo : 3 ≤ i)
    (hit : ∀ j ∈ T, 0 < (j.val : ℤ) ∧ (j.val : ℤ) < size i ∧
      reaches (1024+j.val) (d+1) r) :
    (∑ _j ∈ T, ((2:ℚ)^(10-d)-1)) ≤ (2^(i+1)-1) * (31/15) := by
  have card : T.card ≤ 1 := by simpa using Columns.count T eq hit
  have c : (T.card : ℚ) ≤ 1 := by exact_mod_cast card
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_of_le_one_left (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) c).trans
  have p : (2:ℚ)^4 ≤ 2^(i+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [show 10-d = i+1+1 by omega,pow_succ]
  linarith

theorem early_guard_miss {i d : ℕ} {x t j : ℤ} (eq : 9 = i+d+2)
    (lo : 0 < x) (hi : x < size i)
    (tl : 256 ≤ t) (tu : t ≤ 511) (jl : 512 ≤ j) (ju : j ≤ 1537)
    (hit : reaches (1024+x) (d+1) (t+j)) : False := by
  obtain ⟨z,l,u,e⟩ := lift hit
  have g := Columns.interval (d := d) (z := z) ⟨l,u⟩ lo hi eq
  change 0 ≤ z ∧ z < 256 at g
  unfold same at e
  omega

theorem guard_additions :
    (403/15 : ℚ) ≤ 27 ∧ (22:ℚ)+26*(31/15) ≤ 13+63 ∧ (10:ℚ) ≤ 7+3 := by
  norm_num

#print axioms guard_interior_sum
#print axioms early_guard_miss
#print axioms guard_additions
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
