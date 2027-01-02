import Uniform2752LargeFirstReadEdgeHit

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large Sieve.Large.Direct
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

section
theorem double_hit {x : Arc} {r : ℤ} (hit : Hit 10 r x) : Hit 11 (2*r) x := by
  obtain ⟨_,z,a,b,e⟩ := hit
  have eq : Geometry.size (11-2-x.1.val) = 2 * Geometry.size (10-2-x.1.val) := by
    rw [show 11-2-x.1.val = 10-2-x.1.val+1 by omega,Geometry.size_succ]
  refine ⟨by omega,2*z,?_,?_,?_⟩
  · unfold Direct.left at a ⊢
    rw [eq,mul_left_comm]
    omega
  · unfold Direct.right at b ⊢
    rw [eq,mul_left_comm]
    omega
  unfold Geometry.same at *
  rw [Int.mul_emod,e,← Int.mul_emod]

theorem double_raw (x : Arc) :
    (raw 10 x : ℚ) = 2 * (raw 11 x : ℚ) + 1 := by
  have eq : ∀ i : Fin 6, (2^(12+i.val-10)-1 : ℕ) = 2*(2^(12+i.val-11)-1)+1 := by
    decide +kernel
  exact_mod_cast eq x.1

theorem double_price (x : Arc) : Direct.price 10 x ≤ 2 * Direct.price 11 x + 1 := by
  unfold Direct.price
  rw [double_raw,add_div,mul_div_assoc]
  exact add_le_add le_rfl (div_le_one_of_le₀ (surcharge_ge x)
    (zero_le_one.trans (surcharge_ge x)))
end

variable {S : Finset Arc} {r : ℤ}

theorem ten_any (m : Minimal S) (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit 10 r x) :
    ∑ x ∈ S, Direct.price 10 x ≤ 22 := by
  have twice := fun x hx => double_hit (hit x hx)
  have count : (S.card : ℚ) ≤ 2 := by exact_mod_cast at_most_two m sub twice
  have bound := eleven_sum m sub twice
  refine (sum_le_sum fun x _ => double_price x).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith

theorem ten_three (m : Minimal S) (sub : S ⊆ Direct.early) (hit : ∀ x ∈ S, Hit 10 r x) :
    ∑ x ∈ S, (raw 10 x : ℚ) ≤ 10 := by
  have twice := fun x hx => double_hit (hit x hx)
  have count : (S.card : ℚ) ≤ 2 := by exact_mod_cast at_most_two m (sub.trans early_sub) twice
  have bound : ∑ x ∈ S, (raw 11 x : ℚ) ≤ 4 :=
    triple_sum m sub twice (by decide) (fun h => by omega)
  simp only [double_raw,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
