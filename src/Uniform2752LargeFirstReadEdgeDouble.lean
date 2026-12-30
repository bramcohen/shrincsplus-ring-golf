import Uniform2752LargeFirstReadEdgeHit

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large Sieve.Large.Direct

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

#print axioms double_hit
#print axioms double_price
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
