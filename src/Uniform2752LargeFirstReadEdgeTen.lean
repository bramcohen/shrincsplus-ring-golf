import Uniform2752LargeFirstReadEdgeDouble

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

#print axioms ten_any
#print axioms ten_three
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
