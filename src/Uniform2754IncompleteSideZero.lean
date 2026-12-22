import Uniform2754IncompleteSideDistance
import Uniform2754IncompleteStartChoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward

def maxTravel (m q L : ℕ) :=
  ((q:ℤ)+2)*((L:ℤ)-1+size (11-m)) + ((q:ℤ)+2)*(L+size (11-m))

theorem noPair (m q L : ℕ) (hl : 1 ≤ L) (short : maxTravel m q L < 2048-L)
    (p : ℚ) (f : ℤ → Spot → ℚ) : unitTotal m q L p f = 0 := by
  unfold unitTotal
  apply sum_eq_zero
  intro y _
  unfold leftBill rightBill
  by_cases left : 0 + ((q+2:ℕ):ℤ)*((L:ℤ)-1+size (11-m)) < y
  · have zero := tooFar intervals m p (f y) ((L:ℤ)-1) y (by omega) (tileWidth m)
      (q+2) (-1) 0 left
    exact mul_eq_zero_of_left zero _
  have width : ∀ z ∈ slotsHere 1 11, m ≤ z.1 →
      (intervals.flip 2048).right z - (intervals.flip 2048).left z ≤ size (11-m) := by
    intro z hz hm
    have e := tileWidth m z hz hm
    simp only [Cover.Band.flip]
    omega
  have right : 0 + ((q+2:ℕ):ℤ)*(L+size (11-m)) < 2048-y-L := by
    unfold maxTravel at short
    push_cast at left ⊢
    omega
  exact mul_eq_zero_of_right _ (tooFar (intervals.flip 2048) m p (f y) L (2048-y-L)
    (by omega) width (q+2) (-1) 0 right)

theorem emptyChoice (m q L h c : ℕ) (P : _root_.Uniform2754.IncompleteRows.Primary)
    (hl : 1 ≤ L) (short : maxTravel m q L < 2048-L) :
    StartChoice m q L h c P := by
  refine ⟨fun _ _ _ => 0,fun _ _ _ => le_rfl,Or.inl ?_⟩
  rw [noPair m q L hl short]
  exact P.scalar.property

theorem fiveChoice (q h c : ℕ) (P : _root_.Uniform2754.IncompleteRows.Primary) (hq : q ≤ 8) :
    StartChoice 5 q 5 h c P := by
  apply emptyChoice _ _ _ _ _ P (by decide)
  norm_num [maxTravel,size]
  omega

#print axioms noPair
#print axioms fiveChoice
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
