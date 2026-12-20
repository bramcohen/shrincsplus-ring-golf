import Uniform2754IncompleteWaveOfferSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteRows (Row projection)
variable {B : ℕ}

theorem totalBound (A : Row t) (D : Fin n → Option Spot) (branch : B = 28 ∨ B = 32)
    (hi : n ≤ 28) (c : Checks A.roots) :
    Invoice.value (projection A.windows n B t) * total A B D ≤ cutDot A B D := by
  rw [reorder,mul_sum,cutDot]
  have maps (u : Finset (Fin n)) (_ : u ∈ (univ : Finset (Finset (Fin n)))) :
      u.card ∈ range (n+1) := by
    have z := card_le_univ u
    rw [Fintype.card_fin] at z
    exact mem_range.mpr (by omega)
  rw [←sum_fiberwise_of_maps_to maps]
  apply sum_le_sum
  intro r _
  rw [marksAt,mul_sum,factorRate]
  apply sum_le_sum
  intro u hu
  rw [←(mem_filter.mp hu).2]
  have a := mul_le_mul_of_nonneg_left (allSets A branch hi c u)
    (show 0 ≤ labelFactor A.roots B (t+11) D u by
      unfold labelFactor markWeight labelPrice; positivity)
  refine (mul_le_mul_of_nonneg_left a (by unfold Invoice.value; positivity)).trans ?_
  unfold labelFactor
  exact le_of_eq (by ring)

#print axioms totalBound
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
