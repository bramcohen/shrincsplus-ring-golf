import Uniform2754IncompletePrefixSides
import Uniform2754IncompleteSideStates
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
variable {α : Type} (L : ℕ) (y : ℤ) (K : Spot → (α → ℚ) → α → ℚ)
  (f : α → ℚ) (s : α) (v : ℚ)

def PairPrice :=
  ∃ (right left : ℤ → Spot → α → ℚ) (middle : α → ℚ),
    StateTable (intervals.flip 2048) (slotsHere 1 11) L (2048-y-L) K f right ∧
    priceAtState (intervals.flip 2048) (slotsHere 1 11) L (2048-y-L) f right 0 0 ≤ middle ∧
    StateTable intervals (slotsHere 1 11) ((L:ℤ)-1) y K middle left ∧
    priceAtState intervals (slotsHere 1 11) ((L:ℤ)-1) y middle left 0 0 s ≤ v

theorem pairScan (price : PairPrice L y K f s v) (hy : y ∈ Icc (0:ℤ) (2048-L))
    (order : ∀ z, Monotone (K z)) (n : ℕ) :
    scan intervals (slotsHere 1 11) ((L:ℤ)-1) y K
      (scan (intervals.flip 2048) (slotsHere 1 11) L (2048-y-L) K f n (-1) 0) n (-1) 0 s ≤ v := by
  obtain ⟨right,left,middle,R,hR,A,hA⟩ := price
  obtain ⟨lo,hi⟩ := mem_Icc.mp hy
  have r := scanBound _ _ _ _ _ _ _ R (fun z _ => order z) le_rfl n (-1) 0 le_rfl (by omega)
  rw [neg_add_cancel] at r
  have l := scanBound _ _ _ _ _ _ _ A (fun z _ => order z) (r.trans hR) n (-1) 0 le_rfl lo
  rw [neg_add_cancel] at l
  exact (l s).trans hA

#print axioms pairScan
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
