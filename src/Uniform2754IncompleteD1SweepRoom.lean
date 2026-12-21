import Uniform2754IncompleteD1SweepWord
import Uniform2754IncompleteSideDigitVec
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

namespace SweepWord
open _root_.Uniform2754.SideEval.Wide (Below guardIff affineLane shiftDigit)

theorem roomOfBounds {w k x y a : ℕ} (s : ℕ)
    (hx : Below w (2^k) x) (hy : Below w (2^k) y)
    (size : 2^k + (2^k + a * 2^k) ≤ 2^w) : Room w s x a y := by
  have shifted := hy.shift (by positivity) 1
  have h (i : ℕ) := Nat.add_lt_add_of_lt_of_le (hy i)
    (Nat.mul_le_mul_left a (shifted i).le)
  have fit := fun i => (h i).trans_le ((Nat.le_add_left _ _).trans size)
  refine ⟨fit,?_⟩
  intro i
  rw [shiftDigit]
  split
  · rw [affineLane fit]
    exact (Nat.add_lt_add_of_lt_of_le (hx i) (h _).le).trans_le size
  · rw [Nat.add_zero]
    exact (hx i).trans_le ((Nat.le_add_right _ _).trans size)

theorem roomChecked {w n k x y a : ℕ} (s : ℕ) (hw : 0 < w) (hk : k ≤ w)
    (hx : _root_.Uniform2754.SideEval.Wide.guard w n k x = true)
    (hy : _root_.Uniform2754.SideEval.Wide.guard w n k y = true)
    (size : 2^k + (2^k + a * 2^k) ≤ 2^w) : Room w s x a y :=
  roomOfBounds s ((guardIff hw hk).mp hx).2 ((guardIff hw hk).mp hy).2 size

#print axioms roomChecked
end SweepWord
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
