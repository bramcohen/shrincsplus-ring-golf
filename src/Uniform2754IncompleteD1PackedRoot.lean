import Uniform2754IncompleteD1ParcelBatch

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

def PackedRow.rootMass (w : ℕ) (p : PackedRow) :=
  if p.active = 0 then digit w 0 p.word else 0

theorem PackedRow.rootEq (w : ℕ) (f : State → ℚ) (p : PackedRow) :
    value 0 w f p = (rootMass w p : ℚ) * f (masked p.state {}) := by
  unfold value rootMass rowValue
  cases p.active with
  | zero =>
    simp only [maskRoot,List.length_cons,List.length_nil,zero_add,sum_range_one,if_true]
    rfl
  | succ a =>
    have empty : maskDict 0 (a+1) = [] := by rw [maskDict] <;> omega
    simp [empty]

#print axioms PackedRow.rootEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
