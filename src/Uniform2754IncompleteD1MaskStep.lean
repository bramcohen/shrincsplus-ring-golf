import Uniform2754IncompleteD1MaskModes
import Uniform2754IncompleteD1MaskPartition

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem maskStep (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (source : State) (m : Marks) :
    step p r t f (masked source m) =
      let s := source.reset r t
      ∑ h ∈ range (m.active.length+1),
        binomial (s.center-m.active.length) (maskModes p r t f s m h) := by
  let s := source.reset r t
  let n := s.center-m.active.length
  let g := afterThin p r t f (masked s m)
  have first : step p r t f (masked source m) =
      ((splitMarks m.active).map fun part => binomial n (g part)).sum := by
    rw [step_nested p r t f (masked s m) _ (maskedReset source m r t)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro part _
    exact listBinomial n (g part)
  rw [first,groupParts _ m.active.length _ (fun _ h => partLength h)]
  apply sum_congr rfl
  intro h _
  rw [exchangeBinomial]
  apply congrArg (binomial n)
  funext j
  exact maskModesEq p r t f s m h j

#print axioms maskStep
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
