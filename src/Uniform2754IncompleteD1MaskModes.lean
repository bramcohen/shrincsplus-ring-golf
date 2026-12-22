import Uniform2754IncompleteD1MaskPay
import Uniform2754IncompleteD1UniformStep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def maskModes (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (h j : ℕ) :=
  if t == r.last && j+h != s.center then 0 else
    ((uniformMoves r t s (j+h)).map fun v =>
      (v.weight : ℚ) / 2^v.shift *
        ((maskRoutes (t%4) (min s.center 4) h v.check m).map
          (maskPay p r t f (target r t s {} v))).sum).sum

theorem maskThin (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m part : Marks) (h j : ℕ) (sel : part.active.length = h) :
    afterThin p r t f (masked s m) part j =
      if t == r.last && j+h != s.center then 0 else
        ((uniformMoves r t s (j+h)).map
          (reward p r t f (masked s m) (quietMarks (masked s m) part))).sum := by
  simp only [afterThin,sel,show (masked s m).center = s.center from rfl,
    show (masked s m).pending = s.pending from rfl,maskedMoves,uniformMoves,sum_bind,quietMarks]

theorem maskModesEq (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (h j : ℕ) :
    ((partitionMarks m h).map fun part =>
      afterThin p r t f (masked s m) part j).sum = maskModes p r t f s m h j := by
  unfold maskModes
  let cost := fun part => reward p r t f (masked s m) (quietMarks (masked s m) part)
  let vs := uniformMoves r t s (j+h)
  have eq : (partitionMarks m h).map (fun part => afterThin p r t f (masked s m) part j) =
      (partitionMarks m h).map (fun part =>
        if t == r.last && j+h != s.center then (0:ℚ) else (vs.map (cost part)).sum) := by
    apply List.map_congr_left
    intro part hp
    exact maskThin _ _ _ _ _ _ _ _ _ (beq_iff_eq.mp (List.mem_filter.mp hp).2)
  rw [eq]
  split
  · simp
  rw [exchangeLists (partitionMarks m h) vs cost]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  exact maskPaySum _ _ _ _ _ _ _ _

#print axioms maskModesEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
