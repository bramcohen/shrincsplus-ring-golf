import Uniform2754IncompleteD1MiddlePack

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem laneFoldEq {w : ℕ} {x u : State → ℕ} {g : ℕ × ℕ → State → ℕ → ℕ}
    (ok : LaneValue w x u g) (r : Row) (t : ℕ) :
    LaneValue w (laneFold r t w x) (laneFold r t 0 u)
      (fun z => middleFold r t (g z)) := by
  intro s
  let n := s.center-s.marks.active.length
  let term := fun (m : Marks) j => youngMoves r t s (j+m.active.length)
  let masks := fun m => quietMarks s m
  let atJ := fun z m j a =>
    ((term m j).map (middleTerm r t (g z) s (masks m) a)).sum
  let atM := fun z m a =>
    ((List.range (n+1)).map fun j => choose n j * atJ z m j a).sum
  unfold laneFold
  apply lanesList _ _ _ (fun m z => atM z m)
  intro m _
  apply lanesList _ _ _ (fun j z a => choose n j * atJ z m j a)
  intro j _
  apply lanesScale (f:=fun z => atJ z m j)
  apply lanesList _ _ _ (fun v z a => middleTerm r t (g z) s (masks m) a v)
  intro v _
  exact laneTermEq ok r t s (masks m) v

#print axioms laneFoldEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
