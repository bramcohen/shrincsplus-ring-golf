import Uniform2754ImagesChildren
import Alias29ColumnExact
import Alias29SrChoice
namespace Alias29.U2754.Images.Bank
open Alias29.Shortage Alias29.Shortage.Replay
open Alias29.Images.FieldTree.Sr
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.Column
open ShrincsGolf OracleComp OracleSpec
open Uniform2754.Calls.Hypertree (TopTable)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 600
attribute [local irreducible] tr htShape

def direct : Placement TopSites TopSites :=
  ⟨fun _ => Function.Embedding.refl _,fun _ _ _ => rfl⟩
def solver := make (tr 3) (htShape 3) profile rfl profile_ok direct

theorem reinstall {D J : Type} (p : Placement D J) (x : D → Ans) :
    p.install x (x ∘ p.pick x) = x := by
  funext d
  unfold Placement.install
  split
  next h => exact congrArg x h.choose_spec
  rfl

def solve (t : TopTable) :=
  let x := (assign (tr 3)).symm t
  let z := x ∘ solver.left.pick x
  (Top.choose (solver.plan x) (vis z)).map (Replay.restore z)

theorem solve_eq (h : Hash) (xs : List Node) :
    solve (physicalRead h xs (tr 3)) =
    (evalWithAnswerFn h (searchM (htCtx 3 0 xs) (htShape 3) 9)).map (Prod.map VT.val VT.val) := by
  let t := physicalRead h xs (tr 3)
  let x := (assign (tr 3)).symm t
  refine (solver.replay x (x ∘ solver.left.pick x) h xs ?_).symm
  rw [reinstall]
  exact (assign (tr 3)).apply_symm_apply t
#print axioms solve_eq
end
end Alias29.U2754.Images.Bank
