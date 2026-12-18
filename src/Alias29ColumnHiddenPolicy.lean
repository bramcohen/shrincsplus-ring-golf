import Alias29ColumnHiddenSeed
import Alias29ColumnSaltPool
namespace Alias29.Shortage.Replay.Salted
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 150000
set_option maxRecDepth 1800
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book msg frame secretAt policyAt weave fill
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
open Hidden
theorem highLeaves (sk : SecretKey) (p : Private) (h : Hash) :
    Tree.topLeaves (replaceLow sk p) h = Tree.topLeaves sk h := by
  unfold Tree.topLeaves
  apply congrArg (fun f => (List.range 412).map f)
  funext j
  simp only [Tree.topLeaf,Tree.coefficients,high_new]

theorem same_lower (x y : Lower D) (e : x.leaves = y.leaves) : x = y := by
  cases x;cases y
  simp only at e
  congr 1

theorem highLayer (sk : SecretKey) (p : Private) :
    layer D (replaceLow sk p) = layer D sk := by
  apply same_lower
  funext x
  exact congrArg (fun ys => (FieldTree.Sr.htCtx 3 0 ys).lv) (highLeaves sk p (table x))
theorem highLeft (sk : SecretKey) (p : Private) :
    (prepared sites (replaceLow sk p)).left = (prepared sites sk).left :=
  congrArg (fun l : Lower D => (make (tr 3) (FieldTree.Sr.htShape 3) profile rfl profile_ok
    (physical sites l)).left) (highLayer sk p)
theorem highPlan (sk : SecretKey) (p : Private) :
    (prepared sites (replaceLow sk p)).plan = (prepared sites sk).plan :=
  congrArg (fun l : Lower D => (make (tr 3) (FieldTree.Sr.htShape 3) profile rfl profile_ok
    (physical sites l)).plan) (highLayer sk p)
theorem highPolicy (sk : SecretKey) (p : Private) (x : D → Ans) :
    policyAt sites roots cb (replaceLow sk p,x) = policyAt sites roots cb (sk,x) := by
  rw [policy_eq,policy_eq]
  dsimp only
  rw [highPlan sites sk p]
#print axioms highPolicy
end
end Alias29.Shortage.Replay.Salted
