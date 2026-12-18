import Alias29ColumnUntouched
import Alias29ColumnSaltWeave
import Alias29ColumnChosenKey
namespace Alias29.Shortage.Replay.Salted
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open Alias29.Images.FieldTree.Sr Final Alias29.Contest
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7700
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book tr htShape Tree.topLeaves msg saltFrame
variable {D : Finset Query} (sites : siteBook ⊆ D) (sk : SecretKey) (x : D → Ans) (g : Hash)
theorem sameLayer : (layer D sk).leaves (weave x g) = (layer D sk).leaves x := by
  have e : Tree.topLeaves sk (table (weave x g)) = Tree.topLeaves sk (table x) :=
    Tree.topLeavesSalt sk (fun q h => table_weave x g q (plain h))
  exact congrArg (fun ys => (htCtx 3 0 ys).lv) e

theorem sameColumns :
    (prepared sites sk).left.pick (weave x g) = (prepared sites sk).left.pick x ∧
    (prepared sites sk).plan (weave x g) = (prepared sites sk).plan x := by
  let p := physical sites (layer D sk)
  have e : p.pick (weave x g) = p.pick x := congrArg (wireAddress sites) (sameLayer sk x g)
  apply (makeDet (tr 3) (htShape 3) profile rfl profile_ok p).2 x (weave x g) e
  unfold observe
  apply congrArg (assign _)
  funext j
  rw [e]
  have out : saltFrame (p.pick x j).val = none := plainSite (addressOK _ j)
  simp only [weave,out,Option.isSome_none,Bool.false_eq_true,if_false]

theorem weaveLeft (v : Sites → Ans) :
    (prepared sites sk).left.install (weave x g) v =
    weave ((prepared sites sk).left.install x v) g := by
  apply install_weave _ x g (sameColumns sites sk x g).1 _ v
  intro i
  obtain ⟨j,hj⟩ := (makeDet (tr 3) (htShape 3) profile rfl profile_ok (physical sites (layer D sk))).1 x i
  change (prepared sites sk).left.pick x i = (physical sites (layer D sk)).pick x j at hj
  rw [hj]
  exact plainSite (addressOK _ j)

theorem paired (v : Sites → Ans) :
    pair (Tree.publicTree sk) ((prepared sites sk).left.install (weave x g) v) =
    pair (Tree.publicTree sk) ((prepared sites sk).left.install x v) := by
  have a := treeReplay sites sk (weave x g) v
  have b := treeReplay sites sk x v
  dsimp only at a b
  rw [(sameColumns sites sk x g).2] at a
  have ab := a.trans b.symm
  unfold pair
  rw [Tree.evalTree,Tree.evalTree]
  let f := fun p : Node × Node => (p.1.extractLsb' 0 128,p.2.extractLsb' 0 128)
  have eq := congrArg (Option.map f) ab
  rw [Option.map_map,Option.map_map] at eq
  exact congrArg (fun u => u.getD (0,0)) eq
#print axioms paired
end
end Alias29.Shortage.Replay.Salted
