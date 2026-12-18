import Alias29ColumnExact
import Alias29ColumnRealize
import Alias29SrChoice
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr Final Alias29.Contest
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book tr htShape Tree.topLeaves
abbrev Callback := SecretKey → Tree.Picked → BitVec 256 → Loop.Body
variable {D : Finset Query}

def layer (D : Finset Query) (sk : SecretKey) : Lower D where
  leaves x := (htCtx 3 0 (Tree.topLeaves sk (table x))).lv
  stable x y e := by
    have a : Tree.topLeaves sk (table y) = Tree.topLeaves sk (table x) := by
      apply Tree.topLeavesSite
      intro q h
      unfold table extend
      split
      next hd => rw [e ⟨q,hd⟩ h]
      rfl
    rw [a]

variable (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)

def prepared (sk : SecretKey) := make (tr 3) (htShape 3) profile rfl profile_ok (physical sites (layer D sk))

def factory : Setup D Tree.Picked where
  sites := sites
  roots := roots
  plan sk := Tree.plan sk (cb sk)
  low sk := layer D sk
  fresh sk := Tree.clearTree sk (cb sk) D
  fixed sk x y e := by
    change (htCtx 3 0 (Tree.topLeaves sk (table y))).lv = (htCtx 3 0 (Tree.topLeaves sk (table x))).lv
    rw [Tree.topLeavesFinal sk e.same]
  schedule sk := (prepared sites sk).toSchedule

theorem treeReplay (sk : SecretKey) (x : D → Ans) (z : Sites → Ans) :
    let p := prepared sites sk
    let h := table (p.left.install x z)
    (evalWithAnswerFn h (searchM (htCtx 3 0 (Tree.topLeaves sk h)) (htShape 3) 9)).map
      (Prod.map VT.val VT.val) = (Top.choose (p.plan x) (vis z)).map (restore z) := by
  intro p h
  exact p.replay x z h _ (asRead _ sites (layer D sk) _ rfl)
#print axioms factory
#print axioms treeReplay
end
end Alias29.Shortage.Replay
