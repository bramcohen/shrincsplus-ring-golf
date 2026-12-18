import Alias29ColumnLive
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr Final Alias29.Contest
open scoped Classical
noncomputable section
set_option maxHeartbeats 130000
set_option maxRecDepth 1400
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book tr htShape Tree.topLeaves
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)

open Short2755.Primary.RootGame.Alias29.External.Projection
attribute [local irreducible] Tree.root table
attribute [local irreducible] policyAt weave liveHash search factory
theorem freshFacts (sk : SecretKey) (x : D → Ans) (c : Cell) (v : Sites → Ans) (a : Ans)
    (hy : some (v,a) ∈ support (drawCell (policyAt sites roots cb (sk,x)) c))
    (complete : Extends D) (fib : FibTab) (T : DigTab) :
    Facts sk (liveHash sites roots cb ((sk,x),c,some (v,a)) fib T v a) c a := by
  let w : Snapshot D := ((sk,x),c,some (v,a))
  rw [←matched sites roots cb w fib T complete v a]
  have e : policyAt sites roots cb (renewed w fib T).1 = policyAt sites roots cb (sk,x) :=
    renewPolicy sites roots cb sk x (mergeH (table x) fib T)
  rw [← e] at hy
  have g := facts sites roots cb (renewed w fib T).1 c v a hy
  dsimp only at g
  unfold w at g
  rw [renewedKey] at g
  exact g
#print axioms freshFacts
end
end Alias29.Shortage.Replay
