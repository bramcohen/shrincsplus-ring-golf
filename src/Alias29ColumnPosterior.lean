import Alias29ColumnPatchRule
import Alias29ColumnRestamp
import Alias29ColumnRenewRoot
import Alias29ColumnRetable
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg frame
attribute [local irreducible] prepared policyAt weave mergeH
set_option maxHeartbeats 185000
set_option maxRecDepth 1800
section
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable {γ : Type} (f : Snapshot D → ProbComp γ)
theorem freshPool :
    𝒮[poolKeys sites roots cb >>= f] =
    𝒮[poolKeys sites roots cb >>= fun x => tableDraw D >>= fun u => f (restamp x (table u))] := by
  simp only [poolKeys,original,bind_assoc,pure_bind]
  apply evalSPMF_bind_congr'
  intro sk
  rw [retable]
  apply evalSPMF_bind_congr'
  intro x
  have e (u : D → Ans) : policyAt sites roots cb (sk,weave x (table u)) = policyAt sites roots cb (sk,x) :=
    renewPolicy sites roots cb sk x (table u)
  simp only [e]
  rw [swap2]
  apply evalSPMF_bind_congr'
  intro c
  exact swap2 _ _ (fun u o => f ((sk,weave x (table u)),c,o))

variable (dec : Snapshot D → BitVec 256 → Option Answer)
def renewed (x : Snapshot D) (fib : FibTab) (T : DigTab) :=
  restamp x (mergeH (table x.1.2) fib T)

theorem posterior :
    𝒮[poolKeys sites roots cb >>= f] =
    𝒮[poolKeys sites roots cb >>= fun x => SF (dec x) >>= fun fib => ST (dec x) >>= fun T =>
      f (renewed x fib T)] := by
  rw [freshPool]
  apply evalSPMF_bind_congr'
  intro x
  exact redrawn (fun y => f ((x.1.1,y),x.2)) x.1.2 (dec x)

#print axioms posterior
end

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
theorem patchedHash (complete : Extends D) (x : Snapshot D) (fib : FibTab) (T : DigTab)
    (v : Sites → Ans) (a : Ans) :
    let p := search (factory sites roots cb)
    table (p.patched (renewed x fib T).1 v a) = mergeH (table (p.patched x.1 v a)) fib T := by
  intro p
  change table ((search (factory sites roots cb)).patched
      (reset x.1 (mergeH (table x.1.2) fib T)) v a) = _
  unfold reset
  rw [renewPatch,all_weave complete,splice_merge]
#print axioms patchedHash
end
end Alias29.Shortage.Replay
