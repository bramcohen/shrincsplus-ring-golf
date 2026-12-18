import Alias29ColumnDispatch
import ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr Final Alias29.Contest
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7200
set_option exponentiation.threshold 10000

abbrev Snapshot (D : Finset Query) := Seed D × Cell × Option Entry
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
def poolKeys : ProbComp (Snapshot D) :=
  original D >>= fun z => sampleCell >>= fun c => drawCell (policyAt sites roots cb z) c >>= fun o => pure (z,c,o)
def seedOf (x : Snapshot D) : ProbComp (Seed D) := pure x.1
theorem prior : 𝒮[poolKeys sites roots cb >>= seedOf] = 𝒮[original D] := by
  simp only [poolKeys,seedOf,bind_assoc,pure_bind]
  conv_rhs => rw [←bind_pure (original D)]
  apply evalSPMF_bind_congr'
  intro z
  refine Eq.trans (b := 𝒮[sampleCell >>= fun _ => pure z]) ?_ ?_
  · apply evalSPMF_bind_congr'
    intro c
    exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _
  · exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _

def due (reward : Pay D) (x : Snapshot D) := rawFee (reward x.1) x.2.2
theorem balance (reward : Pay D) (nn : ∀ i z v, 0 ≤ reward i z v) :
    expectedValue (poolKeys sites roots cb) (Experiment.actual seedOf (search (factory sites roots cb)).plan reward) =
      expectedValue (poolKeys sites roots cb) (due reward) := by
  simp only [poolKeys,Experiment.actual,seedOf,due,expectedValue_bind,expectedValue_pure]
  apply congrArg (expectedValue (original D))
  funext z
  have ev {A : Type} (p : ProbComp A) (t : ℝ≥0∞) : expectedValue p (fun _ => t) = t :=
    expectedValue_const (by simp) _
  simp only [ev]
  apply congrArg (expectedValue sampleCell)
  funext c
  exact (draw_eq (policyAt sites roots cb z) c (reward z) (nn z)).symm
#print axioms prior
#print axioms balance
end
end Alias29.Shortage.Replay
