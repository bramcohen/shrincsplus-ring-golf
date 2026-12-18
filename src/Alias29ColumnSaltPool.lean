import Alias29ColumnSaltRefresh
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
variable (ok : Contains D)
def refreshed (x : Snapshot D) (r : Starts) : Snapshot D := ((x.1.1,fill ok x.1.1 x.1.2 r),x.2)
theorem policyFill (sk : SecretKey) (x : D → Ans) (r : Starts) :
    policyAt sites roots cb (sk,fill ok sk x r) = policyAt sites roots cb (sk,x) := by
  rw [fill_eq]
  exact renewPolicy sites roots cb sk x _
theorem fillPool {γ : Type} (f : Snapshot D → ProbComp γ) :
    𝒮[poolKeys sites roots cb >>= f] =
    𝒮[poolKeys sites roots cb >>= fun x => startTable Message >>= fun r => f (refreshed ok x r)] := by
  simp only [poolKeys,original,bind_assoc,pure_bind]
  apply evalSPMF_bind_congr'
  intro sk
  rw [fill_law ok sk]
  apply evalSPMF_bind_congr'
  intro x
  simp only [policyFill]
  rw [swap2]
  apply evalSPMF_bind_congr'
  intro c
  exact swap2 (startTable Message) _ (fun r o => f ((sk,fill ok sk x r),c,o))
theorem fill_EV (f : Snapshot D → ℝ≥0∞) :
    expectedValue (poolKeys sites roots cb) f =
      expectedValue (poolKeys sites roots cb) (fun x =>
        expectedValue (startTable Message) (fun r => f (refreshed ok x r))) := by
  have e := sameEV (fillPool sites roots cb ok (fun x => (pure x : ProbComp (Snapshot D)))) f
  simpa only [expectedValue_bind,expectedValue_pure,bind_pure] using e
#print axioms fill_EV
end
end Alias29.Shortage.Replay.Salted
