import Alias29ColumnEager
namespace Short2755.Primary.RootGame.Alias29.External.Experiment
open ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.Contest ShrincsGolf
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {D : Finset Query} {J A : Type} [Fintype J] [DecidableEq J]
    (p : Placement ↥D J) (run : (↥D → Ans) → ProbComp A)
def renew (x : ↥D → Ans) : ProbComp A :=
  Counter92.uniform (J → Ans) >>= fun v => run (p.install x v)

theorem renew_mean (win : A → Prop) :
    expectedValue (tableDraw D) (fun x => Pr[win | run x]) =
    expectedValue (tableDraw D) (fun x => Pr[win | renew p run x]) := by
  let f := fun x => chance (run x) win
  have nn : ∀ x, 0 ≤ f x := fun x => (chance_ok _ _).1
  have dist (x) : Pr[win | run x] = ENNReal.ofReal (f x : ℝ) := by
    rw [probEvent_eq_ev_ind]
    exact (chance_ok _ _).2.2.symm
  simp only [renew,probEvent_bind_eq_expectedValue,dist]
  have step (x) := Counter92.uniformMean (fun v => f (p.install x v)) (fun _ => nn _)
  simp_rw [step]
  rw [tableMean _ f nn,p.refresh]
  refine (tableMean D (fun x => umean (J → Ans) (fun v => f (p.install x v))) ?_).symm
  intro x
  unfold umean
  exact div_nonneg (Finset.sum_nonneg fun _ _ => nn _) (Nat.cast_nonneg _)
#print axioms renew_mean
end
end Short2755.Primary.RootGame.Alias29.External.Experiment
