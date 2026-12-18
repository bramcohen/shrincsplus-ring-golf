import Uniform2754TransportBottomDriverOuterTrial
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

open Wide.Scan2754
variable {f : Failures} (h : usable f) (t : Carry)
theorem trial_mean (index : ℕ → Salt) (n : ℕ) (s : Wide.Scan2754.Cache) (k : ℕ)
    (inj : ∀ i < n, ∀ j < n, index i = index j → i = j) :
    (umean (Salt → Answer) fun g => trial h t (fun i => g (index i)) n s k) = prob h t n s k := by
  unfold prob
  induction n generalizing index s k with
  | zero => simp only [trial,scan,umean_const]
  | succ n ih =>
    cases k with
    | zero => simp only [trial,scan,umean_const]
    | succ k =>
      let shift := fun i => index (i+1)
      let post := fun (a : Answer) (g : Salt → Answer) =>
        if Wide.Scan2754.good (Wide.data h) t a then (1:ℚ)
        else trial h t (fun i => g (shift i)) n
          (Wide.Scan2754.next h t s k a).1 (Wide.Scan2754.next h t s k a).2
      have fixed (a g x) : post a (Function.update g (index 0) x) = post a g := by
        unfold post
        split
        · rfl
        refine trial_eq _ _ _ _ _ _ _ ?_
        intro i hi
        exact Function.update_of_ne (fun eq => by have e := inj (i+1) (by omega) 0 (by omega) eq; omega) _ _
      simp only [trial]
      change (umean (Salt → Answer) fun g => post (g (index 0)) g) = _
      rw [replace (index 0) post fixed,scan]
      apply umean_congr
      intro a
      have same : ∀ i < n, ∀ j < n, shift i = shift j → i = j := by
        intro i hi j hj e
        exact Nat.succ.inj (inj (i+1) (by omega) (j+1) (by omega) e)
      by_cases e : Wide.Scan2754.good (Wide.data h) t a = true
      · simp only [post,e,if_true,umean_const,add_zero]
      · simp only [post,e,Bool.false_eq_true,if_false,zero_add]
        exact ih shift _ _ same
#print axioms trial_mean

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
