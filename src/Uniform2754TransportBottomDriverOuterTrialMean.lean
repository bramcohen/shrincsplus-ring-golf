import Uniform2754TransportBottomDriverOuterRefresh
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
section
variable {f : Failures} (h : usable f) (t : Carry)
def trial (x : ℕ → Answer) : ℕ → Wide.Scan2754.Cache → ℕ → ℚ
  | 0,_,_ => 0
  | _+1,_,0 => 0
  | n+1,s,k+1 =>
    if Wide.Scan2754.good (Wide.data h) t (x 0) then 1
    else trial (fun i => x (i+1)) n (Wide.Scan2754.next h t s k (x 0)).1 (Wide.Scan2754.next h t s k (x 0)).2
theorem trial_eq (x y : ℕ → Answer) (n : ℕ) (s : Wide.Scan2754.Cache) (k : ℕ)
    (eq : ∀ i < n, x i = y i) : trial h t x n s k = trial h t y n s k := by
  induction n generalizing x y s k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [trial,trial,eq 0 (by omega)]
      split
      · rfl
      · exact ih _ _ _ _ (fun i hi => eq _ (by omega))
theorem trial_binary (x : ℕ → Answer) (n : ℕ) (s : Wide.Scan2754.Cache) (k : ℕ) :
    trial h t x n s k = 0 ∨ trial h t x n s k = 1 := by
  induction n generalizing x s k with
  | zero => exact Or.inl rfl
  | succ n ih =>
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      rw [trial]
      split
      · exact Or.inr rfl
      · exact ih _ _ _
end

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
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
