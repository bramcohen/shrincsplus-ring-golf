import SignLogUntilPrefix2752
import SignLogCapMomentTraceData2752
import EvaluatedOrdinaryStep
import EvaluatedHashStep
import EvaluatedExecuteSplit

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open Alias29.U2752.KeygenPath (selfRunUntil hashCost stepCost)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem exact_observe_prefix (im : Image) (h : Hash) (stop : MachineState → Prop)
    (k : ℕ) (s : MachineState) (len : (observe im h stop k s).2 = k) :
    (evalWithAnswerFn h (execute im k s)).exit = .unfinished ∧
    (evalWithAnswerFn h (execute im k s)).state = (observe im h stop k s).1 ∧
    ∀ r < k, ¬ stop (evalWithAnswerFn h (execute im r s)).state := by
  induction k generalizing s with
  | zero =>
    rw [evaluated_execute_zero]
    exact ⟨rfl, rfl, fun r hr => (Nat.not_lt_zero r hr).elim⟩
  | succ k ih =>
    by_cases stopped : stop s
    · have short := selfRunUntil_stopped (image := im) (h := h) stopped (k + 1)
      unfold observe at len
      rw [short] at len
      exact (Nat.succ_ne_zero k len.symm).elim
    have continue_from (t : MachineState) (cycles blocks : ℕ)
        (next : ∀ r, evalWithAnswerFn h (execute im (r + 1) s) =
          (evalWithAnswerFn h (execute im r t)).charge cycles blocks)
        (obs : observe im h stop (k + 1) s =
          ((observe im h stop k t).1, 1 + (observe im h stop k t).2)) :
        (evalWithAnswerFn h (execute im (k + 1) s)).exit = .unfinished ∧
        (evalWithAnswerFn h (execute im (k + 1) s)).state = (observe im h stop (k + 1) s).1 ∧
        ∀ r < k + 1, ¬ stop (evalWithAnswerFn h (execute im r s)).state := by
      have tail_len : (observe im h stop k t).2 = k := by
        rw [obs] at len
        change 1 + (observe im h stop k t).2 = k + 1 at len
        omega
      obtain ⟨op, state, early⟩ := ih t tail_len
      rw [next k, obs]
      refine ⟨op, state, ?_⟩
      intro r hr
      cases r with
      | zero => rw [evaluated_execute_zero]; exact stopped
      | succ r => rw [next r]; exact early r (by omega)
    rcases fetched : fetch im s with _ | i
    · unfold observe at len
      rw [selfRunUntil, if_neg stopped, fetched, evalWithAnswerFn_pure] at len
      exact (Nat.succ_ne_zero k len.symm).elim
    by_cases call : i = .base .ECALL
    · subst i
      by_cases valid : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
      · refine continue_from _ _ _ (fun r => evaluated_hash_step h r fetched valid.1 valid.2) ?_
        conv_lhs => unfold observe; rw [selfRunUntil, if_neg stopped, fetched]
        simp only [valid.1, valid.2, decide_true, Bool.and_self, if_true,
          evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_map] <;> rfl
      · unfold observe at len
        rw [selfRunUntil, if_neg stopped, fetched] at len
        have bad : (decide (s.getReg .x5 = 0) && hashArgumentsValid s) = false := by
          simpa only [Bool.eq_false_iff, Bool.and_eq_true, decide_eq_true_eq] using valid
        simp only [bad, Bool.false_eq_true, if_false, evalWithAnswerFn_pure] at len
        exact (Nat.succ_ne_zero k len.symm).elim
    · have branch : ∀ r, selfRunUntil im stop (r + 1) s =
          match ordinaryStep s i with
          | none => pure (s, ExecCost.zero)
          | some t => (fun e => (e.1, (stepCost i).add e.2)) <$> selfRunUntil im stop r t := by
        intro r
        rw [selfRunUntil, if_neg stopped, fetched]
        split
        · contradiction
        next eq => exact (call (Option.some.inj eq)).elim
        next j _ eq => cases Option.some.inj eq; rfl
      rcases stepped : ordinaryStep s i with _ | t
      · unfold observe at len
        rw [branch k, stepped, evalWithAnswerFn_pure] at len
        exact (Nat.succ_ne_zero k len.symm).elim
      · refine continue_from t _ 0 (fun r => evaluated_ordinary_step h r fetched stepped) ?_
        conv_lhs => unfold observe; rw [branch k, stepped, evalWithAnswerFn_map]
        rfl

theorem Prefix.evaluated_prefix {im : Image} {h : Hash} {stop : MachineState → Prop}
    {s t : MachineState} {k : ℕ} (path : Prefix im h stop s t k) :
    (evalWithAnswerFn h (execute im k s)).exit = .unfinished ∧
    (evalWithAnswerFn h (execute im k s)).state = t ∧
    ∀ r < k, ¬ stop (evalWithAnswerFn h (execute im r s)).state := by
  have obs : observe im h stop k s = (t, k) := by
    simpa only [Nat.zero_add, observe, selfRunUntil, evalWithAnswerFn_pure, Nat.add_zero] using path 0
  have proof := exact_observe_prefix im h stop k s (congrArg Prod.snd obs)
  rw [obs] at proof
  exact proof

#print axioms exact_observe_prefix
#print axioms Prefix.evaluated_prefix
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue

namespace Alias29.U2752.LogCap.Price.FreshStageStops
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Alias29.Contest
open SignerLog (sub)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open Finset
set_option autoImplicit false

theorem evaluated_stopped_prefix {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {a k : ℕ} {t : MachineState} {stop : MachineState → Prop}
    (opened : runOpen sub sk x a)
    (path : Prefix SignerLog.image (hashOf x) stop (runState sub sk x a) t k) :
    runOpen sub sk x (a + k) ∧ runState sub sk x (a + k) = t ∧
    ∀ n, a ≤ n → n < a + k → ¬ stop (runState sub sk x n) := by
  have resume_at (n : ℕ) : runAt sub sk x (a + n) =
      (evalWithAnswerFn (hashOf x) (execute SignerLog.image n (runState sub sk x a))).charge
        (runAt sub sk x a).cycles (runAt sub sk x a).compressions := by
    change evalWithAnswerFn (hashOf x) (execute (sub.image .sign) (a + n) (entryOf sub sk x)) = _
    rw [evaluated_execute_split]
    exact if_pos opened
  obtain ⟨op, state, early⟩ := path.evaluated_prefix
  refine ⟨?_, ?_, ?_⟩
  · unfold runOpen
    rw [resume_at]
    exact op
  · unfold runState
    rw [resume_at]
    exact state
  · intro n lower upper
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lower
    unfold runState
    rw [resume_at]
    exact early d (by omega)

#print axioms evaluated_stopped_prefix
end Alias29.U2752.LogCap.Price.FreshStageStops
