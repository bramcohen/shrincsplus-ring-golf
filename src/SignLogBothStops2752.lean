import SignLogPathCalls2752

/-! See docs/reduction/SignLogBootFront2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open Alias29.U2752.KeygenPath (selfRunUntil hashCost stepCost)
open Uniform2752.Asked (calls calls_bind calls_pure)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

private theorem mapped_calls {α β : Type} (h : Hash) (f : α → β) (x : OracleComp HashSpec α) :
    calls h (f <$> x) = calls h x := by
  simp only [map_eq_bind_pure_comp,calls_bind,Function.comp_apply,calls_pure,List.append_nil]

theorem less_stops (h : Hash) {early later : MachineState → Prop}
    (sub : ∀ u, later u → early u) :
    ∀ (k : ℕ) (s : MachineState),
      let r := selfRunUntil image early k s
      let e := evalWithAnswerFn h r
      Prefix image h later s e.1 e.2.steps ∧ TracePrefix h later s e.1 e.2.steps (calls h r) := by
  intro k
  induction k with
  | zero =>
    intro s
    simp only [selfRunUntil,evalWithAnswerFn_pure,calls_pure]
    exact ⟨.refl,.refl⟩
  | succ k ih =>
    intro s
    dsimp only
    rw [selfRunUntil]
    split
    · simp only [evalWithAnswerFn_pure,calls_pure]
      exact ⟨.refl,.refl⟩
    next notYet =>
      have go : ¬ later s := fun yes => notYet (sub _ yes)
      split
      · simp only [evalWithAnswerFn_pure,calls_pure]
        exact ⟨.refl,.refl⟩
      next hf =>
        split
        next hc =>
          simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
          simp only [evalWithAnswerFn_bind,evalWithAnswerFn_map,evalWithAnswerFn_hQuery,
            calls_bind,mapped_calls]
          obtain ⟨p,q⟩ := ih (writeHash s (h (hashInput s)))
          exact ⟨(Prefix.hash (h := h) go hf hc.1 hc.2).trans p,
            (TracePrefix.hash (h := h) go hf hc.1 hc.2).trans q⟩
        · simp only [evalWithAnswerFn_pure,calls_pure]
          exact ⟨.refl,.refl⟩
      next i _ hf =>
        split
        · simp only [evalWithAnswerFn_pure,calls_pure]
          exact ⟨.refl,.refl⟩
        next t ht =>
          simp only [evalWithAnswerFn_map,mapped_calls]
          obtain ⟨p,q⟩ := ih t
          exact ⟨(Prefix.ordinary (h := h) go hf ht).trans p,
            (TracePrefix.ordinary (h := h) go hf ht).trans q⟩

end
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
