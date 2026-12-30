import Alias29Sim
import VerificationFixedHash

/-! Stopped suffix execution at the simulated price.
See docs/reduction/LogCapMeter2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {im larger : Image} {h : Hash} {s : MachineState} {M B O : ℕ}
    {α : Type} {A : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}
    {post : MachineState → Prop}

theorem lift_execution (embed : ∀ u i, fetch im u = some i → fetch larger u = some i)
    (fuel : ℕ) (ok : post (evalWithAnswerFn h (execute im fuel s)).state) :
    let r := evalWithAnswerFn h (execute im fuel s)
    FixedSegment larger h post s r.compressions r.cycles := by
  induction fuel generalizing s with
  | zero =>
    simp only [execute,evalWithAnswerFn_pure] at ok ⊢
    exact .next ok
  | succ n ih =>
    cases hf : fetch im s with
    | none =>
      simp only [execute,hf,evalWithAnswerFn_pure] at ok ⊢
      exact (FixedSegment.next ok).weaken (Nat.zero_le _) (Nat.zero_le _)
    | some i =>
      have op := embed s i hf
      rcases Classical.em (i = .base .ECALL) with e | e
      · subst i
        cases hv : (s.getReg .x5 = 0 && hashArgumentsValid s) with
        | false =>
          simp only [execute,hf,hv,Bool.false_eq_true,if_false,evalWithAnswerFn_pure] at ok ⊢
          split at ok <;> exact (FixedSegment.next ok).weaken (Nat.zero_le _) (Nat.zero_le _)
        | true =>
          obtain ⟨h0,valid⟩ := Bool.and_eq_true _ _ |>.mp hv
          rw [execute_hash n hf (of_decide_eq_true h0) valid,evalWithAnswerFn_bind,
            evalWithAnswerFn_map] at ok ⊢
          simp only [Execution.charge] at ok ⊢
          exact (FixedSegment.hash op (of_decide_eq_true h0) valid (ih ok)).weaken le_rfl
            (Nat.le_add_left _ _)
      · cases hs : ordinaryStep s i with
        | none =>
          rw [execute_pure_ordinary_none n hf e hs,evalWithAnswerFn_pure] at ok ⊢
          exact (FixedSegment.next ok).weaken (Nat.zero_le _) (Nat.zero_le _)
        | some t =>
          rw [execute_ordinary n hf hs,evalWithAnswerFn_map] at ok ⊢
          simp only [Execution.charge,Nat.zero_add] at ok ⊢
          exact .steps (.step op hs (.refl t)) (ih ok)

theorem segment_of_stopped (h : Hash)
    (embed : ∀ u i, fetch im u = some i → fetch larger u = some i)
    (sim : SimRun im s A M P)
    (ends : ∀ t a c, P t a c → c.steps ≤ M →
      post t ∧ fetch im t = none ∧ c.blocks ≤ B ∧ c.cycles + 1 ≤ O) :
    FixedSegment larger h post s B O := by
  let R := fun (e : Execution) (_ : α) (_ _ : ℕ) =>
    post e.state ∧ e.compressions ≤ B ∧ e.cycles ≤ O
  have close : ExecSim R (execute im M s) A := by
    have step := sim M le_rfl (fun a => pure a) R
    rw [bind_pure] at step
    apply step
    rintro t a c ⟨ok,_⟩ le
    obtain ⟨done,stopped,bl,cy⟩ := ends _ _ _ ok le
    cases M - c.steps with
    | zero =>
      rw [execute]
      apply ExecSim.pure
      simp only [R,Execution.charge,Nat.add_zero]
      exact ⟨done,bl,by omega⟩
    | succ k =>
      rw [execute,stopped]
      apply ExecSim.pure
      simp only [R,Execution.charge,Nat.add_zero]
      exact ⟨done,bl,by omega⟩
  obtain ⟨ok,bl,cy⟩ := close.eval h
  exact (lift_execution embed M ok).weaken bl cy

#print axioms lift_execution
#print axioms segment_of_stopped
end Alias29.U2752.SignerLog.HT3Return
