import SignLogCapIssueLoop2752

/-! A successful halt reached by a nonrejecting path is the state of a successful
execution. Hence a reject-allowed path whose endpoints are halts with property P
forces P at every successful halt reached from the same start: Path.stop cannot
pass a successful halt, so the deterministic run meets the endpoint first. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (execute_halt)
set_option autoImplicit false

variable {im : Image} {h : Hash} {s t : MachineState} {post P : MachineState → Prop}

theorem success_at (path : Issued.Path h im False post s) (fin : ∀ t, post t → Issued.Halt im t) :
    ∃ n, (evalWithAnswerFn h (execute im n s)).exit = .success ∧
      post (evalWithAnswerFn h (execute im n s)).state := by
  induction path with
  | @next s hp =>
    have ok := fin s hp
    refine ⟨1,?_,?_⟩ <;> simp [execute_halt 0 ok.op ok.mode, ok.code, hp]
  | @steps s t k c run _ ih =>
    obtain ⟨n,ok,hp⟩ := ih
    refine ⟨n+k,?_,?_⟩ <;> rw [run.execute,evalWithAnswerFn_map] <;> assumption
  | @hash s q op _ ih =>
    obtain ⟨n,ok,hp⟩ := ih
    refine ⟨n+1,?_,?_⟩ <;>
      rw [execute_hash n op.op op.mode op.valid,evalWithAnswerFn_bind,evalWithAnswerFn_map,
        op.input] <;> assumption
  | miss allow => exact allow.elim
  | fault allow => exact allow.elim
  | stop allow => exact allow.elim

/-- Uniqueness of the successful halt. -/
theorem halt_post (reached : Issued.Path h im False (fun v => v = t) s) (halt : Issued.Halt im t)
    (path : Issued.Path h im True P s) (fin : ∀ v, P v → Issued.Halt im v) : P t := by
  obtain ⟨n,ok,same⟩ := success_at reached (fun v e => e ▸ halt)
  have out := path.sound (P := P) (fun v hv => ⟨fin v hv,hv⟩) n
  rw [← same]
  exact out.1 ok

theorem Arrived.halt_post {z : MachineState} (reached : Arrived z h t)
    (halt : Issued.Halt SignerLog.History.im t)
    (path : Issued.Path h SignerLog.History.im True P z)
    (fin : ∀ v, P v → Issued.Halt SignerLog.History.im v) : P t :=
  CapIssue.halt_post reached halt path fin

#print axioms success_at
#print axioms halt_post
#print axioms Arrived.halt_post
end Alias29.U2752.SignerLog.CapIssue
