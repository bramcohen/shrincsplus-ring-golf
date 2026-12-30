import IssuedPaths

/-! Recover the nonrejecting path after a known HASH.
See SignLogCapIssueRows2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

variable {im : Image} {s t : MachineState} {h : Hash} {n k c : ℕ} {q : Query}

theorem path_of_success (ok : (evalWithAnswerFn h (execute im n s)).exit = .success) :
    Issued.Path h im False (Issued.Halt im) s := by
  induction n generalizing s with
  | zero => simp [execute] at ok
  | succ n ih =>
    have full := ok
    simp only [execute] at ok
    split at ok
    · simp at ok
    · rename_i op
      split at ok
      · rename_i valid
        simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
        rw [execute_hash n op valid.1 valid.2,evalWithAnswerFn_bind,evalWithAnswerFn_map] at full
        exact .hash ⟨op,valid.1,valid.2,rfl⟩ (ih (s := writeHash s (h (hashInput s))) full)
      · split at ok
        · rename_i mode
          by_cases code : s.getReg .x10 = 0#64
          · exact .next ⟨op,mode,code⟩
          · simp [code] at ok
        · simp at ok
    · rename_i i _ op
      split at ok
      · simp at ok
      · rename_i u step
        rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at ok
        exact .steps (.step op step (.refl u)) (ih (s := u) ok)

theorem after_steps (pre : Steps im s k c t)
    (ok : (evalWithAnswerFn h (execute im n s)).exit = .success) :
    ∃ fuel, (evalWithAnswerFn h (execute im fuel t)).exit = .success := by
  induction pre generalizing n with
  | refl => exact ⟨n,ok⟩
  | step op step _ ih =>
    cases n with
    | zero => simp [execute] at ok
    | succ n =>
      rw [execute_ordinary n op step,evalWithAnswerFn_map] at ok
      exact ih (n := n) ok

theorem after_query (pre : Steps im s k c t) (call : Issued.QueryAt im q t)
    (ok : (evalWithAnswerFn h (execute im n s)).exit = .success) :
    Issued.Path h im False (Issued.Halt im) (writeHash t (h q)) := by
  obtain ⟨fuel,run⟩ := after_steps pre ok
  cases fuel with
  | zero => simp [execute] at run
  | succ n =>
    rw [execute_hash n call.op call.mode call.valid,evalWithAnswerFn_bind,
      evalWithAnswerFn_map,call.input] at run
    exact path_of_success (n := n) run

#print axioms path_of_success
#print axioms after_steps
#print axioms after_query
end Alias29.U2752.SignerLog.CapIssue
