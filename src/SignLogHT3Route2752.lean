import Alias29Sim
import Uniform2752AskedReads

/-! See docs/reduction/SignLogHT3SliceTrace2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Asked (calls calls_bind calls_pure)
set_option autoImplicit false

inductive Route (im : Image) (h : Hash) :
    MachineState → MachineState → Nat → List Query → Prop where
  | refl {s} : Route im h s s 0 []
  | step {s t u i n qs} (op : fetch im s = some i) (run : ordinaryStep s i = some t)
      (tail : Route im h t u n qs) : Route im h s u (n+1) qs
  | hash {s u n qs} (op : fetch im s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
      (valid : hashArgumentsValid s = true)
      (tail : Route im h (writeHash s (h (hashInput s))) u n qs) :
      Route im h s u (n+1) (hashInput s :: qs)

variable {im : Image} {h : Hash} {s : MachineState} {M : Nat} {α : Type}
  {A : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}

private theorem same_calls {R : Execution → α → Nat → Nat → Prop}
    {x : OracleComp HashSpec Execution} (sim : ExecSim R x A) :
    calls h x = calls h A := by
  induction sim with
  | pure _ => rfl
  | @query_bind _ q f g _ ih =>
    change q :: calls h (f (h q)) = q :: calls h (g (h q))
    rw [ih]

private theorem close_sim (sim : SimRun im s A M P)
    (stop : ∀ t a c, P t a c → c.steps ≤ M → fetch im t = none) :
    ExecSim (fun e a _ _ => ∃ c, P e.state a c ∧ c.steps ≤ M) (execute im M s) A := by
  have close := sim M le_rfl (fun a => pure a)
    (fun e a _ _ => ∃ c, P e.state a c ∧ c.steps ≤ M)
  rw [bind_pure] at close
  apply close
  rintro t a c ⟨ok,_⟩ le
  cases M - c.steps with
  | zero => rw [execute]; exact .pure ⟨c,ok,le⟩
  | succ k => rw [execute,stop t a c ok le]; exact .pure ⟨c,ok,le⟩

private theorem execute_route (im : Image) (h : Hash) (M : Nat) (s : MachineState) :
    ∃ n ≤ M, Route im h s (evalWithAnswerFn h (execute im M s)).state n
      (calls h (execute im M s)) := by
  induction M generalizing s with
  | zero => rw [execute]; exact ⟨0,le_rfl,.refl⟩
  | succ M ih =>
    rw [execute]
    split
    · exact ⟨0,Nat.zero_le _,.refl⟩
    next op =>
      split
      next good =>
        obtain ⟨n,le,path⟩ := ih (writeHash s (h (hashInput s)))
        have eq : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true := by simpa using good
        simp only [evalWithAnswerFn_bind,
          evalWithAnswerFn_pure,calls_bind,calls_pure,List.append_nil]
        exact ⟨n+1,Nat.succ_le_succ le,.hash op eq.1 eq.2 path⟩
      · split <;> exact ⟨0,Nat.zero_le _,.refl⟩
    next i _ op =>
      split
      · exact ⟨0,Nat.zero_le _,.refl⟩
      next t run =>
        obtain ⟨n,le,path⟩ := ih t
        simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,calls_bind,calls_pure,
          List.append_nil]
        exact ⟨n+1,Nat.succ_le_succ le,.step op run path⟩

theorem route_of_sim (h : Hash) (sim : SimRun im s A M P)
    (stop : ∀ t a c, P t a c → c.steps ≤ M → fetch im t = none) :
    ∃ t c n, P t (evalWithAnswerFn h A) c ∧ c.steps ≤ M ∧ n ≤ M ∧
      Route im h s t n (calls h A) := by
  have closed := close_sim sim stop
  obtain ⟨c,ok,le⟩ := closed.eval h
  obtain ⟨n,bound,path⟩ := execute_route im h M s
  rw [same_calls closed] at path
  exact ⟨_,c,n,ok,le,bound,path⟩

#print axioms route_of_sim
end Alias29.U2752.SignerLog.HT3Return
