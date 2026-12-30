import SignLogCapIssueUnique2752
import SignLogUntilPrefix2752
import SignLogCapIssuePrefix2752

/-! Peel a known prefix off the front of a nonrejecting path to a successful halt
(docs/reduction/SignLogCapIssueTrace2752.md, Method). The machine is deterministic
and a halt has no successor, so the halt cannot lie strictly inside the prefix. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog.Scan.TargetStages.Issue (Prefix)
open KeygenPath (selfRunUntil)
set_option autoImplicit false

variable {im : Image} {h : Hash} {s t u v : MachineState} {i : Instruction}
    {k c : ℕ} {q : Query}

theorem peel_one (path : Issued.Path h im False (fun x => x = t) s)
    (halt : Issued.Halt im t) (op : fetch im s = some i) (step : ordinaryStep s i = some u) :
    Issued.Path h im False (fun x => x = t) u := by
  induction path with
  | next hp =>
    subst hp
    exact absurd (Option.some.inj (op.symm.trans halt.op)) (ordinaryStep_ne_ecall step)
  | steps run tail ih =>
    cases run with
    | refl => exact ih op step
    | step op' step' rest =>
      rw [op] at op'
      cases Option.some.inj op'
      rw [step] at step'
      cases Option.some.inj step'
      exact .steps rest tail
  | hash call _ _ =>
    exact absurd (Option.some.inj (op.symm.trans call.op)) (ordinaryStep_ne_ecall step)
  | miss allow => exact allow.elim
  | fault allow => exact allow.elim
  | stop allow => exact allow.elim

theorem peel_steps (path : Issued.Path h im False (fun x => x = t) s)
    (halt : Issued.Halt im t) (run : Steps im s k c u) :
    Issued.Path h im False (fun x => x = t) u := by
  induction run with
  | refl => exact path
  | step op step _ ih => exact ih (peel_one path halt op step)

theorem peel_hash (path : Issued.Path h im False (fun x => x = t) s)
    (halt : Issued.Halt im t) (call : Issued.QueryAt im q s) :
    Issued.Path h im False (fun x => x = t) (writeHash s (h q)) := by
  induction path with
  | next hp =>
    subst hp
    exact absurd (call.mode.symm.trans halt.mode) (by decide)
  | steps run tail ih =>
    cases run with
    | refl => exact ih call
    | step op' step' _ =>
      exact absurd (Option.some.inj (op'.symm.trans call.op)) (ordinaryStep_ne_ecall step')
  | hash call' tail _ =>
    have e := call'.input.symm.trans call.input
    subst e
    exact tail
  | miss allow => exact allow.elim
  | fault allow => exact allow.elim
  | stop allow => exact allow.elim

/-- Remove a whole nonrejecting prefix from the front. -/
theorem peel (pre : Issued.Path h im False (fun x => x = v) s)
    (path : Issued.Path h im False (fun x => x = t) s) (halt : Issued.Halt im t) :
    Issued.Path h im False (fun x => x = t) v := by
  induction pre with
  | next hp => subst hp; exact path
  | steps run _ ih => exact ih (peel_steps path halt run)
  | hash call _ ih => exact ih (peel_hash path halt call)
  | miss allow => exact allow.elim
  | fault allow => exact allow.elim
  | stop allow => exact allow.elim

theorem Arrived.peel {z : MachineState} (pre : Arrived z h v) (run : Arrived z h t)
    (halt : Issued.Halt SignerLog.History.im t) : Arrived v h t :=
  CapIssue.peel pre run halt

/-- `arrived_prefix` of SignLogCapIssueMiss2752, restated here so that this route
does not import SignLogCapIssueKey2752. -/
theorem arrived_of_prefix {stop : MachineState → Prop} {n : ℕ}
    (path : Prefix SignerLog.History.im h stop s t n) : Arrived s h t := by
  have eq : (evalWithAnswerFn h (selfRunUntil SignerLog.History.im stop n s)).1 = t := by
    have e := congrArg Prod.fst (path 0)
    rw [Nat.zero_add] at e
    exact e
  rw [← eq]
  exact stopped _ h stop n s

#print axioms arrived_of_prefix
#print axioms peel_one
#print axioms peel_steps
#print axioms peel_hash
#print axioms peel
#print axioms Arrived.peel
end Alias29.U2752.SignerLog.CapIssue
