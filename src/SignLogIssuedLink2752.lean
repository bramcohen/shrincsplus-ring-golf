import SignLogSegments2752
import SignLogStoppedLink2752

/-! Turn a successful stopped computation into an interpreter exit.
One additional instruction is required for the final ECALL. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.KeygenPath (selfRunUntil)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {h : Hash} {s t : MachineState} {a b : ℕ}

theorem issued_success (yes : issued s = true) : Succeeds image h s 1 := by
  unfold issued at yes
  split at yes
  next hf =>
    obtain ⟨mode,code⟩ := of_decide_eq_true yes
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ n => simp [Riscv.execute,hf,mode,code]
  next => cases yes

theorem issued_link (link : ExitLink image h s t a) (yes : issued t = true) (room : a+1 ≤ b) :
    Succeeds image h s b :=
  link.success (issued_success yes) room

theorem stopped_success (stop : MachineState → Prop) (k : ℕ) :
    let e := evalWithAnswerFn h (selfRunUntil image stop k s)
    issued e.1 = true → e.2.steps + 1 ≤ b → Succeeds image h s b :=
  issued_link (stopped_link image h stop k s)

theorem owner_success (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) (target : ℕ)
    (ok : (evalWithAnswerFn h (owner v sa a p target)).2 = some ()) :
    let start := ownerStart v sa a p target
    let e := evalWithAnswerFn h
      (selfRunUntil image (fun s => s.pc = 0x8ce8 ∨ s.pc = 0x136c) CYCLE_LIMIT start)
    Succeeds image h start (e.2.steps + 1) := by
  rw [owner,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at ok
  intro start e
  change (if issued e.1 then some () else none) = some () at ok
  refine stopped_success (s := start) (fun s => s.pc = 0x8ce8 ∨ s.pc = 0x136c)
    CYCLE_LIMIT ?_ le_rfl
  change issued e.1 = true
  split at ok
  · assumption
  · cases ok

#print axioms issued_success
#print axioms issued_link
#print axioms stopped_success
#print axioms owner_success
end Alias29.U2752.SignerLog.Scan.TargetStages
