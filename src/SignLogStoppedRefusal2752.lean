import SignLogStoppedZero2752

namespace Alias29.U2752.SignerLog.Refusal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

open Alias29.U2752.SignerLog.Scan.TargetStages (stop)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)

theorem Row.before (r : Row) (s : MachineState)
    (pc : s.pc = r.stop ∨ s.pc = r.stop + 4 ∨ s.pc = r.stop + 84 ∨
      s.pc = r.stop + 84 + 4 ∨ s.pc = r.stop + 84 + 8) : ¬ r.test s := by
  cases r <;> simp only [Row.test, Scan.TargetStages.stop, ownerStop] <;>
    rcases pc with e|e|e|e|e <;> rw [e] <;> decide

private theorem stopped_test_at (r : Row) : CodeAt image r.stop [0xffc50493,0x04048863] := by
  cases r <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem stopped_miss_at (r : Row) :
    CodeAt image (r.stop + 84) [0x00000513,0x0001b083,0x00008067] := by
  cases r <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s : MachineState}

/-- The taken branch skips twenty words from the branch PC to the local miss. -/
theorem Row.stopped_test (h : Hash) (r : Row) (pc : s.pc = r.stop) (four : s.getReg .x10 = 4) :
    Prefix image h r.test s ((s.setReg .x9 0).setPC (r.stop + 84)) 2 := by
  let u := (s.setReg .x9 0).setPC (r.stop + 4)
  have code := stopped_test_at r
  have sub : fetch image s = some (.base (.ADDI .x9 .x10 (-4))) :=
    (CodeAt.fetch code s pc).trans rfl
  have first : ordinaryStep s (.base (.ADDI .x9 .x10 (-4))) = some u := by
    change some ((s.setReg .x9 (s.getReg .x10 + (-4#64))).setPC (s.pc+4)) = _
    rw [pc,four]
    rfl
  have test : fetch image u = some (.base (.BEQ .x9 .x0 80)) :=
    (CodeAt.fetch_at code 1 _ rfl u rfl).trans rfl
  have taken : ordinaryStep u (.base (.BEQ .x9 .x0 80)) =
      some ((s.setReg .x9 0).setPC (r.stop + 84)) := by
    change some (u.setPC (r.stop + 4 + 80)) = _
    rw [BitVec.add_assoc]
    rfl
  exact (Prefix.ordinary (r.before s (.inl pc)) sub first).trans
    (Prefix.ordinary (r.before u (.inr (.inl rfl))) test taken)

theorem Row.stopped_return (h : Hash) (r : Row) (pc : s.pc = r.stop) (four : s.getReg .x10 = 4)
    (base : s.getReg .x3 = r.control) (link : s.getMem r.control = r.caller) :
    Prefix image h r.test s (returned r s) 5 := by
  let u := (s.setReg .x9 0).setPC (r.stop + 84)
  let v := (u.setReg .x10 0).setPC (r.stop + 84 + 4)
  let z := (v.setReg .x1 r.caller).setPC (r.stop + 84 + 8)
  have code := stopped_miss_at r
  have li : fetch image u = some (.base (.ADDI .x10 .x0 0)) :=
    (CodeAt.fetch code u rfl).trans rfl
  have zero : ordinaryStep u (.base (.ADDI .x10 .x0 0)) = some v := rfl
  have ld : fetch image v = some (.base (.LD .x1 .x3 0)) :=
    (CodeAt.fetch_at code 1 _ rfl v rfl).trans rfl
  have load : ordinaryStep v (.base (.LD .x1 .x3 0)) = some z := by
    rw [classify_sound (m := .load .d .x1 .x3 0#64) rfl, Micro.exec, BitVec.add_zero,
      show v.getReg .x3 = r.control from base, LoadKind.width,
      if_pos (show accessValid r.control 8 = true by cases r <;> decide), LoadKind.read,
      show v.getMem r.control = r.caller from link, show v.pc = r.stop+84+4 from rfl,
      BitVec.add_assoc]
    rfl
  have ret := Steps.of_ret code 2 rfl z rfl
  rw [show z.getReg .x1 = r.caller from rfl,
    show r.caller &&& ~~~1#64 = r.caller by cases r <;> rfl] at ret
  have a : Prefix image h r.test u v 1 :=
    Prefix.ordinary (r.before u (.inr (.inr (.inl rfl)))) li zero
  have b : Prefix image h r.test v z 1 :=
    Prefix.ordinary (r.before v (.inr (.inr (.inr (.inl rfl))))) ld load
  have c : Prefix image h r.test z (returned r s) 1 :=
    ordinary_one (r.before z (.inr (.inr (.inr (.inr rfl))))) ret
  exact (((r.stopped_test h pc four).trans a).trans b).trans c

theorem Row.stopped_refusal (h : Hash) (r : Row) (pc : s.pc = r.stop)
    (four : s.getReg .x10 = 4) (base : s.getReg .x3 = r.control)
    (link : s.getMem r.control = r.caller) :
    ∃ t, Prefix image h r.test s t 9 ∧ t.pc = r.failure ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨t,run,done,stack,mem⟩ := r.stopped_zero h (returned r s) rfl rfl
  exact ⟨t,(r.stopped_return h pc four base link).trans run,done,stack,mem⟩

end Alias29.U2752.SignerLog.Refusal
