import SignLogRefusal2752
import SignLogPackPrefix2752

/-! Upgrade the local refusal steps to prefixes of the stopped
owner interpreter. See SignLogOwnerReturn2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Refusal (Row returned)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

variable {s t : MachineState} {h : Hash}

private theorem single (go : ¬ ownerStop s) {c : ℕ} (run : Steps image s 1 c t) :
    Prefix image h ownerStop s t 1 := by
  cases run with
  | step op step tail =>
    cases tail
    exact Prefix.ordinary go op step

private theorem test_at (r : Row) : CodeAt image r.stop [0xffc50493,0x04048863] := by
  cases r <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem miss_at (r : Row) :
    CodeAt image (r.stop + 84) [0x00000513,0x0001b083,0x00008067] := by
  cases r <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem refusal_test (r : Row) (pc : s.pc = r.stop) (four : s.getReg .x10 = 4) :
    Prefix image h ownerStop s ((s.setReg .x9 0).setPC (r.stop + 84)) 2 := by
  let u := (s.setReg .x9 0).setPC (r.stop + 4)
  have code := test_at r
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
  have start : ¬ ownerStop s := by unfold ownerStop; rw [pc]; cases r <;> decide
  have next : ¬ ownerStop u := by
    unfold ownerStop
    rw [show u.pc = r.stop + 4 from rfl]
    cases r <;> decide
  exact (Prefix.ordinary start sub first).trans (Prefix.ordinary next test taken)

theorem refusal_return (r : Row) (pc : s.pc = r.stop) (four : s.getReg .x10 = 4)
    (base : s.getReg .x3 = r.control) (link : s.getMem r.control = r.caller) :
    Prefix image h ownerStop s (returned r s) 5 := by
  let u := (s.setReg .x9 0).setPC (r.stop + 84)
  let v := (u.setReg .x10 0).setPC (r.stop + 84 + 4)
  let z := (v.setReg .x1 r.caller).setPC (r.stop + 84 + 8)
  have code := miss_at r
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
  have a : ¬ ownerStop u := by unfold ownerStop; rw [show u.pc = r.stop+84 from rfl]; cases r <;> decide
  have b : ¬ ownerStop v := by unfold ownerStop; rw [show v.pc = r.stop+84+4 from rfl]; cases r <;> decide
  have c : ¬ ownerStop z := by unfold ownerStop; rw [show z.pc = r.stop+84+8 from rfl]; cases r <;> decide
  exact (refusal_test r pc four).trans ((Prefix.ordinary a li zero).trans
    ((Prefix.ordinary b ld load).trans (single c ret)))

#print axioms single
#print axioms test_at
#print axioms miss_at
#print axioms refusal_test
#print axioms refusal_return
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
