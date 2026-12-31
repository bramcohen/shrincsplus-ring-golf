import SignLogPackPrefix2752
import SignLogSegments2752
import SignLogRefusal2752

namespace Alias29.U2752.SignerLog.Refusal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

open Alias29.U2752.SignerLog.Scan.TargetStages (stop)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)

def Row.test : Row → MachineState → Prop
  | .ht2 => Scan.TargetStages.stop .ht2
  | .ht1 => Scan.TargetStages.stop .ht1
  | .ht0 => Scan.TargetStages.stop .ht0
  | .owner4 | .owner5 | .owner6 => ownerStop

theorem Row.away (r : Row) (s : MachineState)
    (pc : s.pc = r.caller ∨ s.pc = r.caller + 4 ∨ s.pc = r.caller + 12 ∨
      s.pc = r.caller + 16) : ¬ r.test s := by
  cases r <;> simp only [Row.test, Scan.TargetStages.stop, ownerStop] <;>
    rcases pc with e|e|e|e <;> rw [e] <;> decide

theorem ordinary_one {h : Hash} {s t : MachineState} {test : MachineState → Prop}
    (go : ¬ test s) {c : ℕ} (run : Steps image s 1 c t) : Prefix image h test s t 1 := by
  cases run with
  | step op act tail =>
    cases tail
    exact Prefix.ordinary go op act

private theorem zero_at (r : Row) :
    CodeAt image r.caller [0x00400313,0x00651463] ∧
      CodeAt image (r.caller + 12) [0x00051463] := by
  cases r <;> constructor <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem zero_jump (r : Row) (s : MachineState) (pc : s.pc = r.caller + 16) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = r.failure ∧ (∀ i, t.getReg i = s.getReg i) ∧
      t.mem = s.mem ∧ (∀ x, t.getMem x = s.getMem x) := by
  cases r with
  | ht0 => exact Log.to_branch s pc
  | ht1 | ht2 =>
    exact Log.site (CodeAt.of_take (by decide) (by decide) (by decide) rfl) (by decide) rfl
      ⟨rfl,rfl⟩ (fun i => by cases i <;> rfl) rfl rfl s pc
  | owner4 => exact Log.to_owner₁ s pc
  | owner5 => exact Log.to_owner₂ s pc
  | owner6 => exact Log.to_owner₃ s pc


theorem Row.stopped_zero (h : Hash) (r : Row) (s : MachineState) (pc : s.pc = r.caller)
    (zero : s.getReg .x10 = 0) :
    ∃ t, Prefix image h r.test s t 4 ∧ t.pc = r.failure ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ q, t.getMem q = s.getMem q := by
  let u := (s.setReg .x6 4).setPC (r.caller + 4)
  let v := u.setPC (r.caller + 12)
  let y := v.setPC (r.caller + 16)
  obtain ⟨first,last⟩ := zero_at r
  have li : fetch image s = some (.base (.ADDI .x6 .x0 4)) :=
    (CodeAt.fetch first _ pc).trans rfl
  have four : ordinaryStep s (.base (.ADDI .x6 .x0 4)) = some u := by
    change some ((s.setReg .x6 4).setPC (s.pc + 4)) = _
    rw [pc]
  have check4 : fetch image u = some (.base (.BNE .x10 .x6 8)) :=
    (CodeAt.fetch_at first 1 _ rfl u rfl).trans rfl
  have skip : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    have z : u.getReg .x10 = 0 := zero
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,z]
    change some (u.setPC (r.caller + 4 + 8)) = _
    rw [BitVec.add_assoc]
    rfl
  have check0 : fetch image v = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch last v rfl).trans rfl
  have take : ordinaryStep v (.base (.BNE .x10 .x0 8)) = some y := by
    have z : v.getReg .x10 = 0 := zero
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,z]
    change some (v.setPC (r.caller + 12 + 4)) = _
    rw [BitVec.add_assoc]
    rfl

  obtain ⟨t,step,done,regs,_,mem⟩ := zero_jump r y rfl
  have a : Prefix image h r.test s u 1 := Prefix.ordinary (r.away s (.inl pc)) li four
  have b : Prefix image h r.test u v 1 :=
    Prefix.ordinary (r.away u (.inr (.inl rfl))) check4 skip
  have c : Prefix image h r.test v y 1 :=
    Prefix.ordinary (r.away v (.inr (.inr (.inl rfl)))) check0 take
  have d : Prefix image h r.test y t 1 :=
    ordinary_one (r.away y (.inr (.inr (.inr rfl)))) step
  exact ⟨t,((a.trans b).trans c).trans d,done,regs .x2,mem⟩

end Alias29.U2752.SignerLog.Refusal
