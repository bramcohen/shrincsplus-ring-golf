import SignLogRefusal2752
import SignLogCapFailure2752

namespace Alias29.U2752.LogCap
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog
open SignerLog.Refusal (Row)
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

theorem caller_zero (r : Row) (s : MachineState) (pc : s.pc = r.caller)
    (zero : s.getReg .x10 = 0) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = r.failure ∧ t.getReg .x2 = s.getReg .x2 ∧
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
  exact ⟨t,.step li four (.step check4 skip (.step check0 take step)),done,regs .x2,mem⟩

private def rejectWord : Row → BitVec 32
  | .ht0 => 0xbf0ff06f
  | .ht1 => 0xd54ff06f
  | .ht2 => 0xedcff06f
  | .owner4 => 0x9d4fa06f
  | .owner5 => 0x91cfa06f
  | .owner6 => 0x864fa06f

private theorem reject_jump (r : Row) (s : MachineState) (pc : s.pc = r.caller + 8) :
    Steps image s 1 1 (s.setPC 0x136c) := by
  let off := (0x136c - (r.caller + 8)).truncate 21
  have code : CodeAt image (r.caller + 8) [rejectWord r] := by
    cases r <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have op : fetch image s = some (.base (.JAL .x0 off)) :=
    (CodeAt.fetch code _ pc).trans (by cases r <;> rfl)
  have step : ordinaryStep s (.base (.JAL .x0 off)) =
      some (s.setPC (s.pc + signExtend21 off)) := rfl
  rw [pc,show r.caller + 8 + signExtend21 off = 0x136c by unfold off; cases r <;> rfl] at step
  exact .step op step (.refl _)

theorem caller_four (r : Row) (s : MachineState) (pc : s.pc = r.caller)
    (status : s.getReg .x10 = 4) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = 0x136c ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ q, t.getMem q = s.getMem q := by
  let u := (s.setReg .x6 4).setPC (r.caller + 4)
  let v := u.setPC (r.caller + 8)
  obtain ⟨first,_⟩ := zero_at r
  have li : fetch image s = some (.base (.ADDI .x6 .x0 4)) :=
    (CodeAt.fetch first _ pc).trans rfl
  have four : ordinaryStep s (.base (.ADDI .x6 .x0 4)) = some u := by
    change some ((s.setReg .x6 4).setPC (s.pc + 4)) = _
    rw [pc]
  have check4 : fetch image u = some (.base (.BNE .x10 .x6 8)) :=
    (CodeAt.fetch_at first 1 _ rfl u rfl).trans rfl
  have take : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    have z : u.getReg .x10 = 4 := status
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,z]
    change some (u.setPC (r.caller + 4 + 4)) = _
    rw [BitVec.add_assoc]
    rfl
  exact ⟨_,.step li four (.step check4 take (reject_jump r v rfl)),rfl,rfl,fun _ => rfl⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image)
open SignerLog.Refusal (Row)
open SignerLog.Scan (Both SavedFor failedStage)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
structure Back (entry tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (p : Place) (r : Row) (s : MachineState) : Prop where
  pc : s.pc = r.caller
  base : s.getReg .x2 = 0x18d0
  live : Active i j
  order : j ≤ i
  ix : s.getMem 0x18d0 = BitVec.ofNat 64 (i+1)
  paid : (s.getMem 0x18d8).toNat = j+1
  len : fs.length = j
  both : Both fs s
  carry : Carry entry tree h mark s
  saved : SavedFor s p (failedStage r)

theorem Back.exit {entry tree s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {r : Row}
    (d : Back entry tree h mark fs i j p r s) (w : Windows image)
    (tag : s.getReg .x10 = 0 ∨ s.getReg .x10 = 4) :
    FixedSegment image h (Cut (Ready entry tree h mark) (i+1) (j+1)) s 0 54 := by
  rcases tag with zero|four
  · obtain ⟨t,run,pc,sp,mem⟩ := caller_zero r s d.pc zero
    have save : SavedFor t p (failedStage r) := by
      have a := d.saved
      cases r <;> simp only [failedStage,SavedFor,mem] <;> exact a
    have point : t.pc = SignerLog.Scan.failurePC (failedStage r) :=
      pc.trans (by cases r <;> rfl)
    exact .steps run (failure w ⟨point,save⟩ (sp.trans d.base) d.live d.order
      ((mem _).trans d.ix) (by rw [mem,d.paid]) d.len (d.both.frame fun x _ => mem x)
      (d.carry.transfer fun x _ => mem x))
  · obtain ⟨t,run,pc,_,_⟩ := caller_four r s d.pc four
    have closed := (reject w.exit h t pc).bind
      (final := Cut (Ready entry tree h mark) (i+1) (j+1)) (b' := 0) (o' := 0)
      (fun _ no => no.elim)
    exact (FixedSegment.steps run closed).weaken le_rfl (by decide)
end

end Alias29.U2752.LogCap
