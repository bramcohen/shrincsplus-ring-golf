import SignLogOwnerDispatch2752

/-! Preserve the mode and zero status through all three owner miss jumps. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.OwnerPath (Height entry resume height)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000


def MissBranches (im : Image) := ∀ l : Height, ∃ off : BitVec 21,
  (∀ y : MachineState, y.pc = resume l + 16 → fetch im y = some (.base (.JAL .x0 off))) ∧
  resume l + 16 + signExtend21 off = 0x8ce8

def missed (s : MachineState) := (s.setReg .x6 4).setPC 0x8ce8

theorem miss {im : Image} (branches : MissBranches im) (code : Branches im) (l : Height) (s : MachineState) (h : Hash)
    (pc : s.pc = resume l) (ok : s.getReg .x10 = 0) :
    Prefix im h ownerStop s (missed s) 4 := by
  have a := code.test l
  have b := code.hit l
  let u := (s.setReg .x6 4).setPC (resume l + 4)
  let v := (s.setReg .x6 4).setPC (resume l + 12)
  have load : fetch im s = some (.base (.ADDI .x6 .x0 4)) :=
    (CodeAt.fetch a s pc).trans rfl
  have one : ordinaryStep s (.base (.ADDI .x6 .x0 4)) = some u := by
    change some ((s.setReg .x6 4).setPC (s.pc+4)) = _
    rw [pc]
  have test : fetch im u = some (.base (.BNE .x10 .x6 8)) :=
    (CodeAt.fetch_at a 1 _ rfl u rfl).trans rfl
  have two : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    rw [classify_sound (m := .branch .ne .x10 .x6 8) rfl, Micro.exec,
      show u.getReg .x10 = 0 from ok,show u.getReg .x6 = 4 from rfl]
    cases l <;> rfl
  have test' : fetch im v = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch b v rfl).trans rfl
  let y := v.setPC (resume l + 16)
  have three : ordinaryStep v (.base (.BNE .x10 .x0 8)) = some y := by
    rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec,
      show v.getReg .x10 = 0 from ok,show v.getReg .x0 = 0 from rfl]
    cases l <;> rfl
  have g : ¬ ownerStop s := by unfold ownerStop; rw [pc]; cases l <;> decide
  have gu : ¬ ownerStop u := by
    unfold ownerStop
    rw [show u.pc = resume l + 4 from rfl]
    cases l <;> decide
  have gv : ¬ ownerStop v := by
    unfold ownerStop
    rw [show v.pc = resume l + 12 from rfl]
    cases l <;> decide

  have gy : ¬ ownerStop y := by
    unfold ownerStop
    rw [show y.pc = resume l + 16 from rfl]
    cases l <;> decide
  obtain ⟨off,op,target⟩ := branches l
  have jump : ordinaryStep y (.base (.JAL .x0 off)) = some (missed s) := by
    change some ((s.setReg .x6 4).setPC (resume l + 16 + signExtend21 off)) = _
    rw [target]
    rfl
  exact (((Prefix.ordinary g load one).trans (Prefix.ordinary gu test two)).trans
    (Prefix.ordinary gv test' three)).trans (Prefix.ordinary gy (op y rfl) jump)

#print axioms miss
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
