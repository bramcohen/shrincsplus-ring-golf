import SignLogUntilPrefix2752
import SignLogImage2752
import Alias29Reloc

/-! Final pack status on the log image. See SignLogAgreement2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

def ownerStop (s : MachineState) := s.pc = 0x8ce8 ∨ s.pc = 0x136c

private theorem pack_at : CodeAt image 0x74ac
    [0x00051463,0xebdf906f,0x00000513,0x00100293,0x00000073] :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s : MachineState} {h : Hash}

theorem checked (pc : s.pc = 0x74ac) :
    Prefix image h ownerStop s (s.setPC (if s.getReg .x10 ≠ 0 then 0x74b4 else 0x74b0)) 1 := by
  have op : fetch image s = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at pack_at 0 _ rfl s pc).trans rfl
  apply Prefix.ordinary (by unfold ownerStop; rw [pc]; decide) op
  rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec, pc]
  simp only [CmpOp.eval, bne_iff_ne, show s.getReg .x0 = 0 from rfl]
  rfl

def packedState (s : MachineState) :=
  ((s.setReg .x10 0).setReg .x5 1).setPC 0x74bc

theorem packed (pc : s.pc = 0x74ac) (ok : s.getReg .x10 ≠ 0) :
    Prefix image h ownerStop s (packedState s) 3 := by
  have test := checked (h := h) pc
  rw [if_pos ok] at test
  let u := s.setPC 0x74b4
  let v := (s.setReg .x10 0).setPC 0x74b8
  have op : fetch image u = some (.base (.ADDI .x10 .x0 0)) :=
    (CodeAt.fetch_at pack_at 2 _ rfl u rfl).trans rfl
  have mode : fetch image v = some (.base (.ADDI .x5 .x0 1)) :=
    (CodeAt.fetch_at pack_at 3 _ rfl v rfl).trans rfl
  have first : Prefix image h ownerStop u v 1 :=
    Prefix.ordinary (by change ¬ ((0x74b4 : Word) = 0x8ce8 ∨ (0x74b4 : Word) = 0x136c); decide) op rfl
  have last : Prefix image h ownerStop v (packedState s) 1 :=
    Prefix.ordinary (by change ¬ ((0x74b8 : Word) = 0x8ce8 ∨ (0x74b8 : Word) = 0x136c); decide) mode rfl
  exact (test.trans first).trans last

theorem packed_op (s : MachineState) :
    fetch image (packedState s) = some (.base .ECALL) :=
  (CodeAt.fetch_at pack_at 4 _ rfl _ rfl).trans rfl

theorem rejected (pc : s.pc = 0x74ac) (no : s.getReg .x10 = 0) :
    Prefix image h ownerStop s (s.setPC 0x136c) 2 := by
  have test := checked (h := h) pc
  rw [if_neg (not_not.mpr no)] at test
  let u := s.setPC 0x74b0
  have op : fetch image u = some (.base (.JAL .x0 (BitVec.ofInt 21 (-24900)))) :=
    (CodeAt.fetch_at pack_at 1 _ rfl u rfl).trans rfl
  have jump : ordinaryStep u (.base (.JAL .x0 (BitVec.ofInt 21 (-24900)))) =
      some (s.setPC 0x136c) := by
    change some (s.setPC (0x74b0 + signExtend21 (BitVec.ofInt 21 (-24900)))) = _
    rw [show 0x74b0 + signExtend21 (BitVec.ofInt 21 (-24900)) = 0x136c by decide +kernel]
  have go : ¬ ownerStop u := by
    change ¬ ((0x74b0 : Word) = 0x8ce8 ∨ (0x74b0 : Word) = 0x136c)
    decide
  exact test.trans (Prefix.ordinary go op jump)

#print axioms checked
#print axioms packed
#print axioms packed_op
#print axioms rejected
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
