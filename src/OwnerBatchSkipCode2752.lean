import OwnerBatchCode2752

/-! At the first equal labels a nonroot pair goes to reuse.
A root compares the two pointers against the completed prefix. -/
namespace Alias29.U2752.OwnerBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site shift)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1700000

variable {b : Word} {i : Nat} {s : MachineState}

def skipCode : List (BitVec 32) :=
  [0x02621e63,0x01836683,0x000e6403,0x00168493,0x0014d493,0x00549493,0x008484b3,
   0x0a98f863,0x040e6403,0x00068493,0x0014d493,0x00549493,0x008484b3,0x08997c63,
   0xfa9ff06f]

theorem skip_at (h : Site b i) : CodeAt Signer.image (loc b (i+93)) skipCode := by
  cases h with
  | owner h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  | lower h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem root_test (h : Site b i) (pc : s.pc = loc b (i+93)) :
    Steps Signer.image s 1 1 (s.setPC
      (if s.getReg .x4 = s.getReg .x6 then loc b (i+94) else loc b (i+108))) := by
  refine step (skip_at h) 0 (inst := .BNE .x4 .x6 60) pc rfl ?_ rfl
  rw [classify_sound (m := .branch .ne .x4 .x6 60) rfl,Micro.exec,CmpOp.eval,pc,
    if_congr bne_iff_ne rfl rfl,show loc b (i+93)+4 = loc b (i+94) from shift 1,
    show loc b (i+93)+60 = loc b (i+108) from shift 15]
  split_ifs <;> first | rfl | contradiction

theorem nonroot (h : Site b i) (pc : s.pc = loc b (i+93))
    (ne : s.getReg .x4 ≠ s.getReg .x6) :
    Steps Signer.image s 1 1 (s.setPC (loc b (i+108))) := by
  simpa only [if_neg ne] using root_test h pc

end Alias29.U2752.OwnerBatch
