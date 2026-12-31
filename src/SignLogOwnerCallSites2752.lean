import SignLogOwnerPairedEntry2752
import SignLogOwnerPairedScan2752
import SignStoreOwnerExit

/-! Capped owner calls at all three search heights.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Append (one loaded Accept Outcome)
open SignerLog (image)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t : MachineState} {xs : List Word} {q : Word}

def scanning (h : Height) (s : MachineState) :=
  (s.setReg .x1 (h.seek+152+4)).setPC 0x3c18

def appending (h : Height) (s : MachineState) :=
  (s.setReg .x1 (h.seek+528+4)).setPC 0x3c54

private theorem call_at {w : BitVec 32} {a off : Word} (site : CodeAt SignerLog.image a [w])
    (pc : s.pc = a) (op : (decodeInstruction w).bind classify = some (.jal .x1 off))
    (cost : (decodeInstruction w).map instructionCycles = some 1) :
    Steps SignerLog.image s 1 1 ((s.setReg .x1 (a+4)).setPC (a+off)) := by
  refine one (CodeAt.fetch_at site 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) op cost ?_
  rw [Micro.exec,pc]

def scanWord : Height → BitVec 32
  | .four => 0xbe8fc0ef | .five => 0xc05fb0ef | .six => 0xba0fb0ef

def appendWord : Height → BitVec 32
  | .four => 0xaacfc0ef | .five => 0xac9fb0ef | .six => 0xa64fb0ef

theorem call_scan (pc : s.pc = h.seek+152) : Steps SignerLog.image s 1 1 (scanning h s) := by
  have site : CodeAt SignerLog.image (h.seek+152) [scanWord h] := by
    cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  cases h
  · exact call_at (off := 0x3c18 - (Height.four.seek+152)) site pc rfl rfl
  · exact call_at (off := 0x3c18 - (Height.five.seek+152)) site pc rfl rfl
  · exact call_at (off := 0x3c18 - (Height.six.seek+152)) site pc rfl rfl

theorem call_append (pc : s.pc = h.seek+528) : Steps SignerLog.image s 1 1 (appending h s) := by
  have site : CodeAt SignerLog.image (h.seek+528) [appendWord h] := by
    cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  cases h
  · exact call_at (off := 0x3c54 - (Height.four.seek+528)) site pc rfl rfl
  · exact call_at (off := 0x3c54 - (Height.five.seek+528)) site pc rfl rfl
  · exact call_at (off := 0x3c54 - (Height.six.seek+528)) site pc rfl rfl

theorem full_exit (pc : s.pc = h.seek+600) : Steps SignerLog.image s 1 1 (s.setPC h.miss) := by
  have site : CodeAt SignerLog.image (h.seek+600) [0x22c0006f] := by
    cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  refine one (m := .jal .x0 0x22c)
    (CodeAt.fetch_at site 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
  rw [Micro.exec,pc]
  cases h <;> rfl

theorem append_return (out : Outcome (LogHeads.Append.loaded (appending h s)) t q xs 256) :
    (Accept s xs 256 → t.pc = h.seek+576) ∧ (¬ Accept s xs 256 → t.pc = h.miss) := by
  have link : (LogHeads.Append.loaded (appending h s)).getReg .x1 = h.seek+528+4 := by
    rw [LogHeads.Append.loaded,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ Reg.x9 Reg.x1 _ (by decide),
      appending,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]
  exact ⟨fun ok => (out.saved ok).1.trans (by rw [link]; cases h <;> decide),
    fun bad => (out.miss bad).1.trans (by rw [link]; cases h <;> decide)⟩

#print axioms call_at
#print axioms call_scan
#print axioms call_append
#print axioms full_exit
#print axioms append_return
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
