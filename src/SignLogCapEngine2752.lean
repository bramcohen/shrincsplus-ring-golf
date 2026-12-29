import SignLogCapSeek2752
import SignLogCapCode2752

/-! The capped HT2 engine from seek (0x4f2c) to the return at 0x541c, and
symbolic blocks for the cut points of the search beyond the shared seek
steps: the leaf record, the pair hash, the record build, the twin scan and
the record return. See docs/reduction/SignLogCapSearch2752.md. -/

namespace Alias29.U2752.CapEngine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc out)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

theorem engine_at : CodeAt SignerLog.image 0x4f2c engine :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem seek_prefix : (engine.take 65) = LogHeap.Seek.words .ht2 := by decide

variable {im : Image} {s : MachineState}

/-- Word 157 calls the indexed Append routine at 0x3c54. -/
theorem appendCall (c : CodeAt im 0x4f2c engine) (pc : s.pc = 0x51a0) :
    Steps im s 1 1 ((s.setReg .x1 0x51a4).setPC 0x3c54) := by
  refine LogHeads.Append.one (m := .jal .x1 (0x3c54 - 0x51a0))
    (c.fetch_at 157 _ rfl s (by rw [pc]; rfl)) rfl rfl ?_
  rw [Micro.exec,pc]
  rfl

#print axioms engine_at
#print axioms seek_prefix
#print axioms appendCall
end Alias29.U2752.CapEngine
