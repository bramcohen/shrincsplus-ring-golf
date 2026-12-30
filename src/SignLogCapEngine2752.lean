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

#print axioms engine_at
#print axioms seek_prefix
end Alias29.U2752.CapEngine
