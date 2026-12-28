import KeygenHandoffFrame
import TopSeekCode

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the parent word of frame 257 is the address of frame 128. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Handoff0.parent257 {sk : SecretKey} {s : MachineState} (a : Handoff0 sk s) :
    TopSeek.word s (HT3.Frames.addr 257) 20 = HT3.Frames.addr 128 := by
  have data := a.frameFields 257 (by decide) (by decide) (by decide) (by decide)
  rw [TopSeek.word_eq_getWord32 (by decide)]
  first
    | exact congrArg (BitVec.zeroExtend 64) data.parent
    | exact (congrArg (BitVec.zeroExtend 64) data.parent).trans (by decide +kernel)

#print axioms Handoff0.parent257
end Alias29.U2752.KeygenPath
