import KeygenHandoffFrame
import TopSeekCode

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the finish word of frame 257 is 0x48f7f8. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Handoff0.finish257 {sk : SecretKey} {s : MachineState} (a : Handoff0 sk s) :
    TopSeek.word s (HT3.Frames.addr 257) 4 = 0x48f7f8 := by
  have data := a.frameFields 257 (by decide) (by decide) (by decide) (by decide)
  have list : ((HT3.Frames.lists 257).truncate 32).zeroExtend 64 = 0x48f7f8 := by decide +kernel
  rw [TopSeek.word_eq_getWord32 (by decide)]
  exact (congrArg (BitVec.zeroExtend 64) data.finish).trans list

#print axioms Handoff0.finish257
end Alias29.U2752.KeygenPath
