import KeygenHandoffFrame
import HT3LaunchThird2752

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the third seek state still has the installed header word of frame 514. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open LeafMark (Mode)
set_option autoImplicit false

theorem Handoff0.third_header514 {sk : SecretKey} {m : Mode} {h : Hash} {s v : MachineState}
    (a : Handoff0 sk s) (f : ThirdSeek m h s v) :
    v.getMem (HT3.Frames.addr 514 + 32) = 0x23100 := by
  have data := a.frameFields 514 (by decide) (by decide) (by decide) (by decide)
  rw [f.keep _ (by unfold thirdSafe; decide)]
  first | exact data.header.trans (by decide +kernel) | exact data.header.trans rfl

#print axioms Handoff0.third_header514
end Alias29.U2752.KeygenPath
