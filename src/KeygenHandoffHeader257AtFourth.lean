import KeygenHandoffFrame
import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the fourth seek state still has the installed header word of frame 257. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false
open HT3.Launch

theorem Handoff0.header257_at_fourth {sk : SecretKey} {h : Hash} {s v : MachineState} {k : Nat}
    (a : Handoff0 sk s) (f : FourthSeek .keygen h s v k) :
    v.getMem (HT3.Frames.addr 257 + 32) = 0x13200 := by
  have data := a.frameFields 257 (by decide) (by decide) (by decide) (by decide)
  rw [f.keep _ (by first | decide | (unfold thirdSafe; decide)) (by decide) (by decide)]
  exact data.header.trans (by decide)

#print axioms Handoff0.header257_at_fourth
end Alias29.U2752.KeygenPath
