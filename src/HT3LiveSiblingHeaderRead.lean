import HT3LaunchSibling2752
import HT3FrameInstall2752

/-! Statement and proofs; built by the lead before landing.

A sibling pair state for frame 256 keeps the word 32 bytes into frame 256 as it was. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SiblingPair.header_read {m : Mode} {x w : MachineState} {l r : Word}
    (b : SiblingPair m x w (Frames.addr 256) l r) :
    w.getMem (Frames.addr 256 + 32) = x.getMem (Frames.addr 256 + 32) :=
  b.keep (Frames.addr 256 + 32) (by decide)

#print axioms SiblingPair.header_read
end Alias29.U2752.HT3.Launch
