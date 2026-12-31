import LeafAllReturnedPc
import LeafAllReturnedSaved
import SignLogTopInstall

/-! Statement and proofs; built by the lead before landing.

After the leaf call returns, the nine port steps and the frame installer run and leave the installed state. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem leaf_install {h : Hash} {seed : BitVec 128} {s v L : MachineState}
    (leaves : TopCall.Leaves 0x5808 s v) (call : LeafAll.Returned .sign h seed v L) :
    ∃ u z k c, Steps image L 9 9 u ∧ TopCall.Ports 0x5808 L u ∧
      Steps image u k c z ∧ k ≤ c ∧ c ≤ 60915 ∧ HT3.Frames.Exit 0x583c u z ∧
      HT3.Before.Initial z (s.getReg .x1) :=
  top_install (LeafAll.returned_pc leaves call) (LeafAll.returned_saved leaves call)

#print axioms leaf_install
end Alias29.U2752.SignerLog
