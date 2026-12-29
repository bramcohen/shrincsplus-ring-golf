import HT3LaunchFifth2752
import HT3LaunchGroup1292752

/-! Statement and proofs; built by the lead before landing.

The fifth seek leaves frame 64 waiting on the label at 0x3c3030. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FifthSeek.waiting {m : Mode} {h : Hash} {s t u v : MachineState}
    (a : FifthSeek m h s t u v) :
    Group.Waiting v 64 0x3c3030 (TopSeek.label v 0x3c3030) :=
  ⟨a.step64, a.start, rfl, by unfold Group.slotOK; decide⟩

#print axioms FifthSeek.waiting
end Alias29.U2752.HT3.Launch
