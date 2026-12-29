import HT3LaunchRefill1282752

/-! Statement and proofs; built by the lead before landing.

After the return at frame 256, the labels at 0x48f470 and 0x48f7f8 agree. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Return256.labels_agree {m : Mode} {h : Hash} {s t v u : MachineState}
    (a : Return256 m h s t v u) : TopSeek.label u 0x48f470 = TopSeek.label u 0x48f7f8 :=
  a.zero.trans a.waiting.zero.symm

#print axioms Return256.labels_agree
end Alias29.U2752.HT3.Launch.Group
