import HT3LaunchRefill1282752

/-! Statement and proofs; built by the lead before landing.

The compare of the left partner at frame 128 keeps the high half of the parent answer in the new slot. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem left_compared_keep_high {m : Mode} {h : Hash} {s t v u w : MachineState} {d r : Word}
    (a : Return256 m h s t v u) (c : LeftCompared m u w 128 d r) :
    w.getMem 0x48f478 = TopHash.high (parentAnswer h t) := by
  exact (c.keep 0x48f478 (by decide +kernel)).trans a.record.2.1

#print axioms left_compared_keep_high
end Alias29.U2752.HT3.Launch.Group
