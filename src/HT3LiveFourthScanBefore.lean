import HT3LaunchFourthStore2752
import TopTwins

/-! Statement and proofs; built by the lead before landing.

A fresh entry of the fourth tip has its frame register eight bytes below its cursor. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_scan_before {m : Mode} {h : Hash} {v u : MachineState} {a : BitVec 256}
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a) :
    (u.getReg .x4).toNat + 8 ≤ (u.getReg .x16).toNat := by
  rw [e.frame, e.cursor]
  decide +kernel

#print axioms FreshEntry.fourth_scan_before
end Alias29.U2752.HT3.Launch
