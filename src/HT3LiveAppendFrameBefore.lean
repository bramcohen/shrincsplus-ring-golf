import HT3LaunchOffer2752

/-! Statement and proofs; built by the lead before landing.

At an append tip, a state with the frame register at the frame address and the scan register at the older
list address has the frame area ending before the scan cursor. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

theorem AppendTip.frame_before_cursor {m : Mode} {u v : MachineState} {j n : Nat} {a d : Word}
    (b : AppendTip m u j a d n) (frame : v.getReg .x4 = Frames.addr j) (cursor : v.getReg .x16 = a) :
    (v.getReg .x4).toNat + 8 ≤ (v.getReg .x16).toNat := by
  obtain ⟨h2,h824⟩ := b.bounds
  have fb := (frame_bounds (j := j) (by omega) h824).2
  obtain ⟨dlo,_,_⟩ := b.low
  rw [frame,cursor]
  omega

#print axioms AppendTip.frame_before_cursor
end Alias29.U2752.HT3.Launch.Group
