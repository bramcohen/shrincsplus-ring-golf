import HT3LaunchGroupSide2752

/-! Statement and proofs; built by the lead before landing.

At the frame of the even child 2j, the frame obtained by flipping bit 6 of the frame address is the
frame of the odd child, which is a span of 64 bytes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem live_even_sibling_span {u : MachineState} {j : Nat} (hj : j < 412)
    (frame : u.getReg .x4 = addr (2*j)) : TopSeek.Span (u.getReg .x4 ^^^ 64) 64 := by
  rw [frame,(siblings ⟨j,hj⟩).1]
  have other := (frame_bounds (j := 2*j+1) (by omega) (by omega)).1
  exact ⟨other.align,other.hi⟩

#print axioms live_even_sibling_span
end Alias29.U2752.HT3.Launch.Group
