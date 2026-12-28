import HT3LiveCrossStartApart

/-! Statement and proofs; built by the lead before landing.

A return that leaves the frame of index j below 412 untouched keeps the start word of the left child of the
frame. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem live_cross_start {u v : MachineState} {j : Nat} {l : Word} (hj : j < 412)
    (z : AfterZero (addr j) u v) (start : TopSeek.word u (addr (2*j)) 0 = l) :
    TopSeek.word v (addr (2*j)) 0 = l := by
  rw [← TopSeek.first_eq,TopSeek.first,z.keep _ (live_cross_start_apart hj)]
  exact (TopSeek.first_eq _ _).trans start

#print axioms live_cross_start
end Alias29.U2752.HT3.Launch.Group
