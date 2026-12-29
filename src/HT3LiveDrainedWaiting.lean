import HT3LaunchWaiting1282752

/-! Statement and proofs; built by the lead before landing.

The drain of the refilled draw keeps the waiting state of frame 128. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Drained.waiting128 {m : Mode} {s p q : MachineState}
    (a : Drained m s p q refillWrites 256) (w : Waiting128 p) : Waiting128 q := by
  refine w.move ?_
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> exact a.keep _ (by decide)

#print axioms Drained.waiting128
end Alias29.U2752.HT3.Launch.Group
