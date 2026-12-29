import HT3LaunchWaiting1282752

/-! Statement and proofs; built by the lead before landing.

The append of the refilled draw keeps the waiting state of frame 128. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Appended.waiting128 {m : Mode} {h : Hash} {s u v y : MachineState}
    (out : Appended m h s u v y renewed 512 0x4bbb50 0x4bbb70 1) (w : Waiting128 u) :
    Waiting128 y := by
  refine w.move ?_
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;>
    exact out.preserved.keep _ (by decide) (by decide) (by decide)

#print axioms Appended.waiting128
end Alias29.U2752.HT3.Launch.Group
