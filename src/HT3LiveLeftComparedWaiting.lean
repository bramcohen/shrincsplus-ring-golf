import HT3LaunchWaiting1282752
import HT3LaunchLeftCompare2752

/-! Statement and proofs; built by the lead before landing.

The compare of the left partner at frame 256 keeps the waiting state of frame 128. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LeftCompared.waiting128 {m : Mode} {y t : MachineState} {d r : Word}
    (c : LeftCompared m y t 256 d r) (w : Waiting128 y) : Waiting128 t := by
  refine w.move ?_
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> exact c.keep _ (by decide)

#print axioms LeftCompared.waiting128
end Alias29.U2752.HT3.Launch.Group
