import HT3LaunchRetry2752
import HT3LaunchInsertFrame2752

/-! Statement and proofs; built by the lead before landing.

A retry of the draw at frame 256 keeps the saved draw. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Retry.savedDraw {m : Mode} {s z p : MachineState} (r : Retry m s z p)
    (d : SavedDraw z) : SavedDraw p := by
  refine d.move ?_
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl <;> exact (r.keep _ (by decide +kernel))

#print axioms Retry.savedDraw
end Alias29.U2752.HT3.Launch.Group
