import HT3LaunchGroup1292752
import HT3LaunchInsertFrame2752

/-! Statement and proofs; built by the lead before landing.

The group four run over the slots of frame 129 keeps the saved draw. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FourRun.savedDraw {m : Mode} {h : Hash} {s v x : MachineState}
    (g : FourRun m h s v x changes516 129 slots129 16) (d : SavedDraw v) : SavedDraw x := by
  refine d.move ?_
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl <;> exact g.preserved.keep _ (by decide) (by decide) (by decide)

#print axioms FourRun.savedDraw
end Alias29.U2752.HT3.Launch.Group
