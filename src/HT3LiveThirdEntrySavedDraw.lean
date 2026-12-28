import HT3LaunchFourth2752
import HT3LaunchInsertFrame2752

/-! Statement and proofs; built by the lead before landing.

The saved draw survives the third entry. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdEntry.saved_draw {m : Mode} {h : Hash} {s v u : MachineState}
    (e : ThirdEntry m h s v u) (d : SavedDraw v) : SavedDraw u := by
  refine d.move ?_
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl <;> exact e.keep _ (.inr (by decide +kernel)) (.inl (by decide +kernel))

#print axioms ThirdEntry.saved_draw
end Alias29.U2752.HT3.Launch
