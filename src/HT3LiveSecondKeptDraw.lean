import HT3LaunchInsertFrame2752

/-! Statement and proofs; built by the lead before landing.

A state that agrees with a saved-draw state away from the step word of frame 64 is a saved-draw state. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem savedDraw_of_away64 {x y : MachineState} (d : SavedDraw x)
    (keep : ∀ q, q ≠ Frames.addr 64 + 24 → y.getMem q = x.getMem q) : SavedDraw y := by
  refine d.move ?_
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl <;> exact keep _ (by decide +kernel)

#print axioms savedDraw_of_away64
end Alias29.U2752.HT3.Launch
