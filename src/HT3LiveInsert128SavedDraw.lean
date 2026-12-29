import HT3LaunchInsert1282752
import HT3LaunchInsertFrame2752

/-! Statement and proofs; built by the lead before landing.

The insertion at frame 128 keeps the saved draw. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem Insert128.savedDraw {m : Mode} {h : Hash} {s t u w x : MachineState}
    (j : Insert128 m h s t u w x) (d : SavedDraw u) : SavedDraw x := by
  refine d.move ?_
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl <;>
    exact j.join.keep _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

#print axioms Insert128.savedDraw
end Alias29.U2752.HT3.Launch
