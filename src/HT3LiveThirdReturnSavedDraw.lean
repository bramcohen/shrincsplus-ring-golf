import HT3LaunchFourth2752
import HT3LaunchInsertFrame2752

/-! Statement and proofs; built by the lead before landing.

The saved draw survives the third return. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.saved_draw {m : Mode} {u w : MachineState} {j : Nat}
    (b : ThirdReturn m u w j) (d : SavedDraw u) : SavedDraw w := by
  refine d.move ?_
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl <;> exact b.keep _ (by decide +kernel) (by decide +kernel)

#print axioms ThirdReturn.saved_draw
end Alias29.U2752.HT3.Launch
