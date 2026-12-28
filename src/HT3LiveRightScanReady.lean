import HT3LaunchRightStore2752
import TopTwinsCode

/-! Statement and proofs; built by the lead before landing.

A right entry state is ready for a twin scan over zero earlier entries. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.scan_ready {m : Mode} {s u : MachineState} {a : BitVec 256}
    (e : RightEntry m s u a) : TopTwins.Ready u 0 := by
  refine ⟨?_,?_,?_⟩ <;> simp only [e.cursor,e.slot] <;> decide

#print axioms RightEntry.scan_ready
end Alias29.U2752.HT3.Launch
