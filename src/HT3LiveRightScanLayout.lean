import HT3LiveRightScanReady
import TopTwins

/-! Statement and proofs; built by the lead before landing.

A right entry state is a layout for a twin scan over zero earlier entries. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.scan_layout {m : Mode} {s u : MachineState} {a : BitVec 256} (e : RightEntry m s u a) :
    TopTwins.Layout u 0 := by
  refine ⟨e.scan_ready,?_,?_⟩
  · rw [e.frame]
    decide
  · rw [e.frame,e.cursor]
    decide

#print axioms RightEntry.scan_layout
end Alias29.U2752.HT3.Launch
