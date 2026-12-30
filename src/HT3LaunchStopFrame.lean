import HT3LaunchLazyDispatch2752
import HT3LaunchLazySavedFrame

/-! Statement and proofs; built by the lead before landing.

A stopped lazy search keeps every caller address, as long as its frame slot is in range. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Stop.callerFrame {m : Mode} {h : Hash} {s u z : MachineState} {c : Nat → Nat} {a : Draw}
    {k steps : Nat} (b : Stop m h s u z c a k steps) (hj : a.j ≤ 824) : CallerFrame u z := by
  rcases b.result with ⟨_,_,_,_,kept⟩ | ⟨_,_,exhausted⟩
  · exact CallerFrame.descend kept
  · exact exhausted.toSaved.callerFrame hj

#print axioms Stop.callerFrame
end Alias29.U2752.HT3.Launch.Group.Lazy
