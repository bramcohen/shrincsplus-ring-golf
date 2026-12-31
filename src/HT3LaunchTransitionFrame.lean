import HT3LaunchLazyExecute2752
import HT3LaunchLazyTable2752
import HT3LaunchLazySavedFrame
import HT3WorkspaceFrame

/-! Statement and proofs; built by the lead before landing.

A lazy transition keeps every caller address, as long as the frame slot is in range. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Transition.callerFrame {m : Mode} {h : Hash} {s u z : MachineState} {a : Draw} {w : List Word}
    {k n p steps blocks : Nat} (b : Transition m h s u z a w k n p steps blocks)
    (o : Output u w a.j n p) (hj : a.j ≤ 824) : CallerFrame u z := by
  rcases b.result with ⟨_,_,exhausted,_⟩ | ⟨_,_,t,v,_,_,back⟩
  · exact exhausted.toSaved.callerFrame hj
  · have limit : (TopHash.slot t).toNat + 32 ≤ 0x830000 := by
      rw [back.choice.toSaved.slots.2]
      exact o.high
    exact CallerFrame.trans (back.choice.toSaved.callerFrame hj)
      (CallerFrame.inserted back.append.inserted back.choice.frame hj limit)

#print axioms Transition.callerFrame
end Alias29.U2752.HT3.Launch.Group.Lazy
