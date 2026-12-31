import HT3LaunchLazyExecute2752
import HT3LaunchLazyTable2752
import HT3LaunchLazyReturnedStack
import HT3LaunchLazySavedFrame
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

A lazy transition carries the caller state of the launch forward, as long as the frame slot is in range. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Transition.callerState {m : Mode} {h : Hash} {entry s u z : MachineState} {a : Draw}
    {w : List Word} {k n p steps blocks : Nat} (b : Transition m h s u z a w k n p steps blocks)
    (o : Output u w a.j n p) (hj : a.j ≤ 824) (state : CallerState entry u) :
    CallerState entry z := by
  rcases b.result with ⟨_,_,exhausted,_⟩ | ⟨_,_,t,v,_,_,back⟩
  · exact state.move (exhausted.toSaved.regs .x2 (by decide)) (exhausted.toSaved.callerFrame hj)
  · have limit : (TopHash.slot t).toNat + 32 ≤ 0x830000 := by
      rw [back.choice.toSaved.slots.2]
      exact o.high
    exact state.move back.stack (CallerFrame.trans (back.choice.toSaved.callerFrame hj)
      (CallerFrame.inserted back.append.inserted back.choice.frame hj limit))

#print axioms Transition.callerState
end Alias29.U2752.HT3.Launch.Group.Lazy
