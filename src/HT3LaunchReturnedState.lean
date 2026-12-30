import HT3LaunchLazyResult2752
import HT3LaunchLazyTable2752
import HT3LaunchLazyReturnedStack
import HT3LaunchLazySavedFrame
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

A returned lazy pair append carries the caller state of the launch forward, as long as the frame slot is in range. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {w : List Word} {n p i : Nat}

theorem Returned.callerState {entry : MachineState} (b : Returned m h s u t v z a w n p i)
    (o : Output u w a.j n p) (hj : a.j ≤ 824) (state : CallerState entry u) :
    CallerState entry z := by
  have limit : (TopHash.slot t).toNat + 32 ≤ 0x830000 := by
    rw [b.choice.toSaved.slots.2]
    exact o.high
  exact state.move b.stack (CallerFrame.trans (b.choice.toSaved.callerFrame hj)
    (CallerFrame.inserted b.append.inserted b.choice.frame hj limit))

#print axioms Returned.callerState
end Alias29.U2752.HT3.Launch.Group.Lazy
