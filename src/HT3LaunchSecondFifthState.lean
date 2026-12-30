import HT3LaunchFifth2752
import HT3WorkspaceFirst
import HT3LaunchSecondInsertionState
import HT3LaunchFourthSeekState

/-! Statement and proofs; built by the lead before landing.

The fifth seek that follows the second insertion carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem SecondInsertion.fifth_state {m : Mode} {h : Hash} {entry s v t u : MachineState} {k : Nat}
    {seed : BitVec 128} {ra sp : Word} (b : SecondInsertion m h s v t u)
    (a : FourthSeek m h s v k) (r : Loaded m h seed ra sp s) (state : CallerState entry s) :
    ∃ z, Runs m h u z 147 294 1 ∧ FifthSeek m h s t u z ∧ CallerState entry z := by
  obtain ⟨z, run, tip⟩ := b.fifth a r
  have su := b.callerState (a.callerState r state)
  have stack : z.getReg .x2 = u.getReg .x2 :=
    (tip.live.regs .x2 (by simp)).trans (((b.regs .x2 (by simp)).trans a.stack).symm)
  exact ⟨z, run, tip, su.move stack tip.callerFrame⟩

#print axioms SecondInsertion.fifth_state
end Alias29.U2752.HT3.Launch
