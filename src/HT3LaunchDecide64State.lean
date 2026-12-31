import HT3LaunchGroupDecision2752
import HT3LaunchFourRunState
import HT3LaunchComparedState

/-! Statement and proofs; built by the lead before landing.

The decision on frame 64 carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem decide64_state {m : Mode} {h : Hash} {entry s t u v : MachineState}
    {seed : BitVec 128} {ra sp : Word} (a : FifthSeek m h s t u v)
    (root : Loaded m h seed ra sp s) (state : CallerState entry v) :
    ∃ x z, Runs m h v z 664 1693 7 ∧ Decision64 m h s t u v x z ∧ CallerState entry z := by
  obtain ⟨x, z, run, d⟩ := decide64 a root
  have atX : CallerState entry x :=
    FourRun.callerState (j := 129) a.toSeeking d.before.group state
  exact ⟨x, z, run, d, d.compared.callerState (by decide) atX⟩

#print axioms decide64_state
end Alias29.U2752.HT3.Launch.Group
