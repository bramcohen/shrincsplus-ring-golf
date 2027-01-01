import HT3LaunchGroup1292752
import HT3LaunchFourRunState

/-! Statement and proofs; built by the lead before landing.

The ready record on frame 64 carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem ready64_state {m : Mode} {h : Hash} {entry s t u v : MachineState}
    {seed : BitVec 128} {ra sp : Word} (a : FifthSeek m h s t u v)
    (root : Loaded m h seed ra sp s) (state : CallerState entry v) :
    ∃ x, Ready64 m h s t u v x ∧ CallerState entry x := by
  obtain ⟨x, r⟩ := ready64 a root
  exact ⟨x, r, FourRun.callerState (j := 129) a.toSeeking r.group state⟩

#print axioms ready64_state
end Alias29.U2752.HT3.Launch.Group
