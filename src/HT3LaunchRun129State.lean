import HT3LaunchGroup1292752
import HT3LaunchFourRunState

/-! Statement and proofs; built by the lead before landing.

The four-tip run from the fifth seek carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem run129_state {m : Mode} {h : Hash} {entry s t u v : MachineState}
    {seed : BitVec 128} {ra sp : Word} (a : FifthSeek m h s t u v)
    (root : Loaded m h seed ra sp s) (state : CallerState entry v) :
    ∃ x, Runs m h v x 639 1668 7 ∧ FourRun m h s v x changes516 129 slots129 16 ∧
      CallerState entry x := by
  obtain ⟨x, run, g⟩ := run129 a root
  exact ⟨x, run, g, FourRun.callerState (j := 129) a.toSeeking g state⟩

#print axioms run129_state
end Alias29.U2752.HT3.Launch.Group
