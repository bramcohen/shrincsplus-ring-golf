import HT3LaunchDrainedState
import HT3LaunchCallerDescend

/-! Statement and proofs; built by the lead before landing.

Stepping down from a drained row carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Drained.down_state {m : Mode} {entry s u v : MachineState} {w : List Word} {j : Nat}
    (d : Drained m s u v w j) (row : DrawRow u j) (a : CallerState entry u) :
    ∃ x, Steps m.image v 18 18 x ∧ Seeking m s x ((addr j+24) :: w) (2*j) ∧ Kept v x ∧
      CallerState entry x := by
  obtain ⟨x, steps, next, kept⟩ := d.down row
  have hj : j ≤ 824 := by
    have := row.hi
    omega
  exact ⟨x, steps, next, kept, (d.callerState hj a).descend kept⟩

#print axioms Drained.down_state
end Alias29.U2752.HT3.Launch.Group
