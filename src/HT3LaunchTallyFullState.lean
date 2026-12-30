import HT3LaunchLazyTally2752
import HT3LaunchRequestFullState

/-! Statement and proofs; built by the lead before landing.

A full bottom request after an active tally halts the tally and carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Tally.full_state {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word}
    {entry s start u : MachineState} {c d : Nat → Nat} {j n draws pairs x y : Nat}
    (p : Tally m h s start u c d j n draws pairs x y false) (q : Request m u d j)
    (r : Loaded m h seed ra sp s) (full : d j = Frames.capacity j)
    (state : CallerState entry u) :
    ∃ z, Tally m h s start z c d j (n+4) draws pairs x y true ∧ CallerState entry z := by
  obtain ⟨z, out, _, _, state'⟩ := q.full_state p.inventory r full state
  exact ⟨z, by simpa using p.add out, state'⟩

#print axioms Tally.full_state
end Alias29.U2752.HT3.Launch.Group.Lazy
