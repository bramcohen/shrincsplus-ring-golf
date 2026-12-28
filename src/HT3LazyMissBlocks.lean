import HT3LaunchLazyExecute2752

/-! Statement and proofs; built by the lead before landing.

A lazy draw that misses every remaining label uses no fixed HASH block. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Transition.blocks_of_miss {m : Mode} {h : Hash} {s u z : MachineState} {a : Draw}
    {w : List Word} {k n p steps blocks : Nat}
    (b : Transition m h s u z a w k n p steps blocks) (no : a.missed u a.remaining) : blocks = 0 := by
  rcases b.result with ⟨hb,_⟩ | ⟨_,i,t,v,_,_,back⟩
  · exact hb
  · exact (no i back.choice.lt back.choice.hit).elim

#print axioms Transition.blocks_of_miss
end Alias29.U2752.HT3.Launch.Group.Lazy
