import HT3LazyMissBlocks
import LeafAllChain

/-! Statement and proofs; built by the lead before landing.

A lazy transition that misses every remaining partner is a run without HASH blocks. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Transition.run_of_miss {m : Mode} {h : Hash} {s u z : MachineState} {a : Draw}
    {w : List Word} {k n p steps blocks : Nat}
    (b : Transition m h s u z a w k n p steps blocks) (no : a.missed u a.remaining) :
    Runs m h u z steps steps 0 := by
  have zero := b.blocks_of_miss no
  exact LeafAll.price_eq b.run rfl (by rw [zero, Nat.mul_zero, Nat.add_zero]) zero

#print axioms Transition.run_of_miss
end Alias29.U2752.HT3.Launch.Group.Lazy
