import HT3LazyHitBlocks
import LeafAllChain

/-! Statement and proofs; built by the lead before landing.

A matching lazy draw runs exactly one HASH block, so its execution cost is the steps plus 147. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u z : MachineState} {a : Draw}
  {w : List Word} {k n p i steps blocks : Nat}

theorem Transition.run_of_hit (b : Transition m h s u z a w k n p steps blocks)
    (hi : i < a.remaining) (hit : a.equal u i) : Runs m h u z steps (steps + 147) 1 := by
  have one := b.blocks_of_hit hi hit
  exact LeafAll.price_eq b.run rfl (by rw [one, Nat.mul_one]) one

#print axioms Transition.run_of_hit
end Alias29.U2752.HT3.Launch.Group.Lazy
