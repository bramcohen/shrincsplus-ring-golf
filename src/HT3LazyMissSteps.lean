import HT3LazyMissBlocks

/-! Statement and proofs; built by the lead before landing.

A lazy transition that misses every partner takes exactly the exhaustion steps. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem Transition.steps_of_miss {m : Mode} {h : Hash} {s u z : MachineState} {a : Draw}
    {w : List Word} {k n p steps blocks : Nat}
    (b : Transition m h s u z a w k n p steps blocks) (no : a.missed u a.remaining) :
    steps = k + (4*a.remaining + 5) := by
  have zero := b.blocks_of_miss no
  rcases b.result with ⟨_,price,_,_⟩ | ⟨one,_⟩
  · exact price
  · omega

#print axioms Transition.steps_of_miss
end Alias29.U2752.HT3.Launch.Group.Lazy
