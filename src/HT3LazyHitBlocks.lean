import HT3LaunchLazyExecute2752

/-! Statement and proofs; built by the lead before landing.

If one of the unconsumed partners of a lazy draw equals the drawn label, the transition cannot be the
exhausted one, so it performs exactly one HASH block. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u z : MachineState} {a : Draw}
  {w : List Word} {k n p i steps blocks : Nat}

theorem Transition.blocks_of_hit (b : Transition m h s u z a w k n p steps blocks)
    (hi : i < a.remaining) (hit : a.equal u i) : blocks = 1 := by
  rcases b.result with ⟨_,_,ex,_⟩ | ⟨one,_⟩
  · exact absurd hit (ex.skipped i hi)
  · exact one

#print axioms Transition.blocks_of_hit
end Alias29.U2752.HT3.Launch.Group.Lazy
