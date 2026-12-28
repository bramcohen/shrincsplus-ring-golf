import HT3LaunchLazyResult2752

/-! Statement and proofs; built by the lead before landing.

After the pair call returns, the slot of the final state is the end word of the returned frame. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {w : List Word} {n p i : Nat}

theorem Returned.slot_after (b : Returned m h s u t v z a w n p i) :
    TopHash.slot z = word z (addr a.j) 4 := by
  rw [TopHash.slot, b.frame, word, show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
    BitVec.add_zero]
  rfl

#print axioms Returned.slot_after
end Alias29.U2752.HT3.Launch.Group.Lazy
