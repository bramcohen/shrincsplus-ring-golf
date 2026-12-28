import HT3LaunchLazyResult2752
import HT3LaunchEmptyRead2752

/-! Statement and proofs; built by the lead before landing.

For the first insertion of a lazy output, the original empty slot is recovered: the slot of the
state before the insertion, the end word of the input frame and the start word after the insertion
are all the start word of the frame of the input. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {w : List Word} {p i : Nat}

theorem Returned.slot_before (b : Returned m h s u t v z a w 0 p i) (o : Output u w a.j 0 p) :
    TopHash.slot t = word u (addr a.j) 0 := by
  obtain ⟨_,slot⟩ := b.choice.slots
  rw [slot]
  exact BitVec.eq_of_toNat_eq (by have := o.count; omega)

theorem Returned.empty_start (b : Returned m h s u t v z a w 0 p i) (o : Output u w a.j 0 p) :
    TopHash.start z = word u (addr a.j) 0 := by
  rw [← b.slot_before o]
  exact (empty_slot b.append.inserted).symm

#print axioms Returned.slot_before
#print axioms Returned.empty_start
end Alias29.U2752.HT3.Launch.Group.Lazy
