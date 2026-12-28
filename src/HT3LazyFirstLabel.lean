import HT3LazyEmptySlot

/-! Statement and proofs; built by the lead before landing.

For the first lazy insertion into an output with modulus one, the label stored at the original empty
slot of the input frame is zero: the saved record keeps the label modulo one, and the slot before the
insertion is the start word of the frame. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {w : List Word} {i : Nat}

theorem Returned.first_label (b : Returned m h s u t v z a w 0 1 i) (o : Output u w a.j 0 1) :
    TopSeek.label z (word u (addr a.j) 0) = 0 := by
  have hrec := b.append.record.label
  rw [Nat.mod_one] at hrec
  have clear : extractWord32 (z.getMem (TopHash.slot t + 24#64)) 0 = 0 :=
    BitVec.eq_of_toNat_eq hrec
  rw [← b.slot_before o]
  change (extractWord32 (z.getMem (TopHash.slot t + alignToDword (BitVec.ofNat 64 24)))
    (byteOffset (BitVec.ofNat 64 24) / 4)).zeroExtend 64 = 0
  rw [show alignToDword (BitVec.ofNat 64 24) = 24#64 from rfl,
    show byteOffset (BitVec.ofNat 64 24) / 4 = 0 from rfl, clear]
  rfl

#print axioms Returned.first_label
end Alias29.U2752.HT3.Launch.Group.Lazy
