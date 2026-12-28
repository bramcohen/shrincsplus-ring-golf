import HT3LaunchLazyResult2752

/-! Statement and proofs; built by the lead before landing.

If the end word of the frame before the pair call leaves room for two further records below the upper
limit, the new end word, advanced by one record, still leaves room for one. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {w : List Word} {n p i : Nat}

theorem Returned.space (b : Returned m h s u t v z a w n p i)
    (spare : (word u (addr a.j) 4).toNat + 64 ≤ 0x830000) :
    (word z (addr a.j) 4).toNat + 32 ≤ 0x830000 := by
  have fin := b.finish
  omega

#print axioms Returned.space
end Alias29.U2752.HT3.Launch.Group.Lazy
