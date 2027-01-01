import HT3LaunchGroupCompare2752
import HT3LaunchLazyJoin2752

/-! Statement and proofs; built by the lead before landing.

The table update after a comparison leaves every frame word strictly between the frame start and the
frame end unchanged, apart from the step word the update does not touch: the words of the frame lie
outside the destination record. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {v z u : MachineState} {j : Nat} {l r up dest : Word} {a : BitVec 256} {p : Nat}

theorem Compared.frame_read (c : Compared m v z j l r) (e : EmptyParent v (addr j) up dest p)
    (update : EmptyUpdate z u dest l r a p) (d : Word) (lo : 0 < d.toNat) (hi : d.toNat < 64) :
    u.getMem (addr j + d) = z.getMem (addr j + d) := by
  have low := e.nodeSpan.lo
  have high := e.nodeSpan.hi
  have before := e.before
  have small : MEMORY_BYTES < 2^64 := by decide
  have sum : (addr j + d).toNat = (addr j).toNat + d.toNat := BitVec.toNat_add_of_lt (by omega)
  refine update.keep _ ?_ (.inr (by omega)) (.inl (by omega))
  rw [c.frame]
  intro eq
  rw [eq] at sum
  omega

#print axioms Compared.frame_read
end Alias29.U2752.HT3.Launch.Group
