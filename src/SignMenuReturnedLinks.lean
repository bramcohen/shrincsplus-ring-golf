import SignMenuHalfLinks

/-! Statement and proofs; built by the lead before landing.

After the menu returns, the two half children read at the tip `x17 = dest` are the two half
pointers of the entry: the child read through the link slot of side `b` is the 32-bit link word
stored by the menu, which is the half pointer of that side, and a half pointer is a menu pointer of
the opening. -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid)
open Reveal.Opening (Row)
set_option autoImplicit false
set_option maxRecDepth 8500

variable {s t : MachineState} {g : Args}

private theorem zext_trunc {x : Word} (h : x.toNat < 2^32) :
    (x.truncate 32).zeroExtend 64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
  exact Nat.mod_eq_of_lt (by omega)

theorem Returned.half_child (r : Returned g s t) (v : Valid g) (bnd : Bounds g s)
    (hx : t.getReg .x17 = g.dest) (b : Bool) :
    Row.half.child t (t.getReg .x17) b = Cached.ptr g s (if b then 1 else 0) := by
  have ok : PathWire.InMenu (Cached.ptr g s (if b then 1 else 0)) :=
    ptr_inMenu v bnd (by cases b <;> decide)
  have small : (Cached.ptr g s (if b then 1 else 0)).toNat < 2^32 := by
    obtain ⟨_, hi, _⟩ := ok
    omega
  rw [Row.child, hx]
  cases b
  · have e : Row.half.addr g.dest false = g.link 0 := by
      rw [Row.addr, Args.link, show (atByte 0 <<< (2 : Nat)) = 0#64 from rfl, BitVec.add_zero]
      simp [Row.offset, signExtend12]
    rw [e, r.left]
    exact zext_trunc small
  · have e : Row.half.addr g.dest true = g.link 1 := by
      rw [Row.addr, Args.link]
      simp [Row.offset, signExtend12, atByte]
      bv_omega
    rw [e, r.right]
    exact zext_trunc small

theorem Returned.half_inMenu (r : Returned g s t) (v : Valid g) (bnd : Bounds g s)
    (hx : t.getReg .x17 = g.dest) (b : Bool) :
    PathWire.InMenu (Row.half.child t (t.getReg .x17) b) := by
  rw [r.half_child v bnd hx b]
  exact ptr_inMenu v bnd (by cases b <;> decide)

#print axioms Returned.half_child
#print axioms Returned.half_inMenu
end Alias29.U2752.Signer.Scan.Stores.Menu
