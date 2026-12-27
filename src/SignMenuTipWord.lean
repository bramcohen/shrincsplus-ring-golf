import SignMenuTipLinks
import SignOwnerPrefixFields

/-! Statement and proofs; built by the lead before landing.

The two half link words of the destination of the owner menu live in the single memory word at the
destination plus 16. A later state that keeps this one word keeps both link reads of the result, so
the two half children read at a later opening state are the table pointers, with the destination
register equation at that state. -/
namespace Alias29.U2752.Signer.Scan.Stores.Cached
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {g : Args} {s t : MachineState} {i : Nat}

theorem Valid.link_aligned (v : Valid g) (hi : i < 2) :
    alignToDword (g.link i) = g.dest + 16 := by
  have := v.aligned
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, v.link_nat hi, v.dest_add _ (by decide),
    show (16 : Word).toNat = 16 from rfl]
  omega

theorem Valid.link_keep (v : Valid g) (hi : i < 2)
    (same : t.getMem (g.dest + 16) = s.getMem (g.dest + 16)) :
    t.getWord32 (g.link i) = s.getWord32 (g.link i) := by
  unfold MachineState.getWord32
  rw [v.link_aligned hi, same]

#print axioms Valid.link_aligned
#print axioms Valid.link_keep
end Alias29.U2752.Signer.Scan.Stores.Cached

namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Scan
open Scan.Reveal.Opening (Row)
set_option autoImplicit false

theorem Result.half_inMenu_later {s u t t' : MachineState} {p : Word} {f a n : Nat} {q : Hash}
    (r : Result q s u t p f a n) (e : Entry s p f a n)
    (same : t'.getMem ((args s f a n).dest + 16) = t.getMem ((args s f a n).dest + 16))
    (hx : t'.getReg .x17 = (args s f a n).dest) (b : Bool) :
    Scan.PathWire.InMenu (Row.half.child t' (t'.getReg .x17) b) :=
  Scan.Stores.Menu.half_inMenu_links e.valid
    (Scan.Stores.Menu.Table.bounds e.table e.valid e.degree) hx
    ((e.valid.link_keep (by decide) same).trans r.left)
    ((e.valid.link_keep (by decide) same).trans r.right) b

#print axioms Result.half_inMenu_later
end Alias29.U2752.Signer.OwnerMenu
