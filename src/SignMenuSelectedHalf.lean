import SignMenuTipLinks

/-! Statement and proofs; built by the lead before landing.

The half that the opening selects is the half of the table: with the destination register
equation and the two preserved half link words, the selected half of the opening state is
`MenuMiss.half` at the owner, at the Boolean-selected side and at the table byte of that side.
With it the menu links of the owner tip need neither the selection premise nor the index bounds. -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid)
open Reveal.Opening (Row)
set_option autoImplicit false

variable {s t : MachineState} {g : Args}

theorem half_selected (v : Valid g) (bnd : Bounds g s) (hx : t.getReg .x17 = g.dest)
    (hl : t.getWord32 (g.link 0) = (Cached.ptr g s 0).truncate 32)
    (hr : t.getWord32 (g.link 1) = (Cached.ptr g s 1).truncate 32) :
    Reveal.Opening.half t = MenuMiss.half g.owner.toNat (if Row.half.side t then 1 else 0)
      (s.getByte (g.table (if Row.half.side t then 1 else 0))).toNat := by
  have hb : (if Row.half.side t then 1 else 0) < 2 := by cases Row.half.side t <;> decide
  unfold Reveal.Opening.half
  rw [Row.chosen, half_child_links v bnd hx hl hr]
  exact ptr_half v hb

#print axioms half_selected
end Alias29.U2752.Signer.Scan.Stores.Menu

namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Scan
open Scan.Reveal.Opening (Row)
set_option autoImplicit false

theorem Result.menuLinks_selected {s u t s' : MachineState} {p : Word} {f a n : Nat} {q : Hash}
    (r : Result q s u t p f a n) (e : Entry s p f a n)
    (hx : t.getReg .x17 = (args s f a n).dest)
    (hn : ∀ j < 2, MenuMiss.nonce s' ((s.getByte ((args s f a n).table
      (if Row.half.side t then 1 else 0))).toNat) j < 5)
    (l : MenuMiss.Points (args s f a n).owner.toNat (if Row.half.side t then 1 else 0)
      (s.getByte ((args s f a n).table (if Row.half.side t then 1 else 0))).toNat t
      (MenuMiss.left s' (args s f a n).owner.toNat (if Row.half.side t then 1 else 0)
        (s.getByte ((args s f a n).table (if Row.half.side t then 1 else 0))).toNat)
      (MenuMiss.right s' (args s f a n).owner.toNat (if Row.half.side t then 1 else 0)
        (s.getByte ((args s f a n).table (if Row.half.side t then 1 else 0))).toNat)) :
    Scan.PathWire.MenuLinks t := by
  have bnd := Scan.Stores.Menu.Table.bounds e.table e.valid e.degree
  have hb : (if Row.half.side t then 1 else 0) < 2 := by cases Row.half.side t <;> decide
  exact r.menuLinks e hx e.valid.owner hb (bnd.half_index _ hb) hn l
    (Scan.Stores.Menu.half_selected e.valid bnd hx r.left r.right)

#print axioms Result.menuLinks_selected
end Alias29.U2752.Signer.OwnerMenu
