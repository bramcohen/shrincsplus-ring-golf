import SignMenuSelectedHalf
import SignMenuTipWord
import SignMenuPoints

/-! Statement and proofs; built by the lead before landing.

The links of a menu hold at a later opening state, in place of the menu return, when the one word at
the destination plus 16 of the menu is kept, when the opening state retains the quarter pointers of
the return, and when its register points to the destination of the menu. The side of the half is the
one of the opening state. -/
namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Scan
open Scan.Reveal.Opening (Row)
set_option autoImplicit false

theorem Result.winner_menu_links {s u t S s' : MachineState} {p : Word} {f a n : Nat} {q : Hash}
    (r : Result q s u t p f a n) (e : Entry s p f a n)
    (keep : Scan.Stores.OwnerOffer.Batch.Retains t S)
    (hx : S.getReg .x17 = (args s f a n).dest)
    (same : S.getMem ((args s f a n).dest + 16) = t.getMem ((args s f a n).dest + 16))
    (hn : ∀ j < 2, MenuMiss.nonce s' ((s.getByte ((args s f a n).table
      (if Row.half.side S then 1 else 0))).toNat) j < 5)
    (l : MenuMiss.Points (args s f a n).owner.toNat (if Row.half.side S then 1 else 0)
      (s.getByte ((args s f a n).table (if Row.half.side S then 1 else 0))).toNat t
      (MenuMiss.left s' (args s f a n).owner.toNat (if Row.half.side S then 1 else 0)
        (s.getByte ((args s f a n).table (if Row.half.side S then 1 else 0))).toNat)
      (MenuMiss.right s' (args s f a n).owner.toNat (if Row.half.side S then 1 else 0)
        (s.getByte ((args s f a n).table (if Row.half.side S then 1 else 0))).toNat)) :
    Scan.PathWire.MenuLinks S := by
  have bnd := Scan.Stores.Menu.Table.bounds e.table e.valid e.degree
  have hb : (if Row.half.side S then 1 else 0) < 2 := by cases Row.half.side S <;> decide
  have hl := (e.valid.link_keep (t := S) (s := t) (show 0 < 2 by decide) same).trans r.left
  have hr := (e.valid.link_keep (t := S) (s := t) (show 1 < 2 by decide) same).trans r.right
  exact Scan.PathWire.MenuLinks.of_links e.valid bnd hx hl hr e.valid.owner hb
    (bnd.half_index _ hb) hn (keep.points e.valid.owner hb (bnd.half_index _ hb) l)
    (Scan.Stores.Menu.half_selected e.valid bnd hx hl hr)

#print axioms Result.winner_menu_links
end Alias29.U2752.Signer.OwnerMenu
