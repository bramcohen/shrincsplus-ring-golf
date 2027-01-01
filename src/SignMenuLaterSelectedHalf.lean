import SignMenuSelectedHalf
import SignMenuTipWord

/-! Statement and proofs; built by the lead before landing.

At a later opening state S that keeps the destination plus 16 word of the menu return and whose
register x17 is the destination, the half of the opening is the menu half of the selected side, read
from the original table byte: the two link reads of the result transport to S with the kept word. -/
namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Scan
open Scan.Reveal.Opening (Row)
set_option autoImplicit false

theorem Result.half_selected_later {s u t S : MachineState} {p : Word} {f a n : Nat} {q : Hash}
    (r : Result q s u t p f a n) (e : Entry s p f a n)
    (hx : S.getReg .x17 = (args s f a n).dest)
    (same : S.getMem ((args s f a n).dest + 16) = t.getMem ((args s f a n).dest + 16)) :
    Reveal.Opening.half S = MenuMiss.half (args s f a n).owner.toNat
      (if Row.half.side S then 1 else 0)
      (s.getByte ((args s f a n).table (if Row.half.side S then 1 else 0))).toNat := by
  have bnd := Scan.Stores.Menu.Table.bounds e.table e.valid e.degree
  have hl := (e.valid.link_keep (t := S) (s := t) (show 0 < 2 by decide) same).trans r.left
  have hr := (e.valid.link_keep (t := S) (s := t) (show 1 < 2 by decide) same).trans r.right
  exact Scan.Stores.Menu.half_selected e.valid bnd hx hl hr

#print axioms Result.half_selected_later
end Alias29.U2752.Signer.OwnerMenu
