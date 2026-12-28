import SignOwnerThirdReturnedPoints

/-! Statement and proofs; built by the lead before landing.

At the return of the third menu call, every quarter child of the final state is in the menu: the
pointers preserved at the return (`AfterThird.returned_points`) are exactly those that make the
quarter child a cell of the menu (`quarter_inMenu_points`), for either selector. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Stores
set_option autoImplicit false

variable {A : Word → Prop} {old d s v t u y : MachineState} {p : Place} {n b k : Nat} {q : Hash}

theorem AfterThird.returned_quarter_inMenu (a : AfterThird A old d p n b q s v t u y k)
    {o i k' : Nat} {s' : MachineState} (ho : o < 64) (hi : i < 2) (hk : k' < 25)
    (hn : ∀ j < 2, Signer.MenuMiss.nonce s' k' j < 5)
    (pt : Signer.MenuMiss.Points o i k' t (Signer.MenuMiss.left s' o i k')
      (Signer.MenuMiss.right s' o i k')) (sel : Bool) :
    PathWire.InMenu (Reveal.Opening.Row.quarter.child y (Signer.MenuMiss.half o i k') sel) :=
  Scan.quarter_inMenu_points ho hi hk hn (a.returned_points ho hi hk pt) sel

#print axioms AfterThird.returned_quarter_inMenu
end Alias29.U2752.Signer.Scan.Attached.Route
