import SignOwnerThirdQuarterInMenu
import SignPathSelectors

/-! Statement and proofs; built by the lead before landing.

At the return of the third menu call, when the selected half of the final state is the menu half, every
quarter child of the selected half is in the menu: the quarters field of the menu links. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Stores
set_option autoImplicit false

variable {A : Word → Prop} {old d s v t u y : MachineState} {p : Place} {n b k : Nat} {q : Hash}

theorem AfterThird.returned_selected_quarters (a : AfterThird A old d p n b q s v t u y k)
    {o i k' : Nat} {s' : MachineState} (ho : o < 64) (hi : i < 2) (hk : k' < 25)
    (hn : ∀ j < 2, Signer.MenuMiss.nonce s' k' j < 5)
    (pt : Signer.MenuMiss.Points o i k' t (Signer.MenuMiss.left s' o i k')
      (Signer.MenuMiss.right s' o i k'))
    (sel : Reveal.Opening.half y = Signer.MenuMiss.half o i k') :
    ∀ b, PathWire.InMenu (Reveal.Opening.Row.quarter.child y (Reveal.Opening.half y) b) := by
  intro b
  rw [sel]
  exact a.returned_quarter_inMenu ho hi hk hn pt b

#print axioms AfterThird.returned_selected_quarters
end Alias29.U2752.Signer.Scan.Attached.Route
