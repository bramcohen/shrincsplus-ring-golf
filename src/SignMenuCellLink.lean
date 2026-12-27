import SignMenuMiss2752
import SignPathSelectors

/-! Statement and proofs; built by the lead before landing.

A menu cell of the miss arm is a menu pointer of the opening: its address is aligned, lies in the
64 owner slices and leaves room for the 56 bytes of a record below the strict menu ceiling
`0x100000`. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem MenuCell.inMenu {o i : Nat} {x : Word} (c : Signer.MenuMiss.Cell o i x) :
    PathWire.InMenu x := by
  obtain ⟨ho, al, lo, hi, _⟩ := c
  unfold Signer.MenuMiss.menu at lo hi
  unfold PathWire.InMenu
  omega

#print axioms MenuCell.inMenu
end Alias29.U2752.Signer.Scan
