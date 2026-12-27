import SignMenuTipLinks
import SignOwnerWinningFrame
import SignMenuCellLink

/-! Statement and proofs; built by the lead before landing.

The two preserved quarter pointers of a half record of the menu are kept by every run that retains
the menu range: the word at the link address of the half lies in the range `0x70000` to `0xfffff`
that `Retains` fixes, so `MenuMiss.Points` transports from the state before the run to the state
after it, for any pair of pointers. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem Retains.points {s t : MachineState} {o i k : Nat} {x y : Word} (keep : Retains s t)
    (ho : o < 64) (hi : i < 2) (hk : k < 25) (p : Signer.MenuMiss.Points o i k s x y) :
    Signer.MenuMiss.Points o i k t x y := by
  have e := MenuCell.inMenu (Signer.MenuMiss.half_cell ho hi hk)
  obtain ⟨lo, up, _⟩ := e
  have e48 : (Signer.MenuMiss.w 48).toNat = 48 := by decide
  have ln : (Signer.MenuMiss.links o i k).toNat = (Signer.MenuMiss.half o i k).toNat + 48 := by
    rw [Signer.MenuMiss.links, BitVec.toNat_add, e48, Nat.mod_eq_of_lt]
    omega
  have same : t.getMem (Signer.MenuMiss.links o i k) = s.getMem (Signer.MenuMiss.links o i k) :=
    keep _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  unfold Signer.MenuMiss.Points
  rw [same]
  exact p

#print axioms Retains.points
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
