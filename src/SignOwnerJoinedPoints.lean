import SignOwnerSecondPoints
import SignOwnerFirstPacket

/-! Statement and proofs; built by the lead before landing.

The insertion of the joined parent record at the first return changes only the words of the parent
record and the pointer cell of the tree. The link word of a half of the menu of an owner lies in the
menu range, which the insertion keeps, so the preserved quarter pointers of the half survive the
insertion. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem Joined.points {h : Height} {q : Hash} {s t : MachineState} (a : Joined h q s t)
    {o i k : Nat} {x y : Word} (ho : o < 64) (hi : i < 2) (hk : k < 25)
    (p : MenuMiss.Points o i k s x y) : MenuMiss.Points o i k t x y := by
  have ln := MenuMiss.links_nat ho hi hk
  have lo : 0x2060 ≤ (MenuMiss.links o i k).toNat := by
    unfold MenuMiss.menu at ln; omega
  have hi' : (MenuMiss.links o i k).toNat < 0x101000 := by
    unfold MenuMiss.menu at ln; omega
  have same := a.keep (MenuMiss.links o i k) (.inr (.inl ⟨lo,hi'⟩))
  unfold MenuMiss.Points
  rw [same]
  exact p

#print axioms Joined.points
end Alias29.U2752.Signer.Scan.Stores.Owner
