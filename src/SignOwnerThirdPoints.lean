import SignOwnerSecondPoints
import SignOwnerThirdPacket

/-! Statement and proofs; built by the lead before landing.

The insertion of the joined record at the third menu changes only the parent record and the
pointer cell of the tree. The link word of a half of the menu of an owner lies in the menu range,
which the insertion keeps, so the preserved quarter pointers of the half survive it. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores
open Owner (Height)
set_option autoImplicit false

theorem ThirdJoined.points {h : Height} {q : Hash} {s t : MachineState} (a : ThirdJoined h q s t)
    {o i k : Nat} {x y : Word} (ho : o < 64) (hi : i < 2) (hk : k < 25)
    (p : Signer.MenuMiss.Points o i k s x y) : Signer.MenuMiss.Points o i k t x y := by
  have ln := Signer.MenuMiss.links_nat ho hi hk
  have lo : 0x2060 ≤ (Signer.MenuMiss.links o i k).toNat := by
    unfold Signer.MenuMiss.menu at ln; omega
  have hi' : (Signer.MenuMiss.links o i k).toNat < 0x101000 := by
    unfold Signer.MenuMiss.menu at ln; omega
  have same := a.keep (Signer.MenuMiss.links o i k) (.inr (.inl ⟨lo,hi'⟩))
  unfold Signer.MenuMiss.Points
  rw [same]
  exact p

#print axioms ThirdJoined.points
end Alias29.U2752.Signer.Scan.Attached.Route
