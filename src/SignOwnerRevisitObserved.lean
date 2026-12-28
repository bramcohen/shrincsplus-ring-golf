import SignOwnerRevisitRecords
import SignOwnerLastSibling

/-! Statement and proofs; built by the lead before landing.

After a third decision that inserted a joined record and a draw of 39 steps, if the descent selects
the parent record at the index 1, the observed pair at the index 0 is the pair of the third record
and the right record of the height. Both are entries of the owner list, and the selected sibling at
the top of the owner path is the parent of the root of one of them, as a number below the radix
bound of a node. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Stores
open Owner (Height)
open OwnerPath (top)
set_option autoImplicit false

variable {A : Word → Prop} {old d s v t u y : MachineState} {p : Place} {n b k : Nat} {q : Hash}

theorem AfterThird.revisit_observed (a : AfterThird A old d p n b q s v t u y k) (hk : k = 39)
    {pr : Fin 4} {r : Nat} (hj : 0 < top (PathWire.owner pr))
    (sel : OwnerPath.chosen r 1 (PathWire.observed pr r y) = (Route.height p).parentRecord) :
    (Stores.OwnerOffer.Entry (PathWire.observed pr r y 0).1 ∧
      Stores.OwnerOffer.Entry (PathWire.observed pr r y 0).2) ∧
    ∃ a : BitVec 256,
      HT3.value (PathWire.ownerNode pr r (PathWire.observed pr r y) y (top (PathWire.owner pr))).1
          (PathWire.ownerNode pr r (PathWire.observed pr r y) y (top (PathWire.owner pr))).2 =
        (PathMerge.parent a).toNat ∧
      HT3.value (PathWire.ownerNode pr r (PathWire.observed pr r y) y (top (PathWire.owner pr))).1
          (PathWire.ownerNode pr r (PathWire.observed pr r y) y (top (PathWire.owner pr))).2 <
        131 * 2^120 := by
  obtain ⟨⟨a₁,a₂,mL,mR⟩,ch⟩ := a.revisit_records hk
  obtain ⟨_,eR,eL⟩ := owner_record_entries (Route.height p)
  have c := PathWire.observed_zero hj sel ch
  rw [c]
  exact ⟨⟨eL,eR⟩,PathWire.owner_last_value c mL mR⟩

#print axioms AfterThird.revisit_observed
end Alias29.U2752.Signer.Scan.Attached.Route
