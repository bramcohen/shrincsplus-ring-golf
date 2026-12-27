import SignPathPointers
import SignOwnerThirdDraw

/-! Statement and proofs; built by the lead before landing.

The owner pair at the first parent: when the selected parent of the descent is the record `x` whose
children are `(L, R)`, the observed pair at the index 0 is `(L, R)`, and it is linked as soon as `L`
and `R` are entries of the owner list. The left, right and third records of every owner height are
such entries. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerPath (top chosen)
set_option autoImplicit false

theorem observed_zero {k : Fin 4} {r : Nat} {s : MachineState} (hj : 0 < top (owner k))
    {x L R : Word} (sel : chosen r 1 (observed k r s) = x) (c : Lower.children s x = (L, R)) :
    observed k r s 0 = (L, R) := by
  rw [← observed_next hj, sel, c]

theorem entries_observed_zero {k : Fin 4} {r : Nat} {s : MachineState} (hj : 0 < top (owner k))
    {x L R : Word} (sel : chosen r 1 (observed k r s) = x) (c : Lower.children s x = (L, R))
    (eL : Stores.OwnerOffer.Entry L) (eR : Stores.OwnerOffer.Entry R) :
    Stores.OwnerOffer.Entry (observed k r s 0).1 ∧ Stores.OwnerOffer.Entry (observed k r s 0).2 := by
  rw [observed_zero hj sel c]
  exact ⟨eL, eR⟩

#print axioms observed_zero
#print axioms entries_observed_zero
end Alias29.U2752.Signer.Scan.PathWire

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores
open Owner (Height)
set_option autoImplicit false

theorem owner_record_entries (h : Height) :
    Stores.OwnerOffer.Entry h.leftRecord ∧ Stores.OwnerOffer.Entry h.rightRecord ∧
      Stores.OwnerOffer.Entry (thirdRecord h) := by
  unfold Stores.OwnerOffer.Entry
  cases h <;> decide

#print axioms owner_record_entries
end Alias29.U2752.Signer.Scan.Attached.Route
