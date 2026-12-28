import SignOwnerPairChildren
import SignOwnerObservedZero

/-! Statement and proofs; built by the lead before landing.

Under the long-draw guard after the first pair, when the descent selects the parent record at the
index 1, the observed pair at the index 0 is the pair of the left and right records, and both are
entries of the owner list. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Stores
open OwnerPath (top)
set_option autoImplicit false

variable {A : Word → Prop} {old decoded s v t : MachineState} {p : Place} {n b : Nat} {q : Hash}

theorem AfterPair.matched_entries (r : AfterPair A old decoded p n b q s v t)
    (hx : t.getReg .x4 = (Route.height p).parentPtr + 64)
    {pr : Fin 4} {rr : Nat} (hj : 0 < top (PathWire.owner pr))
    (sel : OwnerPath.chosen rr 1 (PathWire.observed pr rr t) = (Route.height p).parentRecord) :
    Stores.OwnerOffer.Entry (PathWire.observed pr rr t 0).1 ∧
      Stores.OwnerOffer.Entry (PathWire.observed pr rr t 0).2 := by
  obtain ⟨eL,eR,_⟩ := owner_record_entries (Route.height p)
  exact PathWire.entries_observed_zero hj sel (r.matched_children hx) eL eR

#print axioms AfterPair.matched_entries
end Alias29.U2752.Signer.Scan.Attached.Route
