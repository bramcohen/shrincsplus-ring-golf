import SignOwnerSecondRecords
import SignOwnerPairChildren

/-! Statement and proofs; built by the lead before landing.

When the draw after the first pair took the long route, the left record and the right record are
complete menu records at the resumed state, and the children of the parent record, read from the
decoded parent, are exactly these two records. The records were complete at the second visit
endpoint and neither the comparison, the insertion of the joined record nor the draw changes their
three words. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Stores
open Owner (Height)
set_option autoImplicit false

variable {A : Word → Prop} {old decoded s v t : MachineState} {p : Place} {n b : Nat} {q : Hash}

theorem AfterPair.matched_records (r : AfterPair A old decoded p n b q s v t)
    (hx : t.getReg .x4 = (Route.height p).parentPtr + 64) :
    (∃ a₁ a₂ : BitVec 256, MenuRecord t (Route.height p).leftRecord a₁ ∧
      MenuRecord t (Route.height p).rightRecord a₂) ∧
    Scan.Lower.children t (Route.height p).parentRecord =
      ((Route.height p).leftRecord, (Route.height p).rightRecord) := by
  refine ⟨?_,r.matched_children hx⟩
  obtain ⟨w,pair,draw⟩ := r.previous
  rcases pair.outcome with ⟨comp,_⟩|⟨w',k,comp,_,_,_,joined⟩
  · obtain ⟨w₂,sec,_,cmp,_⟩ := comp.trace
    obtain ⟨_,_,_,_,_,_,_,mL,mR⟩ := sec.menu_records
    exact ⟨_,_,
      ((mL.keep_compared (h := Route.height p) (by simp) cmp).keep_draw
        (h := Route.height p) (by simp) draw),
      ((mR.keep_compared (h := Route.height p) (by simp) cmp).keep_draw
        (h := Route.height p) (by simp) draw)⟩
  · obtain ⟨w₂,sec,_,cmp,_⟩ := comp.trace
    obtain ⟨_,_,_,_,_,_,_,mL,mR⟩ := sec.menu_records
    exact ⟨_,_,
      (((mL.keep_compared (h := Route.height p) (by simp) cmp).keep_joined
        (h := Route.height p) (by simp) joined).keep_draw (h := Route.height p) (by simp) draw),
      (((mR.keep_compared (h := Route.height p) (by simp) cmp).keep_joined
        (h := Route.height p) (by simp) joined).keep_draw (h := Route.height p) (by simp) draw)⟩

#print axioms AfterPair.matched_records
end Alias29.U2752.Signer.Scan.Attached.Route
