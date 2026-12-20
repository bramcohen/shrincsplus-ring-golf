import Uniform2754HighSourceOrderedEventOrdBillFees
import Uniform2754HighSourceOrderedEventOrdBillIndex

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill
open Marker

def phaseCode : Phase → ℕ
  | none => 4
  | some d => d.val

theorem phaseCode_eq (p : Phase) (d : Fin 4) : phaseCode p = d.val ↔ p = some d := by
  cases p with
  | none =>
    simp only [phaseCode,reduceCtorEq,iff_false]
    omega
  | some a => simp [phaseCode,Fin.ext_iff]

theorem power_eq (p : Phase) (q m c : ℕ) :
    power (phaseCode p) q m c = exponent p q m c := by
  cases p with
  | none => simp [power,phaseCode,exponent]
  | some d =>
    have h : d.val ≠ 4 := by omega
    simp [power,phaseCode,exponent,h,freeSlots]

theorem day_eq (p : Phase) (c : ℕ) :
    day (phaseCode p) c = phaseCode (if 16 ≤ c then none else p) := by
  unfold day
  split <;> rfl

theorem factor_eq (F : ℕ) (f : Fin 4 → ℕ) (fee : ℕ → ℕ)
    (he : ∀ d : Fin 4, fee d.val = f d) (p : Phase) (c i : ℕ) (d : Fin 4) :
    factor F fee (phaseCode p) c i d.val =
      coeffInt f F (if 16 ≤ c then none else p) (mask i) d := by
  by_cases h : (if 16 ≤ c then none else p) = some d <;>
    simp [factor,day_eq,phaseCode_eq,he,coeffInt,mask,h]

#print axioms factor_eq
#print axioms power_eq
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
