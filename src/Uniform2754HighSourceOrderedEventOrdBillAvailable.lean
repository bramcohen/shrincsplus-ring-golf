import Uniform2754HighSourceOrderedEventOrdBillVerified
import Uniform2754HighSourceOrderedEventOrdBillPhase

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill
open Marker

theorem tag_eq (p : Phase) (i : ℕ) :
    tag (phaseCode p) i = Raw.code (forcedMask p (mask i)) := by
  have h (d : Fin 4) : flag (phaseCode p) i d.val = (forcedMask p (mask i) d).toNat := by
    by_cases he : p = some d
    · simp [flag,he,phaseCode,forcedMask]
    have hn := (phaseCode_eq p d).not.mpr he
    simp [flag,hn,forcedMask,he,mask]
  rw [Raw.code,←h 0,←h 1,←h 2,←h 3]
  rfl

theorem raw_phase (p : Phase) : phaseCode p = Raw.phaseCode p := by cases p <;> rfl

theorem available {k : Fin 3} {b : Fin 11} {p : Phase} {q m t R : ℕ}
    {w : ℕ → ℕ → ℕ}
    (h : Profile (Raw.representative b.val) (Raw.skip k b) (phaseCode p) q m t R w) :
    Raw.Available k b p q m t R (liftWords w) := by
  intro c hc
  apply all_masks
  intro i hi
  have hr := (h c (by omega) i hi).certified
  rw [lift_mask w c i hi]
  rw [day_eq,tag_eq,raw_phase,here,away] at hr
  by_cases ho : 16 ≤ c
  · simp only [if_pos ho] at hr ⊢
    exact hr
  simp only [if_neg ho] at hr ⊢
  have he : (if phaseCode p = 4 then q-max c m else q-m-c) = freeSlots p q m c - c := by
    cases p with
    | none => simp [phaseCode,freeSlots]
    | some d => simp [phaseCode,freeSlots,show d.val ≠ 4 by omega]
  rw [he] at hr
  exact hr

#print axioms available
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
