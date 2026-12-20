import Uniform2754HighSourceOrderedEventOrdActualCoarse

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (K : Ticket → Prop) (F : Ticket → ℚ)

theorem fixed_value (c : ℚ) (he : ∀ y, K y → F y = c) :
    weight K F = probability K * c := by
  rw [←weight_const]
  unfold weight
  congr 1
  funext y
  by_cases h : K y
  · simp [h,he y h]
  simp [h]

theorem value_parts (P Q : Ticket → Prop) (b u v : ℚ)
    (he : ∀ y, K y → F y = b + (if P y then u else 0) + (if Q y then v else 0)) :
    weight K F = probability K * b +
      probability (fun y => K y ∧ P y) * u +
      probability (fun y => K y ∧ Q y) * v := by
  rw [←weight_const,←weight_const,←weight_const]
  unfold weight
  rw [←avgPlus,←avgPlus]
  congr 1
  funext y
  by_cases h : K y
  · simp [h,he y h]
  simp [h]

theorem price_parts (P Q : Ticket → Prop) (b r s f : ℚ)
    (hr : probability (fun y => K y ∧ P y) ≤ probability K * (2*f))
    (hs : probability (fun y => K y ∧ Q y) ≤ probability K * f)
    (hu : b ≤ r) (hv : b ≤ s)
    (he : ∀ y, K y → F y = b + (if P y then r-b else 0) + (if Q y then s-b else 0)) :
    weight K F ≤ probability K * ((1-3*f)*b + 2*f*r + f*s) := by
  rw [value_parts K F P Q b (r-b) (s-b) he]
  apply le_trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hu)))
    (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hv)))
  exact le_of_eq (by ring)

#print axioms price_parts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
