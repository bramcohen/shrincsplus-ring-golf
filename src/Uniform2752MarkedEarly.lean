import Uniform2752MarkedPhysical
set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local irreducible] Finset.univ

/-- A single unmarked spill covers the excluded draws in any set of dates. -/
theorem plain_spill {q : ℕ} {k : Fin 3} {c : Tests q} (h : Counts k c)
    (E : Bucket q → Ticket → Prop) :
    prob q (fun a r => ¬ allowed c a r ∧ E a r) ≤ spillS (Event.width k) q := by
  have hw : (Event.width k : ℚ) = width k := by simp [Event.width,width]
  have bound := notA_spill (Event.width k) q (fun a r => ¬ (¬ allowed c a r ∧ E a r))
    c.first c.second c.center c.edge
    (by rw [hw]; exact h.first) (by rw [hw]; exact h.second) h.center h.edge
    (fun a r e => not_not.mp (show ¬ allowed c a r from (not_not.mp e).1))
  simpa only [not_not] using bound

theorem early_unrestricted (k : Fin 3) (q : ℕ) {w t : ℚ} (hw : 0 ≤ w)
    (scheduled : w * ((∑ j ∈ range 26, prob q (fun a r =>
      deepAt j k q a r ∧ allowed (physical k q) a r)) + spillS (Event.width k) q) ≤ t) :
    w * (∑ j ∈ range 26, prob q (deepAt j k q)) ≤ t := by
  rw [deep_band_split k q (range 26) (allowed (physical k q))]
  exact le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (plain_spill (physical_counts k q) _)) hw) scheduled

#print axioms early_unrestricted
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
