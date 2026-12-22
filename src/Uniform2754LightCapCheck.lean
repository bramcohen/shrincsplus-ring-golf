import Uniform2754LightMenuCache

/-! UNTESTED. A proposed upper table can bypass the division and
maximum in every fitted field. Treat a zero divisor as Lean does. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem need_cap_iff (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ)
    (h : Bool) (w : Window) (a : ℕ) :
    need q D p f h w ≤ a ↔
      factor q D p h w = 0 ∨ f h w ≤ a * factor q D p h w := by
  let v := factor q D p h w
  change (f h w + v - 1) / v ≤ a ↔ v = 0 ∨ f h w ≤ a * v
  by_cases zero : v = 0
  · simp [zero]
  · have pos : 0 < v := Nat.pos_of_ne_zero zero
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
    omega

def withinCap (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (row : ℕ → ℕ)
    (h : Bool) (w : Window) :=
  let v := factor q D p h w
  decide (v = 0 ∨ f h w ≤ row (64 * groupOf h w.k + (tag w-4)) * v)

theorem fit_tag_le_iff (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ)
    (g t a : ℕ) :
    fit q D p f g (4+t) ≤ a ↔
      ∀ h w, domain q w → groupOf h w.k = g → tag w = 4+t →
        factor q D p h w = 0 ∨ f h w ≤ a * factor q D p h w := by
  rw [fit, if_neg (show ¬ 4+t < 4 by omega), field_le]
  simp only [need_cap_iff]

#print axioms fit_tag_le_iff

theorem fit_le_restore (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (row : ℕ → ℕ)
    (ok : ∀ h w, domain q w → withinCap q D p f row h w = true) :
    ∀ g j, fit q D p f g j ≤ restore p row g j := by
  intro g j
  rw [fit]
  split
  · rename_i hj
    simp only [restore, if_pos hj, le_refl]
  · apply (field_le _ _ _ _ _).mpr
    intro h w hw group slot
    rw [← group, ← slot]
    have hg : groupOf h w.k < 6 := by cases h <;> simp [groupOf] <;> omega
    have ht : 4 ≤ tag w ∧ tag w < 68 := by
      obtain ⟨_, tx, ty, tz, _⟩ := hw
      unfold tag
      omega
    rw [restore, if_neg (by omega), if_pos ⟨hg, ht.2⟩, need_cap_iff]
    exact of_decide_eq_true (ok h w hw)

#print axioms fit_le_restore
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
