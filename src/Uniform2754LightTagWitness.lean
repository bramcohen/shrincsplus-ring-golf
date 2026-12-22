import Uniform2754LightCapField

/-! UNTESTED. An attaining window only needs to beat the preceding cap. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def beats (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ)
    (g t a : ℕ) (h : Bool) (w : Window) : Prop :=
  domain q w ∧ groupOf h w.k = g ∧ tag w = 4+t ∧
    factor q D p h w ≠ 0 ∧ (a-1) * factor q D p h w < f h w

theorem exact_tag_iff (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ)
    (g t a : ℕ) (hg : g < 6) (ht : t < 64) :
    fit q D p f g (4+t) = a ↔
      checkFieldCap q D p f g t a = true ∧
      (0 < a → ∃ h w, beats q D p f g t a h w) := by
  rw [checkFieldCap_iff q D p f g t a hg ht]
  constructor
  · intro eq
    refine ⟨eq.le, fun pos => ?_⟩
    by_contra none
    have low : fit q D p f g (4+t) ≤ a-1 := by
      apply (fit_tag_le_iff q D p f g t (a-1)).mpr
      intro h w hw group key
      by_cases z : factor q D p h w = 0
      · exact Or.inl z
      · exact Or.inr (le_of_not_gt fun bad =>
          none ⟨h, w, hw, group, key, z, bad⟩)
    omega
  · rintro ⟨upper, lower⟩
    apply le_antisymm upper
    by_contra fail
    obtain ⟨h, w, hw, group, key, nz, big⟩ := lower (by omega)
    have low : fit q D p f g (4+t) ≤ a-1 := by omega
    exact (not_le_of_gt big)
      (((fit_tag_le_iff q D p f g t (a-1)).mp low h w hw group key).resolve_left nz)

#print axioms exact_tag_iff
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
