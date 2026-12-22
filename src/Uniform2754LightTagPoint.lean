import Uniform2754LightTagWitness

/-! UNTESTED. The group supplies the flag and the tag supplies all three labels. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

structure TagPoint where
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

def checkPoint (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ)
    (g t a : ℕ) (v : TagPoint) : Bool :=
  if a = 0 then true else
  let h := decide (3 ≤ g)
  let w := tagged t v.k v.x v.y v.z
  let d := factor q D p h w
  decide (v.k + v.x + v.y + v.z ≤ q ∧ tagMin (t/16) ≤ v.x ∧
    tagMin (t/4%4) ≤ v.y ∧ tagMin (t%4) ≤ v.z ∧
    groupOf h v.k = g ∧ d ≠ 0 ∧ (a-1) * d < f h w)

theorem exact_of_point {q D : ℕ} {p : Menu} {f : Bool → Window → ℕ}
    {g t a : ℕ} {v : TagPoint} (hg : g < 6) (ht : t < 64)
    (upper : checkFieldCap q D p f g t a = true)
    (point : checkPoint q D p f g t a v = true) :
    fit q D p f g (4+t) = a := by
  refine (exact_tag_iff q D p f g t a hg ht).mpr ⟨upper, fun pos => ?_⟩
  simp only [checkPoint, if_neg (Nat.ne_of_gt pos), decide_eq_true_eq] at point
  obtain ⟨size, xl, yl, zl, group, nz, big⟩ := point
  exact ⟨decide (3 ≤ g), tagged t v.k v.x v.y v.z,
    (tagged_domain q t v.k v.x v.y v.z ht).mpr ⟨size, xl, yl, zl⟩,
    group, tagged_tag t v.k v.x v.y v.z, nz, big⟩

#print axioms exact_of_point
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
