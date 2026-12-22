import Uniform2754LightTagPoint
import Uniform2754LightCapSlices

/-! UNTESTED. Reuse the cap pass. No second scan over legal windows is needed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def checkPoints (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ)
    (row : ℕ → ℕ) (points : ℕ → TagPoint) :=
  (List.range 384).all fun n =>
    checkPoint q D p f (n/64) (n%64) (row n) (points n)

theorem checkTags_of_points {q D : ℕ} {p : Menu} {f : Bool → Window → ℕ}
    {row : ℕ → ℕ} {points : ℕ → TagPoint}
    (caps : ∀ k ≤ q, capSlice q D p f row k = true)
    (low : checkPoints q D p f row points = true) :
    checkTags row (fit q D p f) 0 384 = true := by
  rw [checkTags_iff]
  simp only [checkPoints, List.all_eq_true, List.mem_range] at low
  intro n _ hn
  have small : n < 384 := by omega
  have hg : n/64 < 6 := by omega
  have ht : n%64 < 64 := by omega
  symm
  refine exact_of_point hg ht ?_ (low n small)
  rw [checkFieldCap_iff _ _ _ _ _ _ _ hg ht]
  have up := fit_le_restore q D p f row (capSlice_sound caps) (n/64) (4+n%64)
  rw [restore, if_neg (by omega), if_pos ⟨hg, by omega⟩,
    show 64*(n/64)+(4+n%64-4) = n by omega] at up
  exact up

#print axioms checkTags_of_points
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
