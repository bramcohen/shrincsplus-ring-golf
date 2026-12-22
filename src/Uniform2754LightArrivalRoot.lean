import Uniform2754LightRootCapCheck
import Uniform2754LightArrivalReuse

/-! UNTESTED. At the last transition only the root hit columns need checks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def tableRootCaps (u q : ℕ) (base prev : Menu)
    (T : Window → ℕ → ℕ → ℕ) (hits : ℕ → ℕ) :=
  (List.range 24).all fun n =>
    checkFieldCap q (1000 * advanceUnit u 1 q 1) base
      (fun h w => 999 * tablePass u 1 q prev h true w (T (firstZero w)))
      (n/4) (16*(n%4)) (hits n)

theorem rootCaps_of_table {u q : ℕ} {base prev : Menu}
    {T : Window → ℕ → ℕ → ℕ} {hits : ℕ → ℕ}
    (arr : ∀ k ≤ q, arrivalSlice u 1 q T k = true)
    (ok : tableRootCaps u q base prev T hits = true) :
    checkRootCaps u q base prev hits = true := by
  simp only [tableRootCaps, checkRootCaps, List.all_eq_true, List.mem_range] at ok ⊢
  intro n hn
  have hg : n/4 < 6 := by omega
  have ht : 16*(n%4) < 64 := by omega
  specialize ok n hn
  rw [checkFieldCap_iff _ _ _ _ _ _ _ hg ht, fit_tag_le_iff] at ok ⊢
  intro h w hw group key
  have cap := ok h w hw group key
  rw [tablePass_of_slices u 1 q T arr prev h true w hw] at cap
  exact cap

#print axioms rootCaps_of_table
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
