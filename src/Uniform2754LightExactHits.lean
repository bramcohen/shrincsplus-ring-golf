import Uniform2754LightRootCapCheck

/-! UNTESTED. Compute only the 24 reachable prices when no literal root vector is supplied. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def exactHits (u q : ℕ) (base prev : Menu) (n : ℕ) :=
  liveField (need q (1000 * advanceUnit u 1 q 1) base
    (fun h w => 999 * sparsePass u 1 q prev h true w)) q (n/4) (16*(n%4))

theorem checkRootCaps_iff_hits (u q : ℕ) (base prev : Menu) (hits : ℕ → ℕ) :
    checkRootCaps u q base prev hits = true ↔
      ∀ n < 24, exactHits u q base prev n ≤ hits n := by
  simp only [checkRootCaps, List.all_eq_true, List.mem_range]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  have hg : n/4 < 6 := by omega
  have ht : 16*(n%4) < 64 := by omega
  rw [checkFieldCap_iff _ _ _ _ _ _ _ hg ht, exactHits,
    liveField_eq _ q _ _ hg ht, fit, if_neg (by omega)]

theorem exactHits_checked (u q : ℕ) (base prev : Menu) :
    checkRootCaps u q base prev (exactHits u q base prev) = true :=
  (checkRootCaps_iff_hits u q base prev _).mpr fun _ _ => le_rfl

#print axioms checkRootCaps_iff_hits
#print axioms exactHits_checked
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
