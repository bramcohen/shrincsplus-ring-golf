import Uniform2754LightSharedCaps
import Uniform2754LightLeastHits

/-! UNTESTED. Fit only the 96 slots and 48 extra fields read at stage two. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace FitMenu


def tailField (u q : ℕ) (base prev : Menu) :=
  liveField (need q (1000 * advanceUnit u 2 q 1) base
    (fun h w => 999 * foldedSparse u 2 q prev h true w)) q

def leastSlots (u q : ℕ) (base prev : Menu) (n : ℕ) :=
  tailField u q base prev (n/16) (4*(n%16))

def leastExtra (u q : ℕ) (base prev : Menu) (n : ℕ) :=
  tailField u q base prev (n/8) (16*(n/2%4)+4*(n%2)+1)

theorem tailField_iff (u q : ℕ) (base prev : Menu) (g t v : ℕ) (hg : g < 6) (ht : t < 64) :
    checkFieldCap q (1000 * advanceUnit u 2 q 1) base
      (fun h w => 999 * sparsePass u 2 q prev h true w) g t v = true ↔
      tailField u q base prev g t ≤ v := by
  simp only [tailField, foldedSparse_eq]
  rw [checkFieldCap_iff _ _ _ _ _ _ _ hg ht, liveField_eq _ q _ _ hg ht,
    fit, if_neg (by omega)]

theorem leastSlots_ok (u q : ℕ) (base prev : Menu) :
    checkTwoCaps u q base prev (leastSlots u q base prev) = true := by
  simp only [checkTwoCaps, List.all_eq_true, List.mem_range]
  intro n hn
  exact (tailField_iff u q base prev (n/16) (4*(n%16)) _ (by omega) (by omega)).mpr le_rfl

theorem leastExtra_ok (u q : ℕ) (base prev : Menu) :
    checkExtraCaps u q base prev (leastExtra u q base prev) = true := by
  simp only [checkExtraCaps, List.all_eq_true, List.mem_range]
  intro n hn
  exact (tailField_iff u q base prev (n/8) (16*(n/2%4)+4*(n%2)+1) _
    (by omega) (by omega)).mpr le_rfl

#print axioms leastSlots_ok
#print axioms leastExtra_ok
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
