import Uniform2754LightRootCapCheck
import Uniform2754LightSparseFold

/-! UNTESTED. Fit just the queried hit fields. The result is the least accepted hit vector on the 24 active indices. -/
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


def leastHits (u q : ℕ) (base upper : Menu) (n : ℕ) :=
  fit q (1000 * advanceUnit u 1 q 1) base
    (fun h w => 999 * foldedSparse u 1 q upper h true w) (n/4) (4+16*(n%4))

theorem checkRootCaps_iff_least (u q : ℕ) (base upper : Menu) (hits : ℕ → ℕ) :
    checkRootCaps u q base upper hits = true ↔
      ∀ n < 24, leastHits u q base upper n ≤ hits n := by
  simp only [checkRootCaps, List.all_eq_true, List.mem_range]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  rw [checkFieldCap_iff _ _ _ _ (n/4) (16*(n%4)) (hits n) (by omega) (by omega)]
  simp only [leastHits, foldedSparse_eq]

theorem leastHits_ok (u q : ℕ) (base upper : Menu) :
    checkRootCaps u q base upper (leastHits u q base upper) = true :=
  (checkRootCaps_iff_least u q base upper _).mpr fun _ _ => le_rfl

#print axioms leastHits_ok
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
