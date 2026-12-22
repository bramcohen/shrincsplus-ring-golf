import Uniform2754LightRootBank

/-! UNTESTED. Save selected origins only. The remaining matrices are computed from the two bases and need no separate verification. -/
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
namespace BankLoad


abbrev RootMatrices := Fin 3 → ℕ → _root_.Uniform2754.LightOriginFold.Matrix

def mixedRoot (base : Fin 3 → Menu) (top : ℕ) (keep : Fin 3 → ℕ → Bool)
    (saved : RootMatrices) : RootBank where
  base := base
  top := top
  lanes := fun i k _ _ =>
    if keep i k then saved i k
    else FitMenu.laneKernel (Event.width i) 0 (base i) false false k 0 0

theorem mixedRoot_valid (base : Fin 3 → Menu) (top : ℕ) (keep : Fin 3 → ℕ → Bool)
    (saved : RootMatrices)
    (checked : ∀ i, ∀ k ≤ top, keep i k = true →
      FitMenu.kernelTile (Event.width i) 0 (base i) false false
        (fun j _ _ => saved i j) k 0 0 = true) :
    (mixedRoot base top keep saved).Valid := by
  intro i k hk
  rw [FitMenu.kernelTile_iff]
  intro g hg d hd
  by_cases h : keep i k = true
  · have eq := (FitMenu.kernelTile_iff _ _ _ _ _ _ _ _ _).mp (checked i k hk h)
    simpa only [mixedRoot, if_pos h] using eq g hg d hd
  · simp only [mixedRoot, if_neg h]

def computedRoot (base : Fin 3 → Menu) (top : ℕ) :=
  mixedRoot base top (fun _ _ => false) (fun _ _ _ _ => 0)

theorem computedRoot_valid (base : Fin 3 → Menu) (top : ℕ) : (computedRoot base top).Valid :=
  mixedRoot_valid base top (fun _ _ => false) (fun _ _ _ _ => 0) (by simp)

#print axioms mixedRoot_valid
#print axioms computedRoot_valid
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
