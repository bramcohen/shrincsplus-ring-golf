import Uniform2754LightComputedSupply

/-! UNTESTED. Cache only triples chosen by the data producer. The selected entries must pass the original checks and unselected literals are never read. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightMatrixBank
open _root_.Uniform2754.LightKernelWords

def mixedSupply (M : Bank) (p : Menu) (keep : ℕ → ℕ → ℕ → Bool) (saved : MatrixSupply) :
    MatrixSupply where
  lanes := fun i k n e => if keep k n e then saved.lanes i k n e
    else (computedSupply M p).lanes i k n e
  last := fun k n e => if keep k n e then saved.last k n e
    else (computedSupply M p).last k n e

theorem mixedSupply_test (M : Bank) (p : Menu) (keep : ℕ → ℕ → ℕ → Bool) (saved : MatrixSupply)
    (k n e : ℕ) (checked : keep k n e = true → supplyTest M p saved k n e = true) :
    supplyTest M p (mixedSupply M p keep saved) k n e = true := by
  by_cases useSaved : keep k n e = true
  · simpa only [supplyTest, mixedSupply, if_pos useSaved] using checked useSaved
  · simpa only [supplyTest, mixedSupply, if_neg useSaved] using computedSupply_test M p k n e

theorem MatrixValid.mixed {u b q : ℕ} {M : Bank} (ok : MatrixValid u b q M)
    (p : Menu) (keep : ℕ → ℕ → ℕ → Bool) (saved : MatrixSupply)
    (checked : ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n, keep k n e = true →
      supplyTest M p saved k n e = true) :
    (mixedSupply M p keep saved).Valid u b q p :=
  MatrixSupply.of_test _ ok fun k hk n hn e he =>
    mixedSupply_test M p keep saved k n e (checked k hk n hn e he)

#print axioms MatrixValid.mixed
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
