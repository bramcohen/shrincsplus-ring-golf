import Uniform2754LightSupplyTest

/-! UNTESTED. An uncached triple carries no table literals. The checker and the computed lanes use the same folded expression. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightMatrixBank
open _root_.Uniform2754.LightKernelWords

def computedSupply (M : Bank) (p : Menu) : MatrixSupply where
  lanes := fun i => foldCell (_root_.Uniform2754.LightMatrixBank.continuation M i) p
  last := fun k n e => ticketTail M p k n e (min (k+n) 2)

theorem computedSupply_test (M : Bank) (p : Menu) (k n e : ℕ) :
    supplyTest M p (computedSupply M p) k n e = true := by
  simp [supplyTest, computedSupply, foldCheck, List.all_eq_true]

theorem MatrixValid.computed {u b q : ℕ} {M : Bank} (ok : MatrixValid u b q M) (p : Menu) :
    (computedSupply M p).Valid u b q p :=
  MatrixSupply.of_test _ ok (fun k _ n _ e _ => computedSupply_test M p k n e)

#print axioms MatrixValid.computed
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
