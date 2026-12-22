import Uniform2754LightMatrixBridge
import Uniform2754LightKernelShort
import Uniform2754LightKernelMarked

/-! UNTESTED. Share the matrix across both continuation tables. Each tile checks only one age in each of the four low groups. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightMatrixBank
open _root_.Uniform2754.LightKernelWords

def ContinuationTiles (M : Bank) (q : ℕ) (p : Menu) (K : Bool → LaneTable) : Prop :=
  ∀ i, ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n,
    shortCheck (_root_.Uniform2754.LightMatrixBank.continuation M i) p k n e (K i k n e) = true

theorem MatrixValid.kernels {u b q : ℕ} {M : Bank} {p : Menu} {K : Bool → LaneTable}
    (ok : MatrixValid u b q M) (tiles : ContinuationTiles M q p K) (i : Bool) :
    KernelValid u b q p i true (K i) := by
  apply KernelValid.of_words (_root_.Uniform2754.LightMatrixBank.continuation M i) (ok.continuationWords i)
  intro k hk n hn e he
  rw [← shortCheck_eq]
  exact tiles i k hk n hn e he

theorem MatrixValid.prices {u b q : ℕ} {M : Bank} {p : Menu} {K : Bool → LaneTable}
    (ok : MatrixValid u b q M) (tiles : ContinuationTiles M q p K) :
    (∀ i, WeightValid u b q p i true (kernelPrice q p (K i))) ∧
    (∀ i, WeightRoot u b q p i true (kernelPrice q p (K i))) :=
  ⟨fun i => (ok.kernels tiles i).weights, fun i => (ok.kernels tiles i).root⟩

#print axioms MatrixValid.prices
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
