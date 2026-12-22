import Uniform2754LightKernelValid
import Uniform2754LightMarkedWeights
import Uniform2754LightWeightRoot

/-! UNTESTED. The kernel certificate gives the reduced weight checks directly: `KernelValid.marked` yields
`MarkedWeights` for `kernelPrice q p K` from `KernelValid u b q p false false K`, and `KernelValid.root`
yields `WeightRoot` from `KernelValid u b q p h true K`. Only the windows the reduced tiles read are used
(`⟨k,x,y,0,a,c,0⟩` and `⟨k,x,y,0,a,0,0⟩`). No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem KernelValid.marked {u b q : ℕ} {p : Menu} {K : LaneTable}
    (ok : KernelValid u b q p false false K) : MarkedWeights u b q p (kernelPrice q p K) := by
  intro k hk x hx n hn
  simp only [markedWeightTile, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro y _ a _ c _ e he
  exact ok.read ⟨k,x,y,0,a,c,0⟩ n e hk (show n ≤ q-k by omega) (by omega)

theorem KernelValid.root {u b q : ℕ} {p : Menu} {h : Bool} {K : LaneTable}
    (ok : KernelValid u b q p h true K) : WeightRoot u b q p h true (kernelPrice q p K) := by
  intro k hk x hx n hn
  simp only [weightRootTile, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro y _ a _ e he
  exact ok.read ⟨k,x,y,0,a,0,0⟩ n e hk (show n ≤ q-k by omega) (by omega)

#print axioms KernelValid.marked
#print axioms KernelValid.root
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
