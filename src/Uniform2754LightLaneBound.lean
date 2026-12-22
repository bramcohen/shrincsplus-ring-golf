import Uniform2754LightKernelValid

/-! UNTESTED. A single upper table may cover multiple exact kernels. No rounding error is discarded. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def LaneBound (u b q : ℕ) (p : Menu) (i j : Bool) (K : LaneTable) : Prop :=
  ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n, ∀ g < 6, ∀ d < 4,
    laneKernel u b p i j k n e g d ≤ K k n e g d

theorem LaneBound.read {u b q : ℕ} {p : Menu} {i j : Bool} {K : LaneTable}
    (ok : LaneBound u b q p i j K) (w : Window) (n e : ℕ)
    (hk : w.k ≤ q) (hn : n ≤ q-w.k) (he : e ≤ n) :
    laneWeight u b q p i j w n e ≤ kernelPrice q p K (weightKey q n w) n e := by
  rw [← laneWeight_key u b q p i j w n e, ← kernelWeight_eq, kernelPrice_eq]
  unfold kernelWeight
  refine sum_le_sum fun g hg => sum_le_sum fun d hd => Nat.mul_le_mul_left _ ?_
  exact ok w.k hk n hn e he g (mem_range.mp hg) d (mem_range.mp hd)

theorem KernelValid.bound {u b q : ℕ} {p : Menu} {i j : Bool} {K L : LaneTable}
    (ok : KernelValid u b q p i j K)
    (upper : ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n, ∀ g < 6, ∀ d < 4, K k n e g d ≤ L k n e g d) :
    LaneBound u b q p i j L := by
  intro k hk n hn e he g hg d hd
  have eq := (kernelTile_iff _ _ _ _ _ _ _ _ _).mp (ok k hk n hn e he) g hg d hd
  exact eq.symm.le.trans (upper k hk n hn e he g hg d hd)

#print axioms LaneBound.read
#print axioms KernelValid.bound
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
