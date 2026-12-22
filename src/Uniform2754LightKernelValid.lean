import Uniform2754LightKernelPrice

/-! UNTESTED. Check the triangular indices once. Neither the occupancy counts nor the three inherited tags index the certificate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def KernelValid (u b q : ℕ) (p : Menu) (i j : Bool) (K : LaneTable) : Prop :=
  ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n, kernelTile u b p i j K k n e = true

theorem KernelValid.read {u b q : ℕ} {p : Menu} {i j : Bool} {K : LaneTable}
    (ok : KernelValid u b q p i j K) (w : Window) (n e : ℕ)
    (hk : w.k ≤ q) (hn : n ≤ q-w.k) (he : e ≤ n) :
    kernelPrice q p K w n e = laneWeight u b q p i j w n e :=
  kernelPrice_read w n e (ok w.k hk n hn e he)

theorem KernelValid.weights {u b q : ℕ} {p : Menu} {i j : Bool} {K : LaneTable}
    (ok : KernelValid u b q p i j K) :
    WeightValid u b q p i j (kernelPrice q p K) := by
  intro k hk x hx n hn
  simp only [weightTile, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro y _ a _ c _ e he
  exact ok.read ⟨k,x,y,0,a,c,0⟩ n e hk (show n ≤ q-k by omega) (by omega)

#print axioms KernelValid.weights
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
