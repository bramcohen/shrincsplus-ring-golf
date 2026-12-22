import Uniform2754LightLimitedArrival

/-! UNTESTED. The packed mass uses the first two counts only through the remaining exponent. Its digit index retains the original load stride. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def mergeWindow (w : Window) : Window := ⟨w.k+w.x,0,w.y,w.z,0,w.ty,w.tz⟩

def mergeArrivals (T : (Window → ℕ → ℕ → ℕ)) : (Window → ℕ → ℕ → ℕ) := fun w => T (mergeWindow w)

theorem arrival_merge (u b q : ℕ) (w : Window) (n e : ℕ) :
    arrival u b q (mergeWindow w) n e = arrival u b q w n e := by
  have counts : q-(w.k+w.x)-0 = q-w.k-w.x := by omega
  simp only [arrival, JoinedAge.Gate.word, JoinedAge.Gate.base, JoinedAge.Gate.mass,
    mergeWindow, counts]

theorem checkArrival_merge (u b q : ℕ) (w : Window) (T : (Window → ℕ → ℕ → ℕ)) :
    checkArrivalTable u b q w (mergeArrivals T w) =
      checkArrivalTable u b q (mergeWindow w) (T (mergeWindow w)) := by
  have counts : q-(mergeWindow w).k-(mergeWindow w).x = q-w.k-w.x := by
    simp only [mergeWindow]
    omega
  simp only [checkArrivalTable, mergeArrivals, counts, arrival_merge]

#print axioms checkArrival_merge
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
