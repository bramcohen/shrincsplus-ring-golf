import Uniform2754LightArrivalSlices

/-! UNTESTED. Supply only the used pairs of inherited labels. The others have a
canonical value and need no stored digits or reduction certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def fillArrival (u b q : ℕ) (limit : ℕ → ℕ) (T : Window → ℕ → ℕ → ℕ)
    (w : Window) : ℕ → ℕ → ℕ :=
  if w.tz < limit w.ty then T w else arrival u b q w

def limitedArrivalTile (u b q : ℕ) (limit : ℕ → ℕ) (T : Window → ℕ → ℕ → ℕ) (k x : ℕ) :=
  (List.range (q-k-x+1)).all fun y =>
  (List.range (q-k-x-y+1)).all fun z =>
  (List.range (tagRangeSize y)).all fun a =>
  (List.range (min (tagRangeSize z) (limit a))).all fun c =>
    let w : Window := ⟨k,x,y,z,0,a,c⟩
    checkArrivalTable u b q w (T w)

theorem arrivalSlice_of_limited {u b q : ℕ} {limit : ℕ → ℕ} {T : Window → ℕ → ℕ → ℕ}
    (tiles : ∀ k ≤ q, ∀ x ≤ q-k, limitedArrivalTile u b q limit T k x = true) :
    ∀ k ≤ q, arrivalSlice u b q (fillArrival u b q limit T) k = true := by
  intro k hk
  apply arrivalSlice_of_tiles
  intro x hx
  have tile := tiles k hk x hx
  simp only [limitedArrivalTile, arrivalTile, List.all_eq_true, List.mem_range] at tile ⊢
  intro y hy z hz a ha c hc
  by_cases h : c < limit a
  · simp only [fillArrival, if_pos h]
    exact tile y hy z hz a ha c (lt_min hc h)
  · simp [fillArrival, h, checkArrivalTable, List.all_eq_true]

#print axioms arrivalSlice_of_limited
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
