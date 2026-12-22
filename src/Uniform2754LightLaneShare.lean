import Uniform2754LightLaneBound

/-! UNTESTED. Several menus can share one rounded kernel: `laneKernel` is monotone in the menu columns 0 and 1
(`laneKernel_mono`), so a `LaneBound` for `p` gives one for any `p'` with `p' g 0 <= p g 0` and
`p' g 1 <= p g 1` for `g < 6` (`LaneBound.mono`), also for a smaller width (`LaneBound.shrink`). No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem slotPart_mono (c : ℕ) (f f' : ℕ → Bool → Fin 4 → ℕ) (h : ∀ s j t, f s j t ≤ f' s j t)
    (g d : ℕ) : slotPart c f g d ≤ slotPart c f' g d := by
  unfold slotPart
  refine sum_le_sum fun s _ => sum_le_sum fun j _ => sum_le_sum fun t _ => ?_
  split_ifs
  · exact h s j t
  · exact le_rfl

theorem laneKernel_mono (u b : ℕ) (p p' : Menu) (i j : Bool) (k n e : ℕ)
    (low : ∀ g < 6, p' g 0 ≤ p g 0 ∧ p' g 1 ≤ p g 1) (g d : ℕ) (hg : g < 6) :
    laneKernel u b p' i j k n e g d ≤ laneKernel u b p i j k n e g d := by
  unfold laneKernel
  refine slotPart_mono _ _ _ (fun s h t => ?_) g d
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (low g hg).1 s) (Nat.pow_le_pow_left (low g hg).2 (k+n-s)))

theorem LaneBound.mono {u b q : ℕ} {p p' : Menu} {i j : Bool} {K : LaneTable}
    (ok : LaneBound u b q p i j K) (low : ∀ g < 6, p' g 0 ≤ p g 0 ∧ p' g 1 ≤ p g 1) :
    LaneBound u b q p' i j K :=
  fun k hk n hn e he g hg d hd =>
    (laneKernel_mono u b p p' i j k n e low g d hg).trans (ok k hk n hn e he g hg d hd)

theorem LaneBound.shrink {u b q q' : ℕ} {p : Menu} {i j : Bool} {K : LaneTable}
    (ok : LaneBound u b q p i j K) (hq : q' ≤ q) : LaneBound u b q' p i j K :=
  fun k hk n hn e he g hg d hd => ok k (by omega) n (by omega) e he g hg d hd

#print axioms slotPart_mono
#print axioms laneKernel_mono
#print axioms LaneBound.mono
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
