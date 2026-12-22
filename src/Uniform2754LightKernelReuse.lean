import Uniform2754LightKernelValid

/-! UNTESTED. One kernel serves every neutral-base load at a common width and stage. `kernelTile` does not
mention `q` and reads the menu only through `p g 0` and `p g 1` for `g < 6`, so `KernelValid` transfers to any
smaller `q` (`KernelValid.shrink`) and to any `p'` agreeing with `p` on columns 0 and 1 (`KernelValid.congr`,
`KernelValid.transfer` for both at once). No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem kernelTile_congr (u b : ℕ) (p p' : Menu) (i j : Bool) (K : LaneTable) (k n e : ℕ)
    (same : ∀ g < 6, p' g 0 = p g 0 ∧ p' g 1 = p g 1) :
    kernelTile u b p' i j K k n e = kernelTile u b p i j K k n e := by
  rw [Bool.eq_iff_iff]
  simp only [kernelTile, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h g hg d hd
    have := h g hg d hd
    simp only [(same g hg).1, (same g hg).2] at this
    exact this
  · intro h g hg d hd
    have := h g hg d hd
    simp only [(same g hg).1, (same g hg).2]
    exact this

theorem KernelValid.shrink {u b q q' : ℕ} {p : Menu} {i j : Bool} {K : LaneTable}
    (ok : KernelValid u b q p i j K) (hq : q' ≤ q) : KernelValid u b q' p i j K :=
  fun k hk n hn e he => ok k (by omega) n (by omega) e he

theorem KernelValid.congr {u b q : ℕ} {p p' : Menu} {i j : Bool} {K : LaneTable}
    (ok : KernelValid u b q p i j K) (same : ∀ g < 6, p' g 0 = p g 0 ∧ p' g 1 = p g 1) :
    KernelValid u b q p' i j K :=
  fun k hk n hn e he => by
    rw [kernelTile_congr u b p p' i j K k n e same]
    exact ok k hk n hn e he

theorem KernelValid.transfer {u b q q' : ℕ} {p p' : Menu} {i j : Bool} {K : LaneTable}
    (ok : KernelValid u b q p i j K) (hq : q' ≤ q)
    (same : ∀ g < 6, p' g 0 = p g 0 ∧ p' g 1 = p g 1) : KernelValid u b q' p' i j K :=
  (ok.shrink hq).congr same

#print axioms kernelTile_congr
#print axioms KernelValid.transfer
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
