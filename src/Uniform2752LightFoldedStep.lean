import Uniform2752LightFoldedCache

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightFoldedStep` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. Load three, saved rows checked against the verified preceding cached row. `foldedMenu p i m` is the full menu
after stage `m` of the chain; `stepMenu` is one stage from a given previous menu. A retained row is checked, for `n < 384`,
against `stepMenu` of the previous CACHED menu (`cachedMenu`, the restore of its tag row), not against the chain that
rebuilds every earlier stage. `cachedMenu_eq` proves by induction on `m` that cached and chained menus agree under those
checks, and `foldedRow_succ` is the identity that lets the check use the previous row. No `sorry`. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000


namespace FitMenu

/-- One stage of the load-three chain from a given previous menu. -/
def stepMenu (u q : ℕ) (base : ℕ → Menu) (start m : ℕ) (prev : Menu) : Menu :=
  liveFit q (1000 * advanceUnit u (7-(start+m+1)) q 1) (base (start+m+1))
    (fun h w => 999 * foldedSparse u (7-(start+m+1)) q prev h true w)

theorem foldedResume_succ (u q : ℕ) (base : ℕ → Menu) (start : ℕ) (p : Menu) (m : ℕ) :
    foldedResume u q base start p (m+1) = stepMenu u q base start m (foldedResume u q base start p m) := rfl

end FitMenu

namespace FittedLoad
open _root_.Uniform2754.LightLiveFit (optRow unpackFast optRow_eq)

/-- The full menu after stage `m` of the load-three chain. -/
def foldedMenu (p : Fin 3 → ℕ → Menu) (i : Fin 3) (m : ℕ) : Menu :=
  FitMenu.foldedResume (Event.width i) 3 ((three p).base i) 1 (FitMenu.threeStep (Event.width i) ((three p).base i 1)) m

theorem foldedTags_menu (p : Fin 3 → ℕ → Menu) (i : Fin 3) (m g j : ℕ) :
    foldedTags p i m g j = foldedMenu p i m g (4+j) := rfl

theorem foldedMenu_succ (p : Fin 3 → ℕ → Menu) (i : Fin 3) (m : ℕ) :
    foldedMenu p i (m+1) = FitMenu.stepMenu (Event.width i) 3 ((three p).base i) 1 m (foldedMenu p i m) := rfl

/-- Stage `m` restored from a tag row over the base columns of stage `m`. -/
def restoredMenu (p : Fin 3 → ℕ → Menu) (i : Fin 3) (m : ℕ) (row : ℕ → ℕ) : Menu :=
  FitMenu.restore ((three p).base i (1+m)) row

theorem foldedMenu_restore (p : Fin 3 → ℕ → Menu) (i : Fin 3) (m : ℕ) :
    foldedMenu p i m = restoredMenu p i m (foldedRow p i m) := by
  have hm : ∃ T, foldedMenu p i m = FitMenu.restore ((three p).base i (1+m)) T := by
    cases m with
    | zero =>
      unfold foldedMenu
      simp only [FitMenu.foldedResume, FitMenu.threeStep, FitMenu.liveFit]
      exact ⟨_, rfl⟩
    | succ n =>
      unfold foldedMenu
      simp only [FitMenu.foldedResume, FitMenu.liveFit]
      exact ⟨_, rfl⟩
  obtain ⟨T, hT⟩ := hm
  funext g j
  by_cases hj : j < 4
  · rw [hT]
    simp only [restoredMenu, FitMenu.restore, if_pos hj]
  · by_cases hg : g < 6 ∧ j < 68
    · have e : foldedRow p i m (64*g+(j-4)) = foldedMenu p i m g j := by
        show foldedTags p i m ((64*g+(j-4))/64) ((64*g+(j-4))%64) = _
        rw [show (64*g+(j-4))/64 = g by omega, show (64*g+(j-4))%64 = j-4 by omega,
          foldedTags_menu, show 4+(j-4) = j by omega]
      have r : restoredMenu p i m (foldedRow p i m) g j = foldedRow p i m (64*g+(j-4)) := by
        simp only [restoredMenu, FitMenu.restore, if_neg hj, if_pos hg]
      rw [r, e]
    · rw [hT]
      simp only [restoredMenu, FitMenu.restore, if_neg hj, if_neg hg]

/-- The cached menu of stage `m`: the tag row read through `optRow`, restored over the base columns. -/
def cachedMenu (p : Fin 3 → ℕ → Menu) (cache : Fin 3 → ℕ → ℕ × ℕ) (i : Fin 3) (m : ℕ) : Menu :=
  restoredMenu p i m (optRow (cache i m).1 (cache i m).2 384 (foldedRow p i m))

/-- Row check against the previous cached menu (stage 0 against the first step itself). -/
def StepOK (p : Fin 3 → ℕ → Menu) (cache : Fin 3 → ℕ → ℕ × ℕ) : Prop :=
  ∀ i, (0 < (cache i 0).1 → ∀ n, n < 384 → unpackFast (cache i 0).1 (cache i 0).2 n = foldedRow p i 0 n) ∧
    ∀ m, 0 < (cache i (m+1)).1 → ∀ n, n < 384 →
      unpackFast (cache i (m+1)).1 (cache i (m+1)).2 n =
        FitMenu.stepMenu (Event.width i) 3 ((three p).base i) 1 m (cachedMenu p cache i m) (n/64) (4 + n%64)

theorem cachedMenu_eq (p : Fin 3 → ℕ → Menu) (cache : Fin 3 → ℕ → ℕ × ℕ) (ok : StepOK p cache)
    (i : Fin 3) (m : ℕ) : cachedMenu p cache i m = foldedMenu p i m := by
  induction m with
  | zero =>
    unfold cachedMenu
    rw [optRow_eq (cache i 0).1 (cache i 0).2 384 (foldedRow p i 0) ((ok i).1), ← foldedMenu_restore]
  | succ m ih =>
    unfold cachedMenu
    rw [optRow_eq (cache i (m+1)).1 (cache i (m+1)).2 384 (foldedRow p i (m+1)) (fun hw n hn => by
      rw [(ok i).2 m hw n hn, ih]
      simp only [foldedRow, foldedTags_menu, foldedMenu_succ]), ← foldedMenu_restore]

theorem cachedTags_of_step (p : Fin 3 → ℕ → Menu) (cache : Fin 3 → ℕ → ℕ × ℕ) (ok : StepOK p cache) :
    cachedTags p cache = foldedTags p :=
  cachedTags_eq p cache (fun i m hw n hn => by
    cases m with
    | zero => exact (ok i).1 hw n hn
    | succ m =>
      rw [(ok i).2 m hw n hn, cachedMenu_eq p cache ok i m]
      simp only [foldedRow, foldedTags_menu, foldedMenu_succ])

#print axioms cachedMenu_eq
#print axioms cachedTags_of_step
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
