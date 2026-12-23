import Uniform2754LightMenuFit

/-! UNTESTED. Base menus from a compact table of the four rate columns. `projectMenu T` is the menu with columns `0..3`
from `T g j` and zero elsewhere; `projectBase tab` is the family `base t i m` of the computed terminal from a table
`tab t i m g j`. `positive_project` and `positive_projectBase` give `FitMenu.Positive` whenever the table entries in
columns `0..3` are positive, which is the only validity condition on a base. No `sorry`. -/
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

def projectMenu (T : ℕ → ℕ → ℕ) : Menu := fun g j => if j < 4 then T g j else 0

theorem projectMenu_low (T : ℕ → ℕ → ℕ) (g j : ℕ) (h : j < 4) : projectMenu T g j = T g j := by
  simp [projectMenu, h]

theorem positive_project (T : ℕ → ℕ → ℕ) (h : ∀ g, ∀ j < 4, 0 < T g j) : Positive (projectMenu T) := by
  intro g j hj
  rw [projectMenu_low T g j hj]
  exact h g j hj

/-- The base menus of all loads, widths and stages from one table of the four columns. -/
def projectBase (tab : Fin 28 → Fin 3 → ℕ → ℕ → ℕ → ℕ) : Fin 28 → Fin 3 → ℕ → Menu :=
  fun t i m => projectMenu (tab t i m)

theorem positive_projectBase (tab : Fin 28 → Fin 3 → ℕ → ℕ → ℕ → ℕ)
    (h : ∀ t i m, ∀ g, ∀ j < 4, 0 < tab t i m g j) (t : Fin 28) (i : Fin 3) (m : ℕ) :
    Positive (projectBase tab t i m) :=
  positive_project _ (h t i m)

#print axioms positive_projectBase

/-- Flat index of the rate for load `t.val+1` (loads 4..28 are `t` in 3..27), width `i`, stage `m`, group `g`, column `j`. -/
def flatIndex (t : Fin 28) (i : Fin 3) (m g j : ℕ) : ℕ :=
  ((((t.val-3)*3 + i.val)*7 + m)*6 + g)*4 + j

theorem flatIndex_inj (t t' : Fin 28) (i i' : Fin 3) (m m' g g' j j' : ℕ)
    (ht : 3 ≤ t.val) (ht' : 3 ≤ t'.val) (hm : m < 7) (hm' : m' < 7) (hg : g < 6) (hg' : g' < 6)
    (hj : j < 4) (hj' : j' < 4) (e : flatIndex t i m g j = flatIndex t' i' m' g' j') :
    t.val = t'.val ∧ i.val = i'.val ∧ m = m' ∧ g = g' ∧ j = j' := by
  unfold flatIndex at e
  have := i.isLt
  have := i'.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Base menus from one flat array of rates, each entry at least one. -/
def flatBase (r : ℕ → ℕ) : Fin 28 → Fin 3 → ℕ → Menu :=
  projectBase fun t i m g j => max 1 (r (flatIndex t i m g j))

theorem positive_flatBase (r : ℕ → ℕ) (t : Fin 28) (i : Fin 3) (m : ℕ) :
    Positive (flatBase r t i m) :=
  positive_projectBase _ (fun _ _ _ _ _ _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)) t i m

theorem flatBase_low (r : ℕ → ℕ) (t : Fin 28) (i : Fin 3) (m g j : ℕ) (h : j < 4) :
    flatBase r t i m g j = max 1 (r (flatIndex t i m g j)) :=
  projectMenu_low (fun g j => max 1 (r (flatIndex t i m g j))) g j h

#print axioms positive_flatBase
#print axioms flatIndex_inj
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
