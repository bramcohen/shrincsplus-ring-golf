import Uniform2754LightArrivalTable
import Uniform2754LightDotSlices

/-! UNTESTED. Slice checks request a table only at first tag zero.
The remaining tags use the same table without an equality check. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Reuse
noncomputable section
set_option maxHeartbeats 3000000
namespace FitMenu

def firstZero (w : Window) : Window := { w with tx := 0 }

theorem firstZero_domain {q : ℕ} {w : Window} (hw : domain q w) :
    domain q (firstZero w) := by
  obtain ⟨size, _, ty, tz, _, hy, hz⟩ := hw
  exact ⟨size, (by decide : (0:ℕ) < 4), ty, tz, fun _ => rfl, hy, hz⟩

def arrivalSlice (u b q : ℕ) (T : Window → ℕ → ℕ → ℕ) (k : ℕ) :=
  windowSlice q k fun w => if w.tx = 0 then checkArrivalTable u b q w (T w) else true

def arrivalTile (u b q : ℕ) (T : Window → ℕ → ℕ → ℕ) (k x : ℕ) :=
  (List.range (q-k-x+1)).all fun y =>
  (List.range (q-k-x-y+1)).all fun z =>
  (List.range (tagRangeSize y)).all fun ty =>
  (List.range (tagRangeSize z)).all fun tz =>
    let w : Window := ⟨k,x,y,z,0,ty,tz⟩
    checkArrivalTable u b q w (T w)

theorem arrivalSlice_of_tiles (u b q : ℕ) (T : Window → ℕ → ℕ → ℕ) (k : ℕ)
    (tiles : ∀ x ≤ q-k, arrivalTile u b q T k x = true) :
    arrivalSlice u b q T k = true := by
  simp only [arrivalSlice, windowSlice, List.all_eq_true, List.mem_range]
  intro x hx y hy z hz a _ c hc d hd
  by_cases h : a = 0
  · subst a
    rw [if_pos rfl]
    have tile := tiles x (by omega)
    simp only [arrivalTile, List.all_eq_true, List.mem_range] at tile
    exact tile y hy z hz c hc d hd
  · rw [if_neg h]

#print axioms arrivalSlice_of_tiles
theorem tablePass_of_slices (u b q : ℕ) (T : Window → ℕ → ℕ → ℕ)
    (ok : ∀ k ≤ q, arrivalSlice u b q T k = true)
    (p : Menu) (i j : Bool) (w : Window) (hw : domain q w) :
    tablePass u b q p i j w (T (firstZero w)) = sparsePass u b q p i j w := by
  unfold arrivalSlice at ok
  have checked := windowSlice_sound ok (firstZero w) (firstZero_domain hw)
  rw [if_pos (show (firstZero w).tx = 0 from rfl)] at checked
  exact tablePass_eq u b q p i j (firstZero w) _ checked w.tx

#print axioms tablePass_of_slices
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
