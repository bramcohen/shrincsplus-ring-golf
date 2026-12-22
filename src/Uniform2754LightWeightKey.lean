import Uniform2754LightCostSwap
import Uniform2754LightSparsePass

/-! UNTESTED. Only the surviving second count and its label enter the successor.
The third count and label affect arrivals alone. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def weightKey (q n : ℕ) (w : Window) : Window :=
  let y := min w.y (q-w.x-(w.k+n))
  ⟨w.k, w.x, y, 0, w.tx, if y = 0 then 0 else w.ty, 0⟩

theorem weightKey_domain {q : ℕ} {w : Window} (hw : domain q w) (n : ℕ) :
    domain q (weightKey q n w) := by
  obtain ⟨size, tx, ty, _, x, _, _⟩ := hw
  change w.k+w.x+w.y+w.z ≤ q at size
  let y := min w.y (q-w.x-(w.k+n))
  have lim : w.k+w.x+y+0 ≤ q := by unfold y; omega
  have ht : (if y = 0 then 0 else w.ty) < 4 := by split <;> omega
  have zero : y = 0 → (if y = 0 then 0 else w.ty) = 0 := fun h => if_pos h
  exact ⟨lim, tx, ht, (by decide : (0 : ℕ) < 4), x, zero, fun _ => rfl⟩

def laneWeight (u b q : ℕ) (p : Menu) (i j : Bool) (w : Window) (n e : ℕ) :=
  eWeight w.k n
    (fun a l s hb t => slicedWord 5 u b w.k a l s i j (decide (hb = 1))
      ⟨t % 4, Nat.mod_lt _ (by decide)⟩)
    (fun hb s hit => P q p (decide (hb = 1)) true
      (Paired.Duty.fullStep w q (w.k+n) s hit)) e

theorem laneWeight_key (u b q : ℕ) (p : Menu) (i j : Bool) (w : Window) (n e : ℕ) :
    laneWeight u b q p i j (weightKey q n w) n e = laneWeight u b q p i j w n e := by
  have same (s hit : ℕ) : Paired.Duty.fullStep (weightKey q n w) q (w.k+n) s hit =
      Paired.Duty.fullStep w q (w.k+n) s hit := by
    have clip : min (min w.y (q-w.x-(w.k+n))) (q-w.x-(w.k+n)) =
        min w.y (q-w.x-(w.k+n)) := min_eq_left (min_le_right _ _)
    simp only [Paired.Duty.fullStep, weightKey, clip] <;>
      by_cases h : min w.y (q-w.x-(w.k+n)) = 0 <;> simp [h]
  simp only [laneWeight, show (weightKey q n w).k = w.k from rfl, same]

#print axioms weightKey_domain
#print axioms laneWeight_key
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
