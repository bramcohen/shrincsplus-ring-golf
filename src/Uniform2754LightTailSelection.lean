import Uniform2754LightLimitedArrival
import Uniform2754LightPairedTail

/-! UNTESTED. For both final tickets the marked prefix reads only binary labels.
The shared menu also needs arbitrary second labels when the last is zero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def tailLimit (b a : ℕ) : ℕ :=
  if a < 2 then 2 else if b = 1 then 0 else 1

theorem fill_firstZero (u b q : ℕ) (T : WeightTable) (w : Window)
    (used : w.tz < tailLimit b w.ty) :
    fillArrival u b q (tailLimit b) T (firstZero w) = T (firstZero w) := by
  unfold fillArrival
  exact if_pos used

theorem marked_fill (u b q : ℕ) (T : WeightTable) (w : Window)
    (y : w.ty < 2) (z : w.tz < 2) :
    fillArrival u b q (tailLimit b) T (firstZero w) = T (firstZero w) :=
  fill_firstZero u b q T w (by rw [tailLimit, if_pos y]; exact z)

theorem tail_fill (u q : ℕ) (T : WeightTable) (w : Window) (hw : domain q w)
    (used : (∃ d : ℕ, tag w = 4+4*d) ∨
      (∃ d a : ℕ, a < 2 ∧ tag w = 4+(16*d+4*a+1))) :
    fillArrival u 2 q (tailLimit 2) T (firstZero w) = T (firstZero w) := by
  apply fill_firstZero
  obtain ⟨_, _, ty, tz, _⟩ := hw
  unfold tailLimit
  rcases used with ⟨d, slot⟩ | ⟨d, a, ha, slot⟩ <;>
    unfold tag at slot <;> split_ifs <;> omega

theorem root_fill (u q : ℕ) (T : WeightTable) (w : Window) (hw : domain q w)
    (d : ℕ) (slot : tag w = 4+16*d) :
    fillArrival u 1 q (tailLimit 1) T (firstZero w) = T (firstZero w) := by
  obtain ⟨_, _, ty, tz, _⟩ := hw
  unfold tag at slot
  exact marked_fill u 1 q T w (by omega) (by omega)

#print axioms tail_fill
#print axioms root_fill
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
