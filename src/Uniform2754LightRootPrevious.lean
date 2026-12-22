import Uniform2754LightMenuAdvance

/-! UNTESTED. When the input's second tag is zero, every successor
has third tag zero. Only sixteen hits per group can be read. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3000000
namespace FitMenu

structure SameTwoTags (p r : Menu) : Prop where
  base : ∀ g < 6, ∀ j < 4, p g j = r g j
  hits : ∀ g < 6, ∀ d < 16, p g (4+4*d) = r g (4+4*d)

theorem SameTwoTags.price {p r : Menu} (eq : SameTwoTags p r)
    (q : ℕ) (h : Bool) (w : Window) (tx : w.tx < 4) (ty : w.ty < 4) (tz : w.tz = 0) :
    P q p h true w = P q r h true w := by
  have hg : groupOf h w.k < 6 := by cases h <;> simp [groupOf] <;> omega
  have hit := eq.hits _ hg (4*w.tx+w.ty) (by omega)
  rw [show 4+4*(4*w.tx+w.ty) = 4+16*w.tx+4*w.ty+w.tz by omega] at hit
  have low := eq.base _ hg
  simp only [P, hit, low 0 (by decide), low 1 (by decide), low 2 (by decide), low 3 (by decide)]

theorem SameTwoTags.stage {p r : Menu} (eq : SameTwoTags p r)
    (u b q : ℕ) (h : Bool) (w : Window) (tx : w.tx < 4) (ty : w.ty = 0) :
    stageCost u b q p h w = stageCost u b q r h w := by
  rw [stageCost_eq, stageCost_eq]
  refine sum_congr rfl fun n _ => ?_
  unfold cost slicedCost
  split
  · congr 1
    refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => sum_congr rfl fun t _ => ?_
    congr 1
    apply eq.price
    · simp only [Paired.Duty.fullStep]
      split
      · decide
      · exact t.isLt
    · exact tx
    · simp [Paired.Duty.fullStep, ty]
  · rfl

#print axioms SameTwoTags.stage
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
