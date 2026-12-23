import Uniform2754LightNeutralNeed

/-! UNTESTED. Grouping incurs no rounding loss on a reachable tag.
Unreachable tags are intentionally excluded from this equality. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2600000
namespace FitMenu

theorem three_limit_group (h : Bool) (w : Window) :
    Lthree h w = Lcap (groupOf h w.k) := by
  cases h
  · simp only [Lthree, Bool.false_eq_true, if_false, groupOf, Bool.toNat, cond_false, mul_zero, zero_add]
    unfold Lcap
    split_ifs <;> omega
  · have lo : 2 ≤ groupOf true w.k := by simp [groupOf] <;> omega
    simp [Lthree, Lcap, show groupOf true w.k ≠ 0 by omega, show groupOf true w.k ≠ 1 by omega]

theorem three_tag_eq (p : Menu) (neutral : ∀ g, ∀ j < 4, p g j = S)
    (h : Bool) (w : Window) (hw : domain 3 w) :
    fit 3 (4000 * 2^144) p (fun b v => Lthree b v * H 3) (groupOf h w.k) (tag w) =
      groupPrice (Lcap (groupOf h w.k)) := by
  rw [fit, if_neg (show ¬ tag w < 4 by unfold tag; omega)]
  let f := need 3 (4000 * 2^144) p (fun b v => Lthree b v * H 3)
  have cost (b : Bool) (v : Window) (hv : domain 3 v) :
      f b v = groupPrice (Lcap (groupOf b v.k)) := by
    rw [show f b v = groupPrice (Lthree b v) from neutral_need 3 p neutral Lthree b v hv,
      three_limit_group]
  apply le_antisymm
  · apply (field_le f _ _ _ _).mpr
    intro b v hv same _
    rw [cost b v hv, same]
  · exact (cost h w hw).symm.le.trans
      ((field_le f 3 (groupOf h w.k) (tag w) _).mp le_rfl h w hw rfl rfl)

#print axioms three_tag_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
