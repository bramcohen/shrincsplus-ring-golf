import Uniform2754LightRootPrevious
import Uniform2754LightRootSupport

/-! UNTESTED. Only the fields with two zero trailing tags reach the
root. Their maxima depend on just 96 previous tags. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3000000
namespace FitMenu

theorem SameTwoTags.root_hit {p r : Menu} (eq : SameTwoTags p r)
    (u q : ℕ) (base : Menu) (g d : ℕ) :
    advanceMenu u 1 q base p g (4+16*d) = advanceMenu u 1 q base r g (4+16*d) := by
  simp only [advanceMenu, fit, if_neg (show ¬ 4+16*d < 4 by omega)]
  let D := 1000 * advanceUnit u 1 q 1
  let f := fun (m : Menu) => need q D base (fun h w => 999 * stageCost u 1 q m h w)
  have same (h : Bool) (w : Window) (hw : domain q w) (slot : tag w = 4+16*d) :
      f p h w = f r h w := by
    obtain ⟨_, tx, ty, tz, _⟩ := hw
    unfold tag at slot
    have zero : w.ty = 0 := by omega
    simp only [f, need, eq.stage u 1 q h w tx zero]
  have cmp (a : ℕ) :
      field (f p) q g (4+16*d) ≤ a ↔ field (f r) q g (4+16*d) ≤ a := by
    rw [field_le, field_le]
    constructor
    · intro h b w hw hg ht
      rw [← same b w hw ht]
      exact h b w hw hg ht
    · intro h b w hw hg ht
      rw [same b w hw ht]
      exact h b w hw hg ht
  exact le_antisymm ((cmp _).mpr le_rfl) ((cmp _).mp le_rfl)

theorem SameTwoTags.root {p r : Menu} (eq : SameTwoTags p r)
    (u q : ℕ) (base : Menu) :
    ticketRoot u q (advanceMenu u 1 q base p) =
      ticketRoot u q (advanceMenu u 1 q base r) := by
  apply ticketRoot_support
  · intro g _ j hj
    simp only [advanceMenu, fit, if_pos (show j < 4 by omega)]
  · exact fun g _ d _ => eq.root_hit u q base g d

#print axioms SameTwoTags.root
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
