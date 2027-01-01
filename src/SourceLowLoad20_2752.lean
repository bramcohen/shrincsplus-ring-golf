import SourceLowLoadT20_2752
import SourceLowLoadT21_2752
import SourceLowLoadT22_2752
import SourceLowLoadT23_2752
import SourceLowLoadT24_2752
import SourceLowLoadT25_2752
import SourceLowLoadT26_2752
import SourceLowLoadT27_2752

/-! **L.1.3**: `finalRow t = true` for all `t : Fin 28` with `20 ≤ t.val` (`q = 21..28`),
assembled with zero kernel work from per-load leaf modules. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
set_option autoImplicit false

theorem finalRow_loads_20_27 :
    ∀ t : Fin 28, 20 ≤ t.val → finalRow t = true := by
  rintro ⟨v, hv⟩ hlo
  have hcases : v = 20 ∨ v = 21 ∨ v = 22 ∨ v = 23 ∨
      v = 24 ∨ v = 25 ∨ v = 26 ∨ v = 27 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finalRow_t20
  · exact finalRow_t21
  · exact finalRow_t22
  · exact finalRow_t23
  · exact finalRow_t24
  · exact finalRow_t25
  · exact finalRow_t26
  · exact finalRow_t27

#print axioms finalRow_loads_20_27
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
