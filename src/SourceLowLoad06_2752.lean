import SourceLowLoad00_04_2752
import SourceLowLoadT05_2752
import SourceLowLoadT06_2752
import SourceLowLoadT07_2752
import SourceLowLoadT08_2752
import SourceLowLoadT09_2752

/-! **L.1.1**: `finalRow t = true` for all `t : Fin 28` with `t.val < 10` (`q = 1..10`),
assembled with zero kernel work from per-load leaf modules. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
set_option autoImplicit false

theorem finalRow06 : finalRow 5 = true := finalRow_t05

theorem finalRow_loads_00_09 : ∀ t : Fin 28, t.val < 10 → finalRow t = true := by
  rintro ⟨v, hv⟩ hlt
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨
      v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finalRow_t00
  · exact finalRow_t01
  · exact finalRow_t02
  · exact finalRow_t03
  · exact finalRow_t04
  · exact finalRow_t05
  · exact finalRow_t06
  · exact finalRow_t07
  · exact finalRow_t08
  · exact finalRow_t09

#print axioms finalRow06
#print axioms finalRow_loads_00_09
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
