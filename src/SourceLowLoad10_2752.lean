import SourceLowLoadT10_2752
import SourceLowLoadT11_2752
import SourceLowLoadT12_2752
import SourceLowLoadT13_2752
import SourceLowLoadT14_2752
import SourceLowLoadT15_2752
import SourceLowLoadT16_2752
import SourceLowLoadT17_2752
import SourceLowLoadT18_2752
import SourceLowLoadT19_2752

/-! **L.1.2**: `finalRow t = true` for all `t : Fin 28` with `10 ≤ t.val ∧ t.val < 20` (`q = 11..20`),
assembled with zero kernel work from per-load leaf modules. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
set_option autoImplicit false

theorem finalRow_loads_10_19 :
    ∀ t : Fin 28, 10 ≤ t.val ∧ t.val < 20 → finalRow t = true := by
  rintro ⟨v, hv⟩ ⟨hlo, hhi⟩
  have hcases : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨
      v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finalRow_t10
  · exact finalRow_t11
  · exact finalRow_t12
  · exact finalRow_t13
  · exact finalRow_t14
  · exact finalRow_t15
  · exact finalRow_t16
  · exact finalRow_t17
  · exact finalRow_t18
  · exact finalRow_t19

#print axioms finalRow_loads_10_19
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
