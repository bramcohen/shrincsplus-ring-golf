import Uniform2754PolicyMargin
import Uniform2754Budget
import Uniform2754Load17Sizes
import Uniform2754Load18Sizes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open _root_.Alias29
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem checkedSizes17 : SizeBundle 17 :=
  ⟨Integer.Recover.Load17.size1u16,
   Integer.Recover.Load17.size2u16,
   Integer.Recover.Load17.size3u16,
   Integer.Recover.Load17.size4u16,
   Integer.Recover.Load17.size5u16,
   Integer.Recover.Load17.size6u16,
   Integer.Recover.Load17.size7u16,
   Integer.Recover.Load17.size8u16,
   Integer.Recover.Load17.size9u16,
   Integer.Recover.Load17.size10u16,
   Integer.Recover.Load17.size10u32,
   Integer.Recover.Load17.size10u64⟩
theorem checkedValues17 : Values 16 := by
  intro k
  fin_cases k
  · exact Integer.Recover.Load17.result
  · exact Integer.Recover.Load17.W32.result
  · exact Integer.Recover.Load17.W64.result
theorem checkedSizes18 : SizeBundle 18 :=
  ⟨Integer.Recover.Load18.size1u16,
   Integer.Recover.Load18.size2u16,
   Integer.Recover.Load18.size3u16,
   Integer.Recover.Load18.size4u16,
   Integer.Recover.Load18.size5u16,
   Integer.Recover.Load18.size6u16,
   Integer.Recover.Load18.size7u16,
   Integer.Recover.Load18.size8u16,
   Integer.Recover.Load18.size9u16,
   Integer.Recover.Load18.size10u16,
   Integer.Recover.Load18.size10u32,
   Integer.Recover.Load18.size10u64⟩
theorem checkedValues18 : Values 17 := by
  intro k
  fin_cases k
  · exact Integer.Recover.Load18.result
  · exact Integer.Recover.Load18.W32.result
  · exact Integer.Recover.Load18.W64.result

theorem checkedMixed : Certified mixedPlan :=
  (mixed checkedSizes17 checkedSizes18 checkedValues17 checkedValues18).1

theorem checkedPrices :
    within 2510 3089 1136 86 101 (140833386/10^5) ∧
    within 2706 3631 1676 86 184 (4733386/10^5) :=
  fifthAndFrozen checkedSizes17 checkedSizes18 checkedValues17 checkedValues18

theorem protectedHalf {a b c d e : ℚ}
    (ha : a ≤ Uniform2754.review (140833386/10^5))
    (hb : b ≤ Uniform2754.review (140833386/10^5))
    (hc : c ≤ Uniform2754.review (140833386/10^5))
    (hd : d ≤ Uniform2754.review (140833386/10^5))
    (he : e ≤ Uniform2754.review (140833386/10^5)) :
    within (2510+a) (3089+b) (1136+c) (86+d) (101+e) (70416693/10^5) := by
  obtain ⟨_,hm,hdirect⟩ := mixed checkedSizes17 checkedSizes18 checkedValues17 checkedValues18
  have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by norm_num : (0 : ℚ) ≤ 10^6))
    (by unfold Uniform2754.scale; norm_num : 0 ≤ Uniform2754.scale)
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdirect (by norm_num : (0 : ℚ) ≤ 10^6))
    (by unfold Uniform2754.scale; norm_num : 0 ≤ Uniform2754.scale)
  exact Uniform2754.newRoom h m ha hb hc hd he
#print axioms checkedMixed
#print axioms checkedPrices
#print axioms protectedHalf
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
