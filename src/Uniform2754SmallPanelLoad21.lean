import Uniform2754SmallPanelProd21_16_0
import Uniform2754SmallPanelProd21_16_1
import Uniform2754SmallPanelProd21_16_2
import Uniform2754SmallPanelProd21_16_3
import Uniform2754SmallPanelProd21_16_4
import Uniform2754SmallPanelProd21_16_5
import Uniform2754SmallPanelProd21_16_6
import Uniform2754SmallPanelProd21_16_7
import Uniform2754SmallPanelProd21_16_8
import Uniform2754SmallPanelProd21_16_9
import Uniform2754SmallPanelProd21_16_10
import Uniform2754SmallPanelProd21_32_0
import Uniform2754SmallPanelProd21_32_1
import Uniform2754SmallPanelProd21_32_2
import Uniform2754SmallPanelProd21_32_3
import Uniform2754SmallPanelProd21_32_4
import Uniform2754SmallPanelProd21_64_0
import Uniform2754SmallPanelProd21_64_1
import Uniform2754SmallPanelProd21_64_2
import Uniform2754SmallPanelProd21_64_3
import Uniform2754SmallPanelProd21_64_4
namespace Uniform2754.Small.Panel.Book
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option Elab.async false
theorem load21 : complete 21 = true := by
  simp only [complete,Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact P21_16_0.paidPage
    · exact P21_16_1.paidPage
    · exact P21_16_2.paidPage
    · exact P21_16_3.paidPage
    · exact P21_16_4.paidPage
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact P21_32_0.paidPage
    · exact P21_32_1.paidPage
    · exact P21_32_2.paidPage
    · exact P21_32_3.paidPage
    · exact P21_32_4.paidPage
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact P21_64_0.paidPage
    · exact P21_64_1.paidPage
    · exact P21_64_2.paidPage
    · exact P21_64_3.paidPage
    · exact P21_64_4.paidPage
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact P21_16_5.paidPage
    · exact P21_16_6.paidPage
    · exact P21_16_7.paidPage
    · exact P21_16_8.paidPage
    · exact P21_16_9.paidPage
    · exact P21_16_10.paidPage
#print axioms load21
end Uniform2754.Small.Panel.Book
