import Uniform2754SmallPanelProd13_16_0
import Uniform2754SmallPanelProd13_16_1
import Uniform2754SmallPanelProd13_16_2
import Uniform2754SmallPanelProd13_16_3
import Uniform2754SmallPanelProd13_16_4
import Uniform2754SmallPanelProd13_16_5
import Uniform2754SmallPanelProd13_16_6
import Uniform2754SmallPanelProd13_16_7
import Uniform2754SmallPanelProd13_16_8
import Uniform2754SmallPanelProd13_16_9
import Uniform2754SmallPanelProd13_16_10
import Uniform2754SmallPanelProd13_32_0
import Uniform2754SmallPanelProd13_32_1
import Uniform2754SmallPanelProd13_32_2
import Uniform2754SmallPanelProd13_32_3
import Uniform2754SmallPanelProd13_32_4
import Uniform2754SmallPanelProd13_64_0
import Uniform2754SmallPanelProd13_64_1
import Uniform2754SmallPanelProd13_64_2
import Uniform2754SmallPanelProd13_64_3
import Uniform2754SmallPanelProd13_64_4
namespace Uniform2754.Small.Panel.Book
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option Elab.async false
theorem load13 : complete 13 = true := by
  simp only [complete,Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact P13_16_0.paidPage
    · exact P13_16_1.paidPage
    · exact P13_16_2.paidPage
    · exact P13_16_3.paidPage
    · exact P13_16_4.paidPage
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact P13_32_0.paidPage
    · exact P13_32_1.paidPage
    · exact P13_32_2.paidPage
    · exact P13_32_3.paidPage
    · exact P13_32_4.paidPage
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact P13_64_0.paidPage
    · exact P13_64_1.paidPage
    · exact P13_64_2.paidPage
    · exact P13_64_3.paidPage
    · exact P13_64_4.paidPage
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact P13_16_5.paidPage
    · exact P13_16_6.paidPage
    · exact P13_16_7.paidPage
    · exact P13_16_8.paidPage
    · exact P13_16_9.paidPage
    · exact P13_16_10.paidPage
#print axioms load13
end Uniform2754.Small.Panel.Book
