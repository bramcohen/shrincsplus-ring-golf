import Uniform2754SmallPanelProd23_16_0
import Uniform2754SmallPanelProd23_16_1
import Uniform2754SmallPanelProd23_16_2
import Uniform2754SmallPanelProd23_16_3
import Uniform2754SmallPanelProd23_16_4
import Uniform2754SmallPanelProd23_16_5
import Uniform2754SmallPanelProd23_16_6
import Uniform2754SmallPanelProd23_16_7
import Uniform2754SmallPanelProd23_16_8
import Uniform2754SmallPanelProd23_16_9
import Uniform2754SmallPanelProd23_16_10
import Uniform2754SmallPanelProd23_32_0
import Uniform2754SmallPanelProd23_32_1
import Uniform2754SmallPanelProd23_32_2
import Uniform2754SmallPanelProd23_32_3
import Uniform2754SmallPanelProd23_32_4
import Uniform2754SmallPanelProd23_64_0
import Uniform2754SmallPanelProd23_64_1
import Uniform2754SmallPanelProd23_64_2
import Uniform2754SmallPanelProd23_64_3
import Uniform2754SmallPanelProd23_64_4
namespace Uniform2754.Small.Panel.Book
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option Elab.async false
theorem load23 : complete 23 = true := by
  simp only [complete,Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact P23_16_0.paidPage
    · exact P23_16_1.paidPage
    · exact P23_16_2.paidPage
    · exact P23_16_3.paidPage
    · exact P23_16_4.paidPage
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact P23_32_0.paidPage
    · exact P23_32_1.paidPage
    · exact P23_32_2.paidPage
    · exact P23_32_3.paidPage
    · exact P23_32_4.paidPage
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact P23_64_0.paidPage
    · exact P23_64_1.paidPage
    · exact P23_64_2.paidPage
    · exact P23_64_3.paidPage
    · exact P23_64_4.paidPage
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact P23_16_5.paidPage
    · exact P23_16_6.paidPage
    · exact P23_16_7.paidPage
    · exact P23_16_8.paidPage
    · exact P23_16_9.paidPage
    · exact P23_16_10.paidPage
#print axioms load23
end Uniform2754.Small.Panel.Book
