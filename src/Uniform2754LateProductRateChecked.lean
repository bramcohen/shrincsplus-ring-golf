import Uniform2754LateProductRateCacheData
import Uniform2754LateProductRateCellsZ0
import Uniform2754LateProductRateCellsA0
import Uniform2754LateProductRateCellsB0
import Uniform2754LateProductRateCellsC0
import Uniform2754LateProductRateCellsC1
import Uniform2754LateProductRateCellsC2
import Uniform2754LateProductRateCellsC3
import Uniform2754LateProductRateCellsC4
import Uniform2754LateProductRateCellsC5
import Uniform2754LateProductRateCellsC6
import Uniform2754LateProductRateCellsD0
import Uniform2754LateProductRateCellsD1
import Uniform2754LateProductRateCellsD2
import Uniform2754LateProductRateCellsD3
import Uniform2754LateProductRateCellsD4
import Uniform2754LateProductRateCellsD5
import Uniform2754LateProductRateCellsD6
import Uniform2754LateProductRateCellsE0
import Uniform2754LateProductRateCellsE1

namespace Uniform2754.LateProduct.Fast
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000

theorem allZ : Through (Projected 0 rawZ lookupZ) 0 :=
  projectZ_0

theorem allA : Through (Projected 1 rawA lookupA) 28 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨projectA_0, projectA_1⟩, projectA_2⟩, projectA_3⟩, projectA_4⟩, projectA_5⟩, projectA_6⟩, projectA_7⟩, projectA_8⟩, projectA_9⟩, projectA_10⟩, projectA_11⟩, projectA_12⟩, projectA_13⟩, projectA_14⟩, projectA_15⟩, projectA_16⟩, projectA_17⟩, projectA_18⟩, projectA_19⟩, projectA_20⟩, projectA_21⟩, projectA_22⟩, projectA_23⟩, projectA_24⟩, projectA_25⟩, projectA_26⟩, projectA_27⟩, projectA_28⟩

theorem allB : Through (Projected 1 rawB lookupB) 28 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨projectB_0, projectB_1⟩, projectB_2⟩, projectB_3⟩, projectB_4⟩, projectB_5⟩, projectB_6⟩, projectB_7⟩, projectB_8⟩, projectB_9⟩, projectB_10⟩, projectB_11⟩, projectB_12⟩, projectB_13⟩, projectB_14⟩, projectB_15⟩, projectB_16⟩, projectB_17⟩, projectB_18⟩, projectB_19⟩, projectB_20⟩, projectB_21⟩, projectB_22⟩, projectB_23⟩, projectB_24⟩, projectB_25⟩, projectB_26⟩, projectB_27⟩, projectB_28⟩

theorem allC : Through (Projected 1 rawC lookupC) 28 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨projectC_0, projectC_1⟩, projectC_2⟩, projectC_3⟩, projectC_4⟩, projectC_5⟩, projectC_6⟩, projectC_7⟩, projectC_8⟩, projectC_9⟩, projectC_10⟩, projectC_11⟩, projectC_12⟩, projectC_13⟩, projectC_14⟩, projectC_15⟩, projectC_16⟩, projectC_17⟩, projectC_18⟩, projectC_19⟩, projectC_20⟩, projectC_21⟩, projectC_22⟩, projectC_23⟩, projectC_24⟩, projectC_25⟩, projectC_26⟩, projectC_27⟩, projectC_28⟩

theorem allD : Through (Projected 2 rawD lookupD) 28 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨projectD_0, projectD_1⟩, projectD_2⟩, projectD_3⟩, projectD_4⟩, projectD_5⟩, projectD_6⟩, projectD_7⟩, projectD_8⟩, projectD_9⟩, projectD_10⟩, projectD_11⟩, projectD_12⟩, projectD_13⟩, projectD_14⟩, projectD_15⟩, projectD_16⟩, projectD_17⟩, projectD_18⟩, projectD_19⟩, projectD_20⟩, projectD_21⟩, projectD_22⟩, projectD_23⟩, projectD_24⟩, projectD_25⟩, projectD_26⟩, projectD_27⟩, projectD_28⟩

theorem allE : Through (Projected 2 rawE lookupE) 28 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨projectE_0, projectE_1⟩, projectE_2⟩, projectE_3⟩, projectE_4⟩, projectE_5⟩, projectE_6⟩, projectE_7⟩, projectE_8⟩, projectE_9⟩, projectE_10⟩, projectE_11⟩, projectE_12⟩, projectE_13⟩, projectE_14⟩, projectE_15⟩, projectE_16⟩, projectE_17⟩, projectE_18⟩, projectE_19⟩, projectE_20⟩, projectE_21⟩, projectE_22⟩, projectE_23⟩, projectE_24⟩, projectE_25⟩, projectE_26⟩, projectE_27⟩, projectE_28⟩

#print axioms allD
end Uniform2754.LateProduct.Fast
