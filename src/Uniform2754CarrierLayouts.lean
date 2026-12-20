import Uniform2754CarrierPlan
import Uniform2754CarrierDay16Tier33
import Uniform2754CarrierDay16Tier35
import Uniform2754CarrierDay16Tier38
import Uniform2754CarrierDay16Tier41
import Uniform2754CarrierDay16Tier44
import Uniform2754CarrierDay16Tier46
import Uniform2754CarrierDay16Tier50
import Uniform2754CarrierDay16Tier54

/-! Every final projection uses the planned center and demand partition. -/
open Uniform2754.CarrierPacked
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem Tier33.layout : Tier33.parts.map partKey = plan 35 := by decide +kernel
theorem Tier35.layout : Tier35.parts.map partKey = plan 37 := by decide +kernel
theorem Tier38.layout : Tier38.parts.map partKey = plan 40 := by decide +kernel
theorem Tier41.layout : Tier41.parts.map partKey = plan 43 := by decide +kernel
theorem Tier44.layout : Tier44.parts.map partKey = plan 46 := by decide +kernel
theorem Tier46.layout : Tier46.parts.map partKey = plan 48 := by decide +kernel
theorem Tier50.layout : Tier50.parts.map partKey = plan 52 := by decide +kernel
theorem Tier54.layout : Tier54.parts.map partKey = plan 56 := by decide +kernel

#print axioms Tier33.layout
#print axioms Tier35.layout
#print axioms Tier38.layout
#print axioms Tier41.layout
#print axioms Tier44.layout
#print axioms Tier46.layout
#print axioms Tier50.layout
#print axioms Tier54.layout
