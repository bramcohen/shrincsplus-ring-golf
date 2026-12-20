import Uniform2754HighSourceOrderedEventOrdPinSoloMass
import Uniform2754HighSourceOrderedEventOrdPinSharedLate
import Uniform2754HighSourceOrderedEventOrdForestMomentData

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset RunChain ForestMass PinFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (h : Bool) (path : ℕ → Site) (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))
local notation "b" => Rows.bits (rows h)
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S

local notation "chainD" => ForestMoment.extend (ForestMoment.base h path)
local notation "feeB" => (fun t => 1+(B t:ℝ))

include hp in
/-- After accounting for all singleton legs, only the cost of sets
containing two or more pins on a common root leg remains. -/
theorem late_of_shared {N : ℕ} (hn : N ≤ 46)
    (hcost : sharedCost h path N ≤ 1987/10000) :
    woLate2 Q r F R A B N ≤ 1/4 := by
  have hc := (ForestMoment.base_data h path hp).mass hp R N
  have hz : ∑ Y ∈ RunChain.tail R N 46, jointCharge h path Y = 0 := by
    apply sum_eq_zero
    intro Y hy
    apply charge_terminal
    exact fun he => (mem_filter.mp hy).2 (fun i hi => he i (by omega))
  refine late_le_shared h path hp hn (fun Y => (chainD).mass (readDay Y) 36 9 ∅)
    ?_ hc hcost hz.le (by norm_num)
  intro Y hy
  simpa only [PinFlow.Route.price,sdiff_empty] using empty_bundle_le h path hp hy

#print axioms late_of_shared
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
