import Uniform2754HighSourceOrderedEventOrdForestMomentBase
import Uniform2754HighSourceOrderedEventOrdPinRoute

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
open Finset RunChain ForestCert ForestMass
open Input (K lam)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable (h : Bool) (path : ℕ → Site) (hp : ∀ s, path (s+1) = Short2755.Primary.RootGame.Alias29.step (path s) ((ForestCert.rows h).bits s))
local notation "b" => Rows.bits (ForestCert.rows h)

include hp in
theorem base_pair : BasePair h path (base h path) := by
  refine ⟨(pair_geometry h path hp).2.2.2,le_rfl,?_,le_rfl⟩
  change ((1 + rowB param 11 : ℚ) : ℝ) ≤ 1 + (rowB param 11 : ℝ)
  rw [Rat.cast_add,Rat.cast_one]

#print axioms base_pair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
