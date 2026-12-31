import Uniform2754OrdinaryHistoryPlan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 13500
variable {H : Type} [Fintype H] [DecidableEq H]
def levels : Finset ℕ := {0,2,6,14,30,62,126,254}
def lower (h : ℕ) := (levels.filter (· < h)).sup id
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
