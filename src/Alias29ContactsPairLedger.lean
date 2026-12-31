import Alias29ContactsPairInteger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1750000
set_option maxRecDepth 10800
variable {u q s : ℕ} (cut : ℕ) (B : ℕ → Bill)
def firstSum (u q : ℕ) (seen : Bool) (B : Bill) :=
 ∑ k ∈ range (q+1), q.choose k * ((u-1)^(q-k) * B false seen (origin k))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
