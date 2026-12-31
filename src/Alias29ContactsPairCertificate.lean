import Alias29ContactsPairProgress
import Alias29Balance
import Alias29ContactsPairTier
import Alias29ContactsPairUnit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 10600
def starting (u q : ℕ) (seen : Bool) (F : Scalar) :=
 (∑ k ∈ range (q+1), (q.choose k:ℚ) * (((u-1:ℕ):ℚ)^(q-k) * F false seen (origin k))) / (u:ℚ)^q
def validState (w : Window) (q : ℕ) :=
 within w.x w.tx ∧ within w.y w.ty ∧ within w.z w.tz ∧ w.k+w.x+w.y+w.z ≤ q
abbrev Schedule := ℕ → Bool → Bool → Window → ℕ → ℕ → ℚ
variable {u q : ℕ} {F : ℕ → Scalar} {A : Schedule}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
