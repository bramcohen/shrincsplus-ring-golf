import Uniform2754OrdinaryHistoryArrivalProduct
import Alias29ContactsPairStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 12000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {u b k : ℕ} {key : X → Fin u}
 {w : Path} {Z : H → Finset X} {M : H → ℚ} {g : H → Status} {z B : ℚ} {m : Mask}
 {V : (H → Choice) → (H → Fin (radix b)) → ℚ}
def kept (k : ℕ) (m : Mask) (g : H → Status)
    (V : (H → Choice) → (H → Fin (radix b)) → ℚ) (r : H → Choice) (t : H → Fin (radix b)) :=
 if count g r < k+m.card*2 then V r t else 0
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
