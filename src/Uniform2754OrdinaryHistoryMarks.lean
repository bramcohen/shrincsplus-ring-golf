import Uniform2754OrdinaryHistoryArrivalState
import Alias29ContactsPairUnique
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {H : Type} {u b : ℕ} {g : H → Status}
 {f : Fin 4 → Bool} {m : Mask} {a : Labeling m H}
def tagged (g : H → Status) (w r : ℕ) (j : H) :=
 ∃ i,g j = .released w i r true
def unique (g : H → Status) :=
 ∀ w r, r=2 ∨ r=4 → ∀ j k,tagged g w r j → tagged g w r k → j=k
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
