import Uniform2754TransportIndependent
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
def surroundings (T : Table) : Finset Table :=
 univ.filter (fun U => ∀ k, ¬LocalKey k → U k = T k)
variable {K A B : Type} [Fintype K] [DecidableEq K]
 (w : Layout K) (b : Table → Base) (e : Table → B)
 (d : B → Driver K A) (z : B → A) (fuel : B → ℕ)
 (choose : B → A → K → Half × Half) (T : Table) {out : Cursor K A}
 (g : w.Complete (b T) T (d (e T)) (z (e T)) (fuel (e T)) out (choose (e T)))
 (again : List K) (fs : List (Visit w))
end
end Uniform2754.Menu.Transport.QueueSite.Layout
