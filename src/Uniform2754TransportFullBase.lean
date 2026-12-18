import Uniform2754TransportEnvironment
import Uniform2754TransportBottom
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550

variable {K A B : Type} [Fintype K] [DecidableEq K]
    (w : Layout K) (sk : Answer) (e : Table → B)
    (d : B → Driver K A) (z : B → A) (fuel : B → ℕ)
    (choose : B → A → K → Half × Half) (T : Table) {out : Cursor K A}
    (g : w.Complete (Bottom.base sk T) T (d (e T)) (z (e T)) (fuel (e T)) out (choose (e T)))
    (again : List K) (fs : List (Visit w))

set_option linter.constructorNameAsVariable false in
theorem bottom_law (he : Known e) {x : K × Coord → Label}
    (hx : x ∈ box (w.build (w.menus (Bottom.base sk T) T (d (e T)) g)
      (w.summary (Bottom.base sk T) T (d (e T)) g again fs)).excluded) :
    let piece := w.historyPart (Bottom.base sk T) T (d (e T)) g again fs x ∩ surroundings T
    let whole := w.historyEvent (Bottom.base sk T) T (d (e T)) g again fs ∩ surroundings T
    ((piece.card : ℚ) / whole.card =
      ∏ j, mass (x j) / norm ((w.build (w.menus (Bottom.base sk T) T (d (e T)) g)
        (w.summary (Bottom.base sk T) T (d (e T)) g again fs)).excluded j)) ∧
    ∀ U ∈ piece, w.Complete (Bottom.base sk U) U (d (e U)) (z (e U)) (fuel (e U)) out (choose (e U)) ∧
      (∀ f ∈ fs, f.Stable T U (Bottom.base sk T)) ∧
      w.transcript (Bottom.base sk U) U (out:=out) again fs = w.transcript (Bottom.base sk T) T (out:=out) again fs :=
  w.environment_law (Bottom.base sk) e d z fuel choose T g again fs (Bottom.base_eq sk) he hx

#print axioms bottom_law
end
end Uniform2754.Menu.Transport.QueueSite.Layout
