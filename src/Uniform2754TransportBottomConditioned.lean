import Uniform2754TransportBottomUpper
import Uniform2754TransportFullBase
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option exponentiation.threshold 550

variable {K A B : Type} [DecidableEq K] (w : Layout K)
  (sk : Answer) (T : Table)

/-- Exchange the concrete lower operands for a reference pair function.
An arbitrary computation of the leaf and salt data may choose the driver. -/
theorem fixed_input (ref : Base) (f : Preparation → B)
    (d : B → Driver K A) (n : B → ℕ) (cur : B → Cursor K A)
    (weight : B × Option (Cursor K A) → ℚ) :
    (∑ U, weight (w.sample (base sk) (f ∘ prepared) d n cur U)) =
    (∑ U, weight (w.sample (fun _ => ref) (f ∘ prepared) d n cur U)) := by
  have hp := independent_external outside_prepared
  exact w.same_mass _ _ (external sk) (fun _ _ _ => rfl) _
    (fun U V e => congrArg f (hp U V e)) d n cur weight

variable {K A B : Type} [Fintype K] [DecidableEq K]
    (w : Layout K) (sk : Answer) (f : EnvironmentData → B)
    (d : B → Driver K A) (z : B → A) (fuel : B → ℕ)
    (choose : B → A → K → Half × Half) (T : Table) {out : Cursor K A}
    (g : w.Complete (Bottom.base sk T) T (d (f (preassigned T))) (z (f (preassigned T))) (fuel (f (preassigned T))) out (choose (f (preassigned T))))
    (again : List K) (fs : List (Visit w))

set_option linter.constructorNameAsVariable false in
theorem preassigned_law {x : K × Coord → Label}
    (hx : x ∈ box (w.build (w.menus (Bottom.base sk T) T (d (f (preassigned T))) g)
      (w.summary (Bottom.base sk T) T (d (f (preassigned T))) g again fs)).excluded) :
    let piece := w.historyPart (Bottom.base sk T) T (d (f (preassigned T))) g again fs x ∩ surroundings T
    let whole := w.historyEvent (Bottom.base sk T) T (d (f (preassigned T))) g again fs ∩ surroundings T
    ((piece.card : ℚ) / whole.card =
      ∏ j, mass (x j) / norm ((w.build (w.menus (Bottom.base sk T) T (d (f (preassigned T))) g)
        (w.summary (Bottom.base sk T) T (d (f (preassigned T))) g again fs)).excluded j)) ∧
    ∀ U ∈ piece, w.Complete (Bottom.base sk U) U (d (f (preassigned U))) (z (f (preassigned U))) (fuel (f (preassigned U))) out (choose (f (preassigned U))) ∧
      (∀ f ∈ fs, f.Stable T U (Bottom.base sk T)) ∧
      w.transcript (Bottom.base sk U) U (out:=out) again fs = w.transcript (Bottom.base sk T) T (out:=out) again fs :=
  w.bottom_law sk (f ∘ preassigned) d z fuel choose T g again fs (known_use f) hx

#print axioms fixed_input
#print axioms preassigned_law
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
