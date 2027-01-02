import Uniform2754TransportBottomSelectors
import Uniform2754TransportEnvironment
import Uniform2754CallsUpper
import Uniform2754TransportFullBase
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
section
open Uniform2754.Calls
abbrev Upper := Wire.Place → Wire.Channel → Wire.Label → Wire.Label → Answer

def upperCell (p : Wire.Place) (ch : Wire.Channel) (x y : Wire.Label) : Cell :=
  ⟨Wire.upper p ch x y,Wire.upper_bound p ch x y⟩

theorem upper_outside (p ch x y) : ¬LocalKey (upperCell p ch x y) := by
  rintro (⟨s,e⟩|⟨s,e⟩)
  · exact Wire.upper_ring p ch x y s e.symm
  · exact Wire.upper_root p ch x y s e.symm

theorem upper_selector (p ch x y) : separateClass (selector (upperCell p ch x y)) := by
  cases ch with
  | merge h i =>
    right;right;right;left
    simp only [selector,upperCell,Wire.upper,Wire.header]
    omega
  | offer =>
    right;right;right;right
    exact ⟨0,by simp only [selector,upperCell,Wire.upper,Wire.header,Fin.val_zero]; omega⟩

def upperAnswers (T : Table) : Upper := fun p ch x y => T (upperCell p ch x y)

theorem known_upper : Known upperAnswers := by
  intro T U h
  funext p ch x y
  exact h _ (upper_outside p ch x y)

/-- Node indices can be supplied by any arrays of 129-bit words, including
the collision replacement branch used by CallsIndexed.nodeIndex. -/
def indexed {I : Type} (p : Wire.Place) (ch : Wire.Channel)
    (nodes : I → BitVec 129 × BitVec 129) (T : Table) (i : I) :=
  upperAnswers T p ch (nodes i).1.toFin (nodes i).2.toFin

theorem known_indexed {I : Type} (p : Wire.Place) (ch : Wire.Channel)
    (nodes : I → BitVec 129 × BitVec 129) : Known (indexed p ch nodes) := by
  intro T U h
  funext i
  exact congrFun (congrFun (congrFun (congrFun (known_upper T U h) p) ch)
    (nodes i).1.toFin) (nodes i).2.toFin

/-- Region selectors in Alias29ColumnFamilyLocate. At layer zero the kind-5
calls are local. The actual unmerged offers and all kind-6 joins are not. -/
def region (l : ℕ) (q : ℕ) :=
  (if l = 0 then q = 5*256 ∨ q = 6*256 else q = 2*256+(l-1)*4096) ∨
    q % 4096 = 4+l*256
theorem region_outside {l : ℕ} (hl : l ≤ 3) {k : Cell}
    (h : region l (selector k)) (hne : selector k ≠ 0x0500) : ¬LocalKey k := by
  apply outside
  rcases h with hi|ho
  · split at hi
    · exact .inr (.inr (.inr (.inl (by omega))))
    · exact .inr (.inl (by unfold upper;omega))
  · exact .inr (.inr (.inr (.inr ⟨⟨l,by omega⟩,by simp only;omega⟩)))

/-- A driver may depend on these complete independent answer maps.
The winning owner columns themselves are supplied through drive. -/
abbrev EnvironmentData := Preparation × Upper × (Keys separateClass → Answer)
def preassigned (T : Table) : EnvironmentData := (prepared T,upperAnswers T,env separateClass T)

theorem known_data : Known preassigned :=
  fun T U h => Prod.ext (outside_prepared T U h) (Prod.ext (known_upper T U h) (broad_env T U h))

theorem known_use {B : Type} (f : EnvironmentData → B) : Known (f ∘ preassigned) :=
  fun T U h => congrArg f (known_data T U h)

#print axioms known_data
#print axioms known_indexed
#print axioms region_outside
end

open Search Finset
open scoped Classical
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
