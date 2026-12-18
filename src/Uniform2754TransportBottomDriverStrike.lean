import Uniform2754TransportBottomDriverTape
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
def observation (state : Session sz × (K × Coord → Bool)) : Option Query :=
  match state.1.1 with
  | .ask q _ =>
    if cached q state.1.2 = none ∧
      g state.1.2 q (PublicRun.visible (original (w.build a u)) state.2)
    then some q else none
  | _ => none

def strike (i : Fin n) : Prop :=
  ∃ q, observation w a u g (walk w a u draw s pg g d i.val) = some q ∧
      protectedHit w a q (d i)

def survival (j : ℕ) : ℚ :=
  flag (∀ i : Fin n, i.val < j → ¬strike w a u draw s pg g d i)

theorem preserved (i : Fin n) (z : Answer) :
    survival w a u draw s pg g (Function.update d i z) i.val =
    survival w a u draw s pg g d i.val := by
  have e (j : Fin n) (h : j.val < i.val) :
      strike w a u draw s pg g (Function.update d i z) j ↔ strike w a u draw s pg g d j := by
    have hne : j ≠ i := by intro eq; subst j;omega
    unfold strike
    rw [prefix_eq w a u draw s pg g d i z j.val h.le,Function.update_of_ne hne]
  have pass : (∀ j : Fin n, j.val < i.val → ¬strike w a u draw s pg g (Function.update d i z) j) ↔
      (∀ j : Fin n, j.val < i.val → ¬strike w a u draw s pg g d j) :=
    forall_congr' fun j => forall_congr' fun h => not_congr (e j h)
  exact congrArg flag (propext pass)

theorem predict (i : Fin n) :
    ∃ q, ∀ z, strike w a u draw s pg g (Function.update d i z) i → protectedHit w a q z := by
  cases e : observation w a u g (walk w a u draw s pg g d i.val) with
  | some q =>
    refine ⟨q,?_⟩
    rintro z ⟨q',h,hz⟩
    rw [prefix_eq w a u draw s pg g d i z i.val le_rfl,e] at h
    rw [Option.some.inj h,←Function.update_self i z d]
    exact hz
  | none =>
    refine ⟨⟨0,0⟩,?_⟩
    rintro z ⟨q',h,hz⟩
    rw [prefix_eq w a u draw s pg g d i z i.val le_rfl,e] at h
    contradiction

theorem delta (i : Fin n) :
    survival w a u draw s pg g d i.val - survival w a u draw s pg g d (i.val+1) =
      survival w a u draw s pg g d i.val * flag (strike w a u draw s pg g d i) := by
  let P := fun j => strike w a u draw s pg g d j
  have eq : (∀ j : Fin n, j.val < i.val+1 → ¬P j) ↔
      (∀ j : Fin n, j.val < i.val → ¬P j) ∧ ¬P i := by
    constructor
    · exact fun h => ⟨fun j hj => h j (by omega),h i (by omega)⟩
    intro h j hj
    by_cases e : j = i
    · exact e.symm ▸ h.2
    exact h.1 j (by omega)
  unfold P at eq
  unfold survival
  rw [eq]
  unfold flag
  split_ifs <;> norm_num <;> tauto

#print axioms predict
#print axioms delta
end
end Uniform2754.Compiler.Tape
