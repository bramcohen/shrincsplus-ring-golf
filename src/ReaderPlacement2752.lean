import Mathlib

/-! ReaderMixture2752 §2, chain placement. At each class swap the
distinguished cell with a true packet chosen from earlier classes.
Keep the displaced word as well as the selected one. -/
namespace Uniform2752.Machine.Placement
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {n : ℕ} {C : Fin n → Type} {A : Type}

abbrev Blocks (C : Fin n → Type) (A : Type) := (i : Fin n) → C i → A

/-- Each target packet can depend on fixed exterior data and on
strictly earlier classes. -/
structure Plan (C : Fin n → Type) (A : Type) where
  base : (i : Fin n) → C i
  packet : Blocks C A → (i : Fin n) → C i
  earlier : ∀ x y i, (∀ j, j < i → x j = y j) → packet x i = packet y i

variable (p : Plan C A)

def place (x : Blocks C A) : Blocks C A :=
  fun i c => x i (Equiv.swap (p.base i) (p.packet x i) c)

theorem reply (x : Blocks C A) (i : Fin n) :
    place p x i (p.packet x i) = x i (p.base i) := by
  simp only [place, Equiv.swap_apply_right]

theorem displaced (x : Blocks C A) (i : Fin n) :
    place p x i (p.base i) = x i (p.packet x i) := by
  simp only [place, Equiv.swap_apply_left]

theorem place_injective : Function.Injective (place p) := by
  intro x y e
  have eq : ∀ m, ∀ i : Fin n, i.val = m → x i = y i := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      have same := p.earlier x y i fun j hj =>
        ih j.val (by rw [← hi]; exact hj) j rfl
      funext c
      obtain ⟨d, hd⟩ := (Equiv.swap (p.base i) (p.packet x i)).surjective c
      have h := congrFun (congrFun e i) d
      unfold place at h
      rw [← same, hd] at h
      exact h
  exact funext fun i => eq i.val i rfl

/-- Use on each fixed exterior and key. The sum includes unused
cells, even when the observable ignores them. -/
theorem place_sum [∀ i, Fintype (C i)] [Fintype A] {M : Type} [AddCommMonoid M]
    (f : Blocks C A → M) : (∑ x, f (place p x)) = ∑ x, f x :=
  Fintype.sum_bijective (place p) (Finite.injective_iff_bijective.mp (place_injective p))
    _ f (fun _ => rfl)

#print axioms reply
#print axioms displaced
#print axioms place_injective
#print axioms place_sum
end
end Uniform2752.Machine.Placement
