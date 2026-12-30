import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Triangular placement steps are bijections (ReaderMixture §2, placement inverse)

The physical table is reached from the normalized source table by successive placement steps. A step
moves only the cells of one class `S` by a permutation `σ x` of the cells, and that permutation reads
the table only on a set `R` disjoint from `S` (the earlier classes, coefficients and fixed data). Then

    step x d = x (σ x d)

is a bijection of tables with inverse `T ↦ T ∘ (σ T)⁻¹` (`PlaceStep.equiv`): the moved class is
not read, so the permutation computed from the image equals the one computed from the argument.
`place` composes a list of steps (classes in order: chains, upper blocks, deep cells, owners);
its inverse peels the steps in reverse order. Every step fixes the table off its class
(`equiv_off`), and on the class the physical word at `d` is the source word at `σ x d` (`equiv_on`).
Being a bijection of a finite table type, `place` preserves sums over tables (`sum_place`), hence the
uniform law. These are the generic facts; the concrete classes and permutations are separate.
-/
set_option autoImplicit false

namespace Uniform2752.Reader.Place

variable {D α : Type}

/-- One placement step: permute the cells of `S` by `σ x`, reading `x` only on `R`, disjoint from `S`. -/
structure PlaceStep (D α : Type) where
  S : Set D
  R : Set D
  disj : ∀ d ∈ R, d ∉ S
  σ : (D → α) → Equiv.Perm D
  supp : ∀ x d, d ∉ S → σ x d = d
  reads : ∀ x x', (∀ d ∈ R, x d = x' d) → σ x = σ x'

namespace PlaceStep
variable (st : PlaceStep D α)

theorem symm_supp (x : D → α) (d : D) (hd : d ∉ st.S) : (st.σ x).symm d = d := by
  have := st.supp x d hd
  rw [Equiv.symm_apply_eq]; exact this.symm

/-- The forward map. -/
def fwd (x : D → α) : D → α := fun d => x (st.σ x d)

/-- The inverse map. -/
def bwd (T : D → α) : D → α := fun d => T ((st.σ T).symm d)

theorem σ_fwd (x : D → α) : st.σ (st.fwd x) = st.σ x :=
  st.reads _ _ fun d hd => by simp only [fwd, st.supp x d (st.disj d hd)]

theorem σ_bwd (T : D → α) : st.σ (st.bwd T) = st.σ T :=
  st.reads _ _ fun d hd => by simp only [bwd, st.symm_supp T d (st.disj d hd)]

/-- A placement step is a bijection of tables. -/
def equiv : (D → α) ≃ (D → α) where
  toFun := st.fwd
  invFun := st.bwd
  left_inv x := by
    funext d
    simp only [bwd, st.σ_fwd, fwd, Equiv.apply_symm_apply]
  right_inv T := by
    funext d
    simp only [fwd, st.σ_bwd, bwd, Equiv.symm_apply_apply]

theorem equiv_off (x : D → α) (d : D) (hd : d ∉ st.S) : st.equiv x d = x d := by
  change x (st.σ x d) = x d
  rw [st.supp x d hd]

theorem equiv_on (x : D → α) (d : D) : st.equiv x d = x (st.σ x d) := rfl

/-- The step does not change the table on its read set. -/
theorem equiv_read (x : D → α) (d : D) (hd : d ∈ st.R) : st.equiv x d = x d :=
  st.equiv_off x d (st.disj d hd)
end PlaceStep

/-- The composite placement of a list of steps, first step first. -/
def place : List (PlaceStep D α) → (D → α) ≃ (D → α)
  | [] => Equiv.refl _
  | st :: rest => st.equiv.trans (place rest)

theorem place_nil : place ([] : List (PlaceStep D α)) = Equiv.refl _ := rfl

theorem place_cons (st : PlaceStep D α) (rest : List (PlaceStep D α)) (x : D → α) :
    place (st :: rest) x = place rest (st.equiv x) := rfl

/-- Cells in no step's class are left unchanged. -/
theorem place_off (l : List (PlaceStep D α)) (x : D → α) (d : D) (hd : ∀ st ∈ l, d ∉ st.S) :
    place l x d = x d := by
  induction l generalizing x with
  | nil => rfl
  | cons st rest ih =>
    rw [place_cons, ih _ fun s hs => hd s (List.mem_cons_of_mem _ hs)]
    exact st.equiv_off x d (hd st List.mem_cons_self)

/-- Sums over tables are invariant under placement; with a finite table type this is the uniform law. -/
theorem sum_place {β : Type} [AddCommMonoid β] [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (l : List (PlaceStep D α)) (f : (D → α) → β) :
    ∑ x, f (place l x) = ∑ x, f x :=
  Equiv.sum_comp (place l) f

#print axioms PlaceStep.equiv
#print axioms place_off
#print axioms sum_place

/-- A chain-class step: the source word at the distinguished cell `d0` goes to the true packet
`tp x`, computed from the table on `R` only; the two cells are exchanged and all others stay. -/
def swapStep [DecidableEq D] (S R : Set D) (disj : ∀ d ∈ R, d ∉ S) (d0 : D) (h0 : d0 ∈ S)
    (tp : (D → α) → D) (htp : ∀ x, tp x ∈ S)
    (hread : ∀ x x', (∀ d ∈ R, x d = x' d) → tp x = tp x') : PlaceStep D α where
  S := S
  R := R
  disj := disj
  σ x := Equiv.swap (tp x) d0
  supp x d hd := Equiv.swap_apply_of_ne_of_ne (fun e => hd (e ▸ htp x)) (fun e => hd (e ▸ h0))
  reads x x' h := by rw [hread x x' h]

theorem swapStep_tp [DecidableEq D] (S R : Set D) (disj : ∀ d ∈ R, d ∉ S) (d0 : D) (h0 : d0 ∈ S)
    (tp : (D → α) → D) (htp : ∀ x, tp x ∈ S)
    (hread : ∀ x x', (∀ d ∈ R, x d = x' d) → tp x = tp x') (x : D → α) :
    (swapStep S R disj d0 h0 tp htp hread).equiv x (tp x) = x d0 := by
  change x (Equiv.swap (tp x) d0 (tp x)) = x d0
  rw [Equiv.swap_apply_left]

#print axioms swapStep_tp
end Uniform2752.Reader.Place
