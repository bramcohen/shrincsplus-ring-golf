import Uniform2752ReaderPlace

/-!
# Placement of an adaptive query schedule (ReaderMixture §2, chain classes)

A signer that asks its hash queries in a fixed adaptive order gives a schedule: a classifier
`cls : D → Option ℕ` sorting cells into classes `0, 1, …, n − 1` (or no class), a distinguished
cell `d0 k` in each class, and the true packet `tp k x` of step `k`, a cell of class `k` computed
from the table only on the earlier classes and on unclassified cells.

`placeUpTo m` performs the swap steps `0, …, m − 1` in order (each one a `swapStep`, hence a
bijection). For the full placement `T = placeUpTo n y` of a normalized table `y`:

* `placed_tp`: `T (tp k T) = y (d0 k)` for every `k < n`. The physical answer to the true packet
  of step `k`, computed from the physical table itself, is the normalized word at the
  distinguished cell. This is the triangular identification: each true packet is computed from
  physical answers of earlier steps, which are already placed and are not moved again.
* `placed_off`: unclassified cells, and classes at or above `n`, are unchanged.
* `placeUpTo n` is an `Equiv`, so sums over tables are preserved (`sum_placeUpTo`).

The concrete classifier, distinguished cells and true packets of the 2,752 signer (from
`Top2752Leaves` and `VerificationFoldPairs`) are supplied separately; this file is generic.
-/
set_option autoImplicit false

namespace Uniform2752.Reader.Schedule
open Uniform2752.Reader.Place

variable {D α : Type} [DecidableEq D]

/-- An adaptive schedule of `n` steps on cells `D`. -/
structure Sched (D α : Type) where
  n : ℕ
  cls : D → Option ℕ
  d0 : ℕ → D
  hd0 : ∀ k, k < n → cls (d0 k) = some k
  tp : ℕ → (D → α) → D
  htp : ∀ k, k < n → ∀ x, cls (tp k x) = some k
  /-- The true packet of step `k` reads only earlier classes and unclassified cells. -/
  reads : ∀ k, k < n → ∀ x x', (∀ d, (∀ j, cls d = some j → j < k) → x d = x' d) →
    tp k x = tp k x'

namespace Sched
variable (s : Sched D α)

/-- The cells of class `k`. -/
def S (k : ℕ) : Set D := {d | s.cls d = some k}

/-- The cells step `k` may read: earlier classes and unclassified cells. -/
def R (k : ℕ) : Set D := {d | ∀ j, s.cls d = some j → j < k}

omit [DecidableEq D] in
theorem disj (k : ℕ) : ∀ d ∈ s.R k, d ∉ s.S k := fun _ hd hS => lt_irrefl k (hd k hS)

/-- The step that moves nothing. -/
def idStep : PlaceStep D α where
  S := ∅
  R := Set.univ
  disj _ _ h := h
  σ _ := Equiv.refl _
  supp _ _ _ := rfl
  reads _ _ _ := rfl

/-- Step `k` of the schedule: swap the distinguished cell with the true packet (none past `n`). -/
def step (k : ℕ) : PlaceStep D α :=
  if hk : k < s.n then
    swapStep (s.S k) (s.R k) (s.disj k) (s.d0 k) (s.hd0 k hk) (s.tp k) (s.htp k hk) (s.reads k hk)
  else idStep

/-- Steps `0, …, m − 1`, first step first. -/
def placeUpTo : ℕ → (D → α) ≃ (D → α)
  | 0 => Equiv.refl _
  | m + 1 => (placeUpTo m).trans (s.step m).equiv

theorem placeUpTo_succ (m : ℕ) (x : D → α) :
    s.placeUpTo (m + 1) x = (s.step m).equiv (s.placeUpTo m x) := rfl

theorem step_off (k : ℕ) (x : D → α) (d : D) (hd : s.cls d ≠ some k) :
    (s.step k).equiv x d = x d := by
  unfold step
  split
  · exact PlaceStep.equiv_off _ x d hd
  · exact PlaceStep.equiv_off _ x d (fun h => h)

/-- Steps `a, …, b − 1` leave a cell outside those classes unchanged. -/
theorem stable (a : ℕ) (x : D → α) (d : D) :
    ∀ b, a ≤ b → (∀ j, a ≤ j → j < b → s.cls d ≠ some j) →
      s.placeUpTo b x d = s.placeUpTo a x d := by
  intro b
  induction b with
  | zero => intro hab _; rw [Nat.le_zero.mp hab]
  | succ b ih =>
    intro hab hd
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · rw [placeUpTo_succ, s.step_off b _ d (hd b (by omega) (by omega))]
      exact ih (by omega) fun j h1 h2 => hd j h1 (by omega)
    · rw [show a = b + 1 by omega]

/-- Cells outside classes `0, …, m − 1` are unchanged by `placeUpTo m`. -/
theorem placed_off (m : ℕ) (x : D → α) (d : D) (hd : ∀ j, j < m → s.cls d ≠ some j) :
    s.placeUpTo m x d = x d :=
  s.stable 0 x d m (Nat.zero_le _) fun j _ hj => hd j hj

/-- The triangular identification: after all `n` steps, the physical answer to the true packet of
step `k` (computed from the physical table) is the normalized word at the distinguished cell. -/
theorem placed_tp (y : D → α) (k : ℕ) (hk : k < s.n) :
    s.placeUpTo s.n y (s.tp k (s.placeUpTo s.n y)) = y (s.d0 k) := by
  set X := s.placeUpTo k y with hX
  -- the full placement agrees with the step-`k + 1` placement off the later classes
  have later : ∀ d, (∀ j, k + 1 ≤ j → j < s.n → s.cls d ≠ some j) →
      s.placeUpTo s.n y d = s.placeUpTo (k + 1) y d :=
    fun d hd => s.stable (k + 1) y d s.n (by omega) hd
  -- on the read set of step `k` nothing has moved since `X`
  have onR : ∀ d, (∀ j, s.cls d = some j → j < k) → s.placeUpTo s.n y d = X d := by
    intro d hd
    rw [later d (fun j h1 _ he => by have := hd j he; omega), placeUpTo_succ,
      s.step_off k _ d (fun he => lt_irrefl k (hd k he))]
  have htpeq : s.tp k (s.placeUpTo s.n y) = s.tp k X := s.reads k hk _ _ onR
  rw [htpeq]
  have hcls := s.htp k hk X
  rw [later _ (fun j h1 _ he => by rw [hcls] at he; injection he with he; omega), placeUpTo_succ]
  have hs : s.step k = swapStep (s.S k) (s.R k) (s.disj k) (s.d0 k) (s.hd0 k hk) (s.tp k)
      (s.htp k hk) (s.reads k hk) := dif_pos hk
  rw [hs]
  refine (swapStep_tp (s.S k) (s.R k) (s.disj k) (s.d0 k) (s.hd0 k hk) (s.tp k) (s.htp k hk)
    (s.reads k hk) X).trans ?_
  rw [hX, s.placed_off k y (s.d0 k) fun j hj he => by
    rw [s.hd0 k hk] at he; injection he with he; omega]

/-- Placement preserves sums over a finite table type, hence the uniform law. -/
theorem sum_placeUpTo {β : Type} [AddCommMonoid β] (m : ℕ) [Fintype D] [Fintype α] [DecidableEq α]
    (f : (D → α) → β) : ∑ x, f (s.placeUpTo m x) = ∑ x, f x :=
  Equiv.sum_comp (s.placeUpTo m) f

end Sched

#print axioms Sched.placed_tp
#print axioms Sched.placed_off
#print axioms Sched.sum_placeUpTo
end Uniform2752.Reader.Schedule
