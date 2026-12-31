import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

/-! The free-word exchange of §6 in `docs/reduction/Uniform2754WorkerThreeReplayLaw.md`.  It
is generic over cells `Q` and answers `A`.

A service reads at most one new cell per tape step.  `kfun d j` is the cell of the first
public read at step `j` on the free set `N`, if any.  It depends only on the tape strictly
before `j` (`Adaptive.pre`) and never repeats a cell (`Adaptive.distinct`).

* `dest T d`: the table `T` with `T(k_j)` replaced by `d(j)` at every present key.  `tape' T d`
  puts the old `T(k_j)` at those tape indices.
* `dest_fresh`: `dest T d (k_j) = d j`.  `dest_same`: cells that are never read keep `T`.
* `exchange_injective` and `exchange_bijective`: the map `(T|N, d) ↦ (dest|N, tape')` is a
  bijection of `(N → A) × (Fin n → A)`.
* `sum_transfer`: so for every `F`, `Σ F(dest, tape') = Σ F(T, d)`.  This is (5)–(6) there:
  the destination with its tape has the uniform law. -/

namespace Alias29.U2752.Coupled
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {Q A : Type} (N : Finset Q) (n : ℕ)

/-- A first-read schedule on the free set. -/
structure Adaptive where
  k : (Fin n → A) → Fin n → Option Q
  pre : ∀ d₁ d₂ (j : Fin n), (∀ i : Fin n, i < j → d₁ i = d₂ i) → k d₁ j = k d₂ j
  inN : ∀ d j q, k d j = some q → q ∈ N
  distinct : ∀ d (i j : Fin n) q, k d i = some q → k d j = some q → i = j

variable {N n} (S : Adaptive (A := A) N n)

/-- The destination on all cells. -/
def destFull (T : Q → A) (d : Fin n → A) (q : Q) : A :=
  if h : ∃ j, S.k d j = some q then d h.choose else T q

theorem dest_fresh (T : Q → A) (d : Fin n → A) {j : Fin n} {q : Q} (e : S.k d j = some q) :
    destFull S T d q = d j := by
  have h : ∃ j, S.k d j = some q := ⟨j, e⟩
  rw [destFull, dif_pos h, S.distinct d _ _ q h.choose_spec e]

theorem dest_same (T : Q → A) (d : Fin n → A) {q : Q} (h : ∀ j, S.k d j ≠ some q) :
    destFull S T d q = T q := by
  rw [destFull, dif_neg (not_exists.mpr h)]

/-- The table on the free set. -/
abbrev Cells (N : Finset Q) := {q // q ∈ N}

def dest (T : Cells N → A) (d : Fin n → A) (c : Cells N) : A :=
  if h : ∃ j, S.k d j = some c.1 then d h.choose else T c

def tape' (T : Cells N → A) (d : Fin n → A) (j : Fin n) : A :=
  match S.k d j with
  | some q => if hq : q ∈ N then T ⟨q, hq⟩ else d j
  | none => d j

def exchange (z : (Cells N → A) × (Fin n → A)) : (Cells N → A) × (Fin n → A) :=
  (dest S z.1 z.2, tape' S z.1 z.2)

theorem dest_at (T : Cells N → A) (d : Fin n → A) {j : Fin n} {q : Q} (e : S.k d j = some q)
    (hq : q ∈ N) : dest S T d ⟨q, hq⟩ = d j := by
  have h : ∃ j, S.k d j = some q := ⟨j, e⟩
  rw [dest, dif_pos h, S.distinct d _ _ q h.choose_spec e]

theorem tape_at (T : Cells N → A) (d : Fin n → A) {j : Fin n} {q : Q} (e : S.k d j = some q)
    (hq : q ∈ N) : tape' S T d j = T ⟨q, hq⟩ := by
  unfold tape'
  rw [e]
  simp only [dif_pos hq]

theorem tape_none (T : Cells N → A) (d : Fin n → A) {j : Fin n} (e : S.k d j = none) :
    tape' S T d j = d j := by
  unfold tape'
  rw [e]

theorem exchange_injective : Function.Injective (exchange S) := by
  rintro ⟨T₁, d₁⟩ ⟨T₂, d₂⟩ e
  simp only [exchange, Prod.mk.injEq] at e
  obtain ⟨eD, eT⟩ := e
  have dd : ∀ m, ∀ j : Fin n, j.val = m → d₁ j = d₂ j := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hj
      have pre : ∀ i : Fin n, i < j → d₁ i = d₂ i := fun i hi =>
        ih i.val (by rw [← hj]; exact hi) i rfl
      have kk := S.pre d₁ d₂ j pre
      cases hk : S.k d₁ j with
      | none =>
        have t1 := tape_none S T₁ d₁ hk
        have t2 := tape_none S T₂ d₂ (kk.symm.trans hk)
        rw [← t1, ← t2]
        exact congrFun eT j
      | some q =>
        have hq := S.inN d₁ j q hk
        have a1 := dest_at S T₁ d₁ hk hq
        have a2 := dest_at S T₂ d₂ (kk.symm.trans hk) hq
        rw [← a1, ← a2]
        exact congrFun eD _
  have de : d₁ = d₂ := funext fun j => dd j.val j rfl
  subst de
  refine Prod.ext ?_ rfl
  funext c
  by_cases h : ∃ j, S.k d₁ j = some c.1
  · obtain ⟨j, e⟩ := h
    have t1 := tape_at S T₁ d₁ e c.2
    have t2 := tape_at S T₂ d₁ e c.2
    change T₁ c = T₂ c
    rw [← t1, ← t2]
    exact congrFun eT j
  · have a1 : dest S T₁ d₁ c = T₁ c := by rw [dest, dif_neg h]
    have a2 : dest S T₂ d₁ c = T₂ c := by rw [dest, dif_neg h]
    change T₁ c = T₂ c
    rw [← a1, ← a2]
    exact congrFun eD c

theorem exchange_bijective [Fintype A] : Function.Bijective (exchange S) :=
  Finite.injective_iff_bijective.mp (exchange_injective S)

/-- (5)–(6): summing any function over the destination and its tape is summing over the
original table and tape. -/
theorem sum_transfer [Fintype A] {M : Type} [AddCommMonoid M] (F : (Cells N → A) × (Fin n → A) → M) :
    (∑ z, F (exchange S z)) = ∑ z, F z :=
  Fintype.sum_bijective (exchange S) (exchange_bijective S) _ F (fun _ => rfl)

/-- On the free set the full destination is `dest`. -/
theorem destFull_restrict (T : Q → A) (d : Fin n → A) (c : Cells N) :
    destFull S T d c.1 = dest S (fun c => T c.1) d c := by
  unfold destFull dest
  rfl

#print axioms exchange_bijective
#print axioms sum_transfer
#print axioms dest_fresh
end
end Alias29.U2752.Coupled
-- Paired import measurement W22.I15.
