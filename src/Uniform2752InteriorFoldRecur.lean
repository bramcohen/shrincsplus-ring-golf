import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Statement and proofs; built by the lead before landing.

InteriorFold plan §4 (docs/reduction/Uniform2754WorkerThreeInteriorFoldPlan.md), the soundness of the
block recurrence, stated over an arbitrary finite state type `σ` (centers, flags, suffix choices,
grouped indices) with layer weights `w L s x ≥ 0`, marks `m L s x` and a terminal vector `t`.

* `V`, `E`: the recurrence. `V` sums all suffixes; `E` the suffixes with a marked transition. A
  transition of weight `w` with suffix `(v, a)` contributes `(w v, w v)` when marked and
  `(w v, w a)` otherwise; at the end `(t, 0)`.
* `pathSum`, `markSum`: the exact sums over explicit paths `Fin r → σ` (`pathW` the product of the
  weights, `marked` some marked transition). `V_eq_path`, `E_eq_mark`: the recurrence equals the
  path sums, by splitting on a mark at the first transition or in the remaining suffix.
* `upper`: integer upper vectors that satisfy the local checks backwards bound `V` and `E` at every
  layer (nonnegativity propagates the bounds through both components).
* `entry_bound`: at entry, `∑ init(s) · markSum ≤ ∑ init(s) · Ê₀(s)` for a nonnegative initial
  vector (the plan's `X`, with `init(c) = binom(q,c)(u-1)^(q-c)` at `f = 0`).
* `admit_unique`: for limits with increasing allowed sets, a path of at least one transition that is
  allowed at the last limit is admitted at exactly one limit `i` (all transitions allowed at `i`,
  some transition marked at `i`: `i = 0`, or not allowed at `i - 1`).
* `grouped_check`: the grouped-count change of variables. Checks on grouped vectors `Ŵ` with the
  transition weights multiplied by `s_{L+1}(x)/s_L(s)` give the check for `s_L(s) · Ŵ (g s)`.
* `quot_check`: `x ≤ d · z` with `d > 0` gives `x / d ≤ z` (upper quotients).

No hypotheses beyond those displayed. -/
namespace InteriorFoldRecur
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {σ : Type} [Fintype σ]

/-- All suffixes from layer `b`, `r` transitions. -/
def V (w : ℕ → σ → σ → ℚ) (t : σ → ℚ) : ℕ → ℕ → σ → ℚ
  | _, 0, s => t s
  | b, r+1, s => ∑ x, w b s x * V w t (b+1) r x

/-- The suffixes with a marked transition. -/
def E (w : ℕ → σ → σ → ℚ) (m : ℕ → σ → σ → Prop) (t : σ → ℚ) : ℕ → ℕ → σ → ℚ
  | _, 0, _ => 0
  | b, r+1, s => ∑ x, w b s x * (if m b s x then V w t (b+1) r x else E w m t (b+1) r x)

/-- The vertices of a path from `s`. -/
def vert (s : σ) {r : ℕ} (p : Fin r → σ) : Fin (r+1) → σ := Fin.cons s p

/-- The weight of a path. -/
def pathW (w : ℕ → σ → σ → ℚ) (b : ℕ) (s : σ) {r : ℕ} (p : Fin r → σ) : ℚ :=
  ∏ i : Fin r, w (b + i.val) (vert s p i.castSucc) (p i)

/-- A path has a marked transition. -/
def marked (m : ℕ → σ → σ → Prop) (b : ℕ) (s : σ) {r : ℕ} (p : Fin r → σ) : Prop :=
  ∃ i : Fin r, m (b + i.val) (vert s p i.castSucc) (p i)

/-- The exact sum over paths. -/
def pathSum (w : ℕ → σ → σ → ℚ) (t : σ → ℚ) (b r : ℕ) (s : σ) : ℚ :=
  ∑ p : Fin r → σ, pathW w b s p * t (vert s p (Fin.last r))

/-- The exact sum over marked paths. -/
def markSum (w : ℕ → σ → σ → ℚ) (m : ℕ → σ → σ → Prop) (t : σ → ℚ) (b r : ℕ) (s : σ) : ℚ :=
  ∑ p : Fin r → σ, pathW w b s p * t (vert s p (Fin.last r)) * (if marked m b s p then 1 else 0)

theorem vert_last (s x : σ) {r : ℕ} (p : Fin r → σ) :
    vert s (Fin.cons x p : Fin (r+1) → σ) (Fin.last (r+1)) = vert x p (Fin.last r) := by
  unfold vert
  rw [← Fin.succ_last, Fin.cons_succ]

theorem vert_step (s x : σ) {r : ℕ} (p : Fin r → σ) (i : Fin r) :
    vert s (Fin.cons x p : Fin (r+1) → σ) i.succ.castSucc = vert x p i.castSucc := by
  unfold vert
  rw [← Fin.succ_castSucc, Fin.cons_succ]

theorem pathW_cons (w : ℕ → σ → σ → ℚ) (b : ℕ) (s x : σ) {r : ℕ} (p : Fin r → σ) :
    pathW w b s (Fin.cons x p : Fin (r+1) → σ) = w b s x * pathW w (b+1) x p := by
  unfold pathW
  rw [Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) (by simp [vert]) (prod_congr rfl fun i _ => ?_)
  rw [vert_step, Fin.cons_succ, Fin.val_succ, show b + (i.val + 1) = b + 1 + i.val by omega]

theorem marked_cons (m : ℕ → σ → σ → Prop) (b : ℕ) (s x : σ) {r : ℕ} (p : Fin r → σ) :
    marked m b s (Fin.cons x p : Fin (r+1) → σ) ↔ m b s x ∨ marked m (b+1) x p := by
  unfold marked
  rw [Fin.exists_fin_succ]
  apply or_congr
  · simp [vert]
  · refine exists_congr fun i => ?_
    rw [vert_step, Fin.cons_succ, Fin.val_succ, show b + (i.val + 1) = b + 1 + i.val by omega]

theorem sum_cons {r : ℕ} (f : (Fin (r+1) → σ) → ℚ) :
    ∑ p : Fin (r+1) → σ, f p = ∑ x : σ, ∑ p : Fin r → σ, f (Fin.cons x p) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => σ) _ _ (fun _ => rfl)).symm

/-- The recurrence `V` is the exact path sum. -/
theorem V_eq_path (w : ℕ → σ → σ → ℚ) (t : σ → ℚ) :
    ∀ (r b : ℕ) (s : σ), V w t b r s = pathSum w t b r s := by
  intro r
  induction r with
  | zero =>
    intro b s
    unfold pathSum pathW
    simp [V, vert]
  | succ r ih =>
    intro b s
    unfold pathSum
    rw [sum_cons, V]
    refine sum_congr rfl fun x _ => ?_
    rw [ih, pathSum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [pathW_cons, vert_last]
    ring

/-- The recurrence `E` is the exact sum over marked paths. -/
theorem E_eq_mark (w : ℕ → σ → σ → ℚ) (m : ℕ → σ → σ → Prop) (t : σ → ℚ) :
    ∀ (r b : ℕ) (s : σ), E w m t b r s = markSum w m t b r s := by
  intro r
  induction r with
  | zero =>
    intro b s
    unfold markSum marked
    simp [E]
  | succ r ih =>
    intro b s
    unfold markSum
    rw [sum_cons, E]
    refine sum_congr rfl fun x _ => ?_
    by_cases hm : m b s x
    · rw [if_pos hm, V_eq_path, pathSum, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [pathW_cons, vert_last, if_pos ((marked_cons m b s x p).mpr (Or.inl hm))]
      ring
    · rw [if_neg hm, ih, markSum, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [pathW_cons, vert_last]
      by_cases hp : marked m (b+1) x p
      · rw [if_pos hp, if_pos ((marked_cons m b s x p).mpr (Or.inr hp))]
        ring
      · rw [if_neg hp, if_neg (fun h => ((marked_cons m b s x p).mp h).elim hm hp)]
        ring

/-- Upper vectors satisfying the local checks bound `V` and `E`. -/
theorem upper (w : ℕ → σ → σ → ℚ) (m : ℕ → σ → σ → Prop) (t : σ → ℚ) (n : ℕ)
    (Vh Eh : ℕ → σ → ℚ) (hw : ∀ L s x, L < n → 0 ≤ w L s x)
    (ht : ∀ s, t s ≤ Vh n s) (hz : ∀ s, 0 ≤ Eh n s)
    (hV : ∀ L, L < n → ∀ s, ∑ x, w L s x * Vh (L+1) x ≤ Vh L s)
    (hE : ∀ L, L < n → ∀ s,
      ∑ x, w L s x * (if m L s x then Vh (L+1) x else Eh (L+1) x) ≤ Eh L s) :
    ∀ (r b : ℕ), b + r = n → ∀ s, V w t b r s ≤ Vh b s ∧ E w m t b r s ≤ Eh b s := by
  intro r
  induction r with
  | zero =>
    intro b hb s
    simp only [add_zero] at hb
    subst hb
    exact ⟨ht s, hz s⟩
  | succ r ih =>
    intro b hb s
    have hb1 : b < n := by omega
    have IH := ih (b+1) (by omega)
    constructor
    · rw [V]
      refine le_trans (sum_le_sum fun x _ => ?_) (hV b hb1 s)
      exact mul_le_mul_of_nonneg_left (IH x).1 (hw b s x hb1)
    · rw [E]
      refine le_trans (sum_le_sum fun x _ => ?_) (hE b hb1 s)
      refine mul_le_mul_of_nonneg_left ?_ (hw b s x hb1)
      split_ifs
      · exact (IH x).1
      · exact (IH x).2

/-- At entry: the marked paths of `n` blocks, weighted by a nonnegative initial vector, are
bounded by the entry vector of checked upper vectors. -/
theorem entry_bound (w : ℕ → σ → σ → ℚ) (m : ℕ → σ → σ → Prop) (t : σ → ℚ) (n : ℕ)
    (Vh Eh : ℕ → σ → ℚ) (hw : ∀ L s x, L < n → 0 ≤ w L s x)
    (ht : ∀ s, t s ≤ Vh n s) (hz : ∀ s, 0 ≤ Eh n s)
    (hV : ∀ L, L < n → ∀ s, ∑ x, w L s x * Vh (L+1) x ≤ Vh L s)
    (hE : ∀ L, L < n → ∀ s,
      ∑ x, w L s x * (if m L s x then Vh (L+1) x else Eh (L+1) x) ≤ Eh L s)
    (init : σ → ℚ) (hi : ∀ s, 0 ≤ init s) :
    ∑ s, init s * markSum w m t 0 n s ≤ ∑ s, init s * Eh 0 s := by
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hi s)
  rw [← E_eq_mark]
  exact (upper w m t n Vh Eh hw ht hz hV hE n 0 (by omega) s).2

/-- The marked paths at each limit, with exits checked at the current limit. -/
def markAt {T : Type} (A : ℕ → T → Prop) (i : ℕ) (x : T) : Prop := i = 0 ∨ ¬ A (i - 1) x

/-- Each path allowed at the last limit is admitted at exactly one limit. -/
theorem admit_unique {T : Type} (A : ℕ → T → Prop) (mono : ∀ i x, A i x → A (i+1) x)
    (N : ℕ) {r : ℕ} (hr : 0 < r) (τ : Fin r → T) (hN : ∀ j, A N (τ j)) :
    ∃ i, i ≤ N ∧ (∀ j, A i (τ j)) ∧ (∃ j, markAt A i (τ j)) ∧
      ∀ i', i' ≤ N → (∀ j, A i' (τ j)) → (∃ j, markAt A i' (τ j)) → i' = i := by
  have mono' : ∀ i i' x, i ≤ i' → A i x → A i' x := by
    intro i i' x h hx
    induction h with
    | refl => exact hx
    | step _ ih => exact mono _ _ ih
  have ex : ∃ i, ∀ j, A i (τ j) := ⟨N, hN⟩
  refine ⟨Nat.find ex, Nat.find_le hN, Nat.find_spec ex, ?_, ?_⟩
  · by_cases h0 : Nat.find ex = 0
    · exact ⟨⟨0, hr⟩, Or.inl h0⟩
    · have hlt : Nat.find ex - 1 < Nat.find ex := by omega
      have hn := Nat.find_min ex hlt
      push Not at hn
      obtain ⟨j, hj⟩ := hn
      exact ⟨j, Or.inr hj⟩
  · intro i' _ hall hmark
    have h1 : Nat.find ex ≤ i' := Nat.find_min' ex hall
    rcases Nat.eq_or_lt_of_le h1 with e | lt
    · exact e.symm
    · obtain ⟨j, hj⟩ := hmark
      rcases hj with z | na
      · omega
      · exact absurd (mono' _ _ _ (by omega) (Nat.find_spec ex j)) na

/-- The grouped-count change of variables. -/
theorem grouped_check {τ : Type} (w : ℕ → σ → σ → ℚ) (g : ℕ → σ → τ) (sc : ℕ → σ → ℚ)
    (hsc : ∀ L s, 0 < sc L s) (Wh : ℕ → τ → ℚ) (L : ℕ) (s : σ)
    (h : ∑ x, (w L s x * (sc (L+1) x / sc L s)) * Wh (L+1) (g (L+1) x) ≤ Wh L (g L s)) :
    ∑ x, w L s x * (sc (L+1) x * Wh (L+1) (g (L+1) x)) ≤ sc L s * Wh L (g L s) := by
  have hs := hsc L s
  have e : ∑ x, w L s x * (sc (L+1) x * Wh (L+1) (g (L+1) x)) =
      sc L s * ∑ x, (w L s x * (sc (L+1) x / sc L s)) * Wh (L+1) (g (L+1) x) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [show sc L s * (w L s x * (sc (L+1) x / sc L s) * Wh (L+1) (g (L+1) x)) =
        w L s x * (sc (L+1) x * Wh (L+1) (g (L+1) x)) * (sc L s / sc L s) by ring,
      div_self hs.ne', mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_left h hs.le

/-- An upper quotient: `x ≤ d · z` with `d > 0` gives `x / d ≤ z`. -/
theorem quot_check {x d z : ℕ} (hd : 0 < d) (h : x ≤ d * z) : (x : ℚ) / d ≤ z := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  have : (x : ℚ) ≤ d * z := by exact_mod_cast h
  linarith

#print axioms V_eq_path
#print axioms E_eq_mark
#print axioms upper
#print axioms entry_bound
#print axioms admit_unique
#print axioms grouped_check
#print axioms quot_check

end
end InteriorFoldRecur
