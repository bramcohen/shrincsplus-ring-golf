import Mathlib

/-!
# Label matching: the backwards bound over feasible prefixes

Interior §4, *Which labels can be subtracted* (`docs/reduction/Uniform2754WorkerThreeInterior.md`),
for InteriorFold plan §3, *Label matching*, stated generically: any finite label type `Λ` with
`q = |Λ| > 0` labels, nonnegative rationals.

An assignment of `n` objects in list order is `ℓ : Fin n → Λ`.  The weight of choosing `λ` at
position `k` may depend on the whole prefix `p : Fin k → Λ` (`w k p λ`), so it covers last
records, run bits and matched heads, whose source fixes the label.  `chain w n ℓ` is the product
along the list and `total w n` the sum over all assignments.

* `chain_bound`: if for every position `k` and every *feasible* prefix `p` (`chain w k p ≠ 0`) the
  next choice sums to at most `c k`, then `total w n ≤ ∏_{k<n} c k`.  The bound on the suffix is
  uniform over the feasible choices.  `total_succ` is the backwards step.
* `nonhead_bound`: at a nonhead each label contributes at most `L/q`.  If a set `E` of at least `d`
  labels is unavailable (`f = 0` on `E`) and `L ≥ q`, the sum over labels is at most `(L − d)₊`
  (`(q − d) L / q ≤ L − d`).  The positive part covers deductions beyond the number of labels.
* `deduct_basic`: the deduction comes out of the basic part, so for `d ≤ L` and `L + A ≤ P` the
  deducted basic part plus the separate allowances `A` is at most `(P − d)₊`.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {Λ : Type} [Fintype Λ]

/-- The first `k` entries of an assignment. -/
def pre {n : ℕ} (ℓ : Fin n → Λ) (k : ℕ) (hk : k ≤ n) : Fin k → Λ :=
  fun i => ℓ ⟨i.1, lt_of_lt_of_le i.2 hk⟩

/-- The product of the weights along the list. -/
def chain (w : (k : ℕ) → (Fin k → Λ) → Λ → ℚ) (n : ℕ) (ℓ : Fin n → Λ) : ℚ :=
  ∏ k : Fin n, w k.1 (pre ℓ k.1 k.2.le) (ℓ k)

/-- The sum over all assignments. -/
def total (w : (k : ℕ) → (Fin k → Λ) → Λ → ℚ) (n : ℕ) : ℚ := ∑ ℓ : Fin n → Λ, chain w n ℓ

theorem pre_snoc {n : ℕ} (ℓ : Fin n → Λ) (x : Λ) (k : ℕ) (hk : k ≤ n) :
    pre (Fin.snoc ℓ x : Fin (n+1) → Λ) k (hk.trans n.le_succ) = pre ℓ k hk := by
  funext i
  have hi : i.1 < n := lt_of_lt_of_le i.2 hk
  simp only [pre, Fin.snoc, dif_pos hi, cast_eq]
  rfl

theorem pre_self {n : ℕ} (ℓ : Fin n → Λ) : pre ℓ n le_rfl = ℓ := by
  funext i; rfl

theorem chain_snoc (w : (k : ℕ) → (Fin k → Λ) → Λ → ℚ) {n : ℕ} (ℓ : Fin n → Λ) (x : Λ) :
    chain w (n+1) (Fin.snoc ℓ x) = chain w n ℓ * w n ℓ x := by
  unfold chain
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine prod_congr rfl fun k _ => ?_
    show w k.1 (pre (Fin.snoc ℓ x : Fin (n+1) → Λ) k.1 (k.2.le.trans n.le_succ))
      ((Fin.snoc ℓ x : Fin (n+1) → Λ) (Fin.castSucc k)) = w k.1 (pre ℓ k.1 k.2.le) (ℓ k)
    rw [pre_snoc ℓ x k.1 k.2.le, Fin.snoc_castSucc]
  · have e : pre (Fin.snoc ℓ x : Fin (n+1) → Λ) (Fin.last n).1 (Fin.last n).2.le = ℓ := by
      rw [← pre_self ℓ]
      exact pre_snoc ℓ x n le_rfl
    rw [e, Fin.snoc_last]
    rfl

/-- The backwards step: the last choice is summed first. -/
theorem total_succ (w : (k : ℕ) → (Fin k → Λ) → Λ → ℚ) (n : ℕ) :
    total w (n+1) = ∑ ℓ : Fin n → Λ, chain w n ℓ * ∑ x, w n ℓ x := by
  unfold total
  let e : (Fin n → Λ) × Λ ≃ (Fin (n+1) → Λ) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun ℓ => (Fin.init ℓ, ℓ (Fin.last n))
      left_inv := fun p => by simp
      right_inv := fun ℓ => by simp }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => chain_snoc w ℓ x

/-- **The backwards bound**, uniform over feasible prefixes. -/
theorem chain_bound (w : (k : ℕ) → (Fin k → Λ) → Λ → ℚ) (c : ℕ → ℚ)
    (w0 : ∀ k p x, 0 ≤ w k p x) (c0 : ∀ k, 0 ≤ c k)
    (hw : ∀ k (p : Fin k → Λ), chain w k p ≠ 0 → ∑ x, w k p x ≤ c k) :
    ∀ n, total w n ≤ ∏ k ∈ range n, c k := by
  have ch0 : ∀ n (ℓ : Fin n → Λ), 0 ≤ chain w n ℓ := fun n ℓ => prod_nonneg fun k _ => w0 _ _ _
  intro n
  induction n with
  | zero => simp [total, chain]
  | succ n ih =>
    rw [total_succ, prod_range_succ]
    calc ∑ ℓ : Fin n → Λ, chain w n ℓ * ∑ x, w n ℓ x ≤ ∑ ℓ : Fin n → Λ, chain w n ℓ * c n := by
          refine sum_le_sum fun ℓ _ => ?_
          by_cases z : chain w n ℓ = 0
          · rw [z, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hw n ℓ z) (ch0 n ℓ)
      _ = total w n * c n := by rw [total, sum_mul]
      _ ≤ (∏ k ∈ range n, c k) * c n := mul_le_mul_of_nonneg_right ih (c0 n)

/-- **A nonhead.**  `d` unavailable labels take `d` off the basic part. -/
theorem nonhead_bound (f : Λ → ℚ) (E : Finset Λ) {L : ℚ} {d : ℕ} (q0 : 0 < Fintype.card Λ)
    (hL : (Fintype.card Λ : ℚ) ≤ L) (hE : d ≤ E.card) (f0 : ∀ x, 0 ≤ f x)
    (fL : ∀ x, f x ≤ L / Fintype.card Λ) (fE : ∀ x ∈ E, f x = 0) :
    ∑ x, f x ≤ max (L - d) 0 := by
  set q : ℚ := ((Fintype.card Λ : ℕ) : ℚ) with hq
  have qpos : (0 : ℚ) < q := by rw [hq]; exact_mod_cast q0
  have split : ∑ x, f x = ∑ x ∈ univ \ E, f x := by
    rw [← sum_sdiff (subset_univ E)]
    rw [sum_eq_zero fun x hx => fE x hx, add_zero]
  have cnt : ∑ x ∈ univ \ E, f x ≤ ((univ \ E).card : ℚ) * (L / q) := by
    have := sum_le_sum fun x (_ : x ∈ univ \ E) => fL x
    rwa [sum_const, nsmul_eq_mul] at this
  have card : ((univ \ E).card : ℚ) = q - E.card := by
    rw [card_univ_diff, Nat.cast_sub (card_le_univ E)]
  have Eq : (E.card : ℚ) ≤ q := by rw [hq]; exact_mod_cast card_le_univ E
  have dE : (d : ℚ) ≤ E.card := by exact_mod_cast hE
  rw [split]
  refine cnt.trans ?_
  rw [card]
  have L0 : 0 ≤ L := le_trans qpos.le hL
  -- (q − |E|) L / q ≤ L − |E| ≤ L − d
  have k : (q - E.card) * (L / q) ≤ L - E.card := by
    rw [show (q - E.card) * (L / q) = L - E.card * (L / q) by field_simp]
    have : (E.card : ℚ) ≤ E.card * (L / q) := by
      have one : 1 ≤ L / q := by rw [le_div_iff₀ qpos]; linarith
      nlinarith [Nat.cast_nonneg (α := ℚ) E.card]
    linarith
  exact le_trans k (le_trans (by linarith) (le_max_left _ _))

/-- The deduction is taken from the basic part, the allowances added separately. -/
theorem deduct_basic {L A P d : ℚ} (dL : d ≤ L) (hP : L + A ≤ P) :
    max (L - d) 0 + A ≤ max (P - d) 0 := by
  rw [max_eq_left (by linarith : (0:ℚ) ≤ L - d)]
  exact le_trans (by linarith) (le_max_left _ _)

#print axioms total_succ
#print axioms chain_bound
#print axioms nonhead_bound
#print axioms deduct_basic
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels
