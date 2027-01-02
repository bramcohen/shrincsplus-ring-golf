import Uniform2752SpillTail
import Uniform2752SpillRows

/-!
# The spill in LargeCut's `he` row

Large §1 (`docs/reduction/Uniform2754WorkerThreeLarge.md`) bounds the First row of
`large_rows` (Uniform2752LargeCut) by `Pr[¬A] + Σ_{j<26} Pr[E_j ∩ A]`, with `Pr[¬A]` paid by
First §8's spill. This module wires `_root_.Uniform2752.Spill.spill` (Uniform2752SpillTail) and `spill_live`
(Uniform2752SpillRows) into that row.

* `avg_pi`: the uniform average over `Bucket q = Fin q → Ticket` is the i.i.d. product weight
  of `_root_.Uniform2752.Spill.piWt` with `w = 1/|Ticket|`.
* `notA_spill`: for one row, with the target ticket `r` fixed, if `¬A` lies in the union of
  First §8's count events and each label's bad sets have at most `|Ticket|·p` tickets
  (`p = 1/u, 1/(16u), 1/2048, 1/1024`), then `prob q (¬A) ≤ spillS u q`. The bad sets may
  depend on `r`, as in the note ("at fixed target").
* `he_of_spill`: if every First row satisfies `prob (¬A) ≤ spillS`, the `he` hypothesis of
  `large_rows` holds at `s₂ = 303597 + s`, where `s` bounds the weighted `Σ_{j<26} Pr[E_j ∩ A]`.
* `he_of_counts`: the two combined, so `he` takes First §8's marginals and the cover of `¬A`
  in place of a bound on `Pr[¬A]`.

Named hypotheses: the marginal counts `h₁ … h₄` (First §8's interval bounds), the cover of
`¬A` by the count events (§8's truncation limits), and the remaining sum `rest`
(First Lemma 11 on `A`). Joint satisfiability: take `A` to be always true. Then the cover is
vacuous, the bad sets may be empty (so `h₁ … h₄` hold), and `rest` holds with `s` equal to its
left side.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

/-- The uniform average over buckets is the i.i.d. product weight. -/
theorem avg_pi {q : ℕ} (f : Bucket q → ℚ) :
    avg f = ∑ a : Fin q → Ticket,
      _root_.Uniform2752.Spill.piWt (fun _ : Ticket => 1 / (Fintype.card Ticket : ℚ)) a * f a := by
  unfold avg _root_.Uniform2752.Spill.piWt
  rw [sum_div]
  apply sum_congr rfl
  intro a _
  rw [prod_const, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
  push_cast
  ring

theorem avg_swap {q : ℕ} (f : Bucket q → Ticket → ℚ) :
    avg (fun a : Bucket q => avg (fun r : Ticket => f a r)) =
      avg (fun r : Ticket => avg (fun a : Bucket q => f a r)) := by
  unfold avg
  rw [← sum_div, ← sum_div, sum_comm]
  ring

theorem avg_le_const {A : Type} [Fintype A] [Nonempty A] (f : A → ℚ) (c : ℚ)
    (h : ∀ a, f a ≤ c) : avg f ≤ c := by
  unfold avg
  have hc : (0:ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  calc ∑ a, f a ≤ ∑ _a : A, c := sum_le_sum (fun a _ => h a)
    _ = c * Fintype.card A := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- One First row: the spill bounds `Pr[¬A]`, given the marginals and the cover. -/
theorem notA_spill (u q : ℕ) (A : Bucket q → Ticket → Prop)
    (B₁ B₂ : Ticket → Fin q → Finset Ticket)
    (B₃ : Ticket → Fin 10 → Fin q → Finset Ticket) (B₄ : Ticket → Fin 11 → Fin q → Finset Ticket)
    (h₁ : ∀ r l, ((B₁ r l).card : ℚ) ≤ Fintype.card Ticket * (1 / u))
    (h₂ : ∀ r l, ((B₂ r l).card : ℚ) ≤ Fintype.card Ticket * (1 / (16 * u)))
    (h₃ : ∀ r b l, ((B₃ r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 2048))
    (h₄ : ∀ r b l, ((B₄ r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 1024))
    (cover : ∀ a r, ¬ A a r → 34 ≤ (_root_.Uniform2752.Spill.hits (B₁ r) a).card ∨ 19 ≤ (_root_.Uniform2752.Spill.hits (B₂ r) a).card ∨
      (∃ b, 13 ≤ (_root_.Uniform2752.Spill.hits (B₃ r b) a).card) ∨ ∃ b, 15 ≤ (_root_.Uniform2752.Spill.hits (B₄ r b) a).card) :
    prob q (fun a r => ¬ A a r) ≤ spillS u q := by
  have cpos : (0:ℚ) < Fintype.card Ticket := by exact_mod_cast Fintype.card_pos
  set w : Ticket → ℚ := fun _ => 1 / (Fintype.card Ticket : ℚ) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun _ => by positivity
  have hw1 : ∑ i, w i = 1 := by
    rw [hw, sum_const, card_univ, nsmul_eq_mul]; field_simp
  have mass : ∀ (S : Finset Ticket) (p : ℚ), (S.card : ℚ) ≤ Fintype.card Ticket * p →
      ∑ i ∈ S, w i ≤ p := by
    intro S p h
    rw [hw, sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ cpos]
    linarith
  unfold prob
  rw [avg_swap]
  apply avg_le_const
  intro r
  rw [avg_pi]
  have key := _root_.Uniform2752.Spill.spill w hw0 hw1 (fun a => ¬ A a r) (B₁ r) (B₂ r) (B₃ r) (B₄ r)
    (m₁ := 34) (m₂ := 19) (m₃ := 13) (m₄ := 15)
    (fun l => mass _ _ (h₁ r l)) (fun l => mass _ _ (h₂ r l))
    (fun b l => mass _ _ (h₃ r b l)) (fun b l => mass _ _ (h₄ r b l)) (fun a hb => cover a r hb)
  have e : ∀ a : Fin q → Ticket, Masks.ind (¬ A a r) = _root_.Uniform2752.Spill.ind (¬ A a r) := by
    intro a; unfold Masks.ind _root_.Uniform2752.Spill.ind; split_ifs <;> rfl
  simp_rw [e]
  refine key.trans (le_of_eq ?_)
  unfold spillS
  push_cast
  ring

/-- The `he` row of `large_rows` from the per-row spill and the remaining sum. -/
theorem he_of_spill (A : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop) {s : ℚ}
    (hA : ∀ (k : Fin 3) (i : ℕ), live k i ∧ i + 1 < 46 →
      prob (i+1) (fun a r => ¬ A k (i+1) a r) ≤ spillS (16 * 2^k.val) (i+1))
    (rest : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) *
        ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r) else 0) ≤ s) :
    ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) * (prob (i+1) (fun a r => ¬ A k (i+1) a r) +
        ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)) else 0)
      ≤ 303597 + s := by
  refine le_trans ?_ (add_le_add spill_live rest)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs with h
  · have W : 0 ≤ 2^20 * 10^6 * weightW k (i+1) := by
      have := weightW_nonneg k (i+1); positivity
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (hA k i h) W) le_rfl
  · simp

/-- `he` from First §8's marginals and the cover of `¬A`, row by row. -/
theorem he_of_counts (A : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop) {s : ℚ}
    (B₁ B₂ : (k : Fin 3) → (n : ℕ) → Ticket → Fin n → Finset Ticket)
    (B₃ : (k : Fin 3) → (n : ℕ) → Ticket → Fin 10 → Fin n → Finset Ticket)
    (B₄ : (k : Fin 3) → (n : ℕ) → Ticket → Fin 11 → Fin n → Finset Ticket)
    (h₁ : ∀ k n r l, ((B₁ k n r l).card : ℚ) ≤ Fintype.card Ticket * (1 / ((16 * 2^k.val : ℕ) : ℚ)))
    (h₂ : ∀ k n r l, ((B₂ k n r l).card : ℚ) ≤
      Fintype.card Ticket * (1 / (16 * ((16 * 2^k.val : ℕ) : ℚ))))
    (h₃ : ∀ k n r b l, ((B₃ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 2048))
    (h₄ : ∀ k n r b l, ((B₄ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 1024))
    (cover : ∀ k n a r, ¬ A k n a r →
      34 ≤ (_root_.Uniform2752.Spill.hits (B₁ k n r) a).card ∨ 19 ≤ (_root_.Uniform2752.Spill.hits (B₂ k n r) a).card ∨
      (∃ b, 13 ≤ (_root_.Uniform2752.Spill.hits (B₃ k n r b) a).card) ∨ ∃ b, 15 ≤ (_root_.Uniform2752.Spill.hits (B₄ k n r b) a).card)
    (rest : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) *
        ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r) else 0) ≤ s) :
    ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) * (prob (i+1) (fun a r => ¬ A k (i+1) a r) +
        ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)) else 0)
      ≤ 303597 + s :=
  he_of_spill A (fun k i _ => notA_spill (16 * 2^k.val) (i+1) (A k (i+1))
    (B₁ k (i+1)) (B₂ k (i+1)) (B₃ k (i+1)) (B₄ k (i+1))
    (h₁ k (i+1)) (h₂ k (i+1)) (h₃ k (i+1)) (h₄ k (i+1)) (cover k (i+1))) rest

end
end Short2755.Primary.RootGame.Alias29.Reentry
