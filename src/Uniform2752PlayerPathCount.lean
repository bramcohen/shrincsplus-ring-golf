import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

/-! The player path, §2 of `docs/reduction/Uniform2754WorkerThreePlayerPath.md`: a count on
two key coordinates.

The two halves α, σ of the key are uniform on `Fin n` (for the route, `n = 2^128`), and they
are independent of the other sources `ω`.  At each `ω` the public list names candidates
`la ω` for α and `lh ω` for σ.  The second list is the **union** of the two σ families, so
they are never treated as independent samples.  A candidate at least `n` never matches.

* `pair_exact`: the number of pairs with a coordinate match is
  `n² − (n − |L|)(n − |H|)`, where `L`, `H` are the candidates below `n`.  Dividing by `n²`
  gives the paper's `f(|L|+|H|) − f²|L||H|`.
* `pair_count`: at most `(|la| + |lh|)·n`.  Repeats and candidates at least `n` only
  overcount.
* `mean_bound`: the joint mean over `Ω × Fin n × Fin n` is at most `(1/n)·E[J]`, with
  `J = |la| + |lh|`, as in (1).
* `mean_bound_128`: the case `n = 2^128`. -/

namespace Alias29.U2752.PlayerPath
open Finset
set_option autoImplicit false

/-- The candidates in a list that are coordinates in `Fin n`. -/
def hits (n : ℕ) (l : List ℕ) : Finset (Fin n) := univ.filter (fun a => a.val ∈ l)

theorem hits_card (n : ℕ) (l : List ℕ) : (hits n l).card ≤ l.length := by
  unfold hits
  calc (univ.filter (fun a : Fin n => a.val ∈ l)).card
      ≤ l.toFinset.card := by
        apply Finset.card_le_card_of_injOn (fun a : Fin n => a.val)
        · intro a ha
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha
          simpa using ha
        · intro a _ b _ e
          exact Fin.ext e
    _ ≤ l.length := List.toFinset_card_le l

/-- The pairs with at least one coordinate match. -/
def hitPairs (n : ℕ) (la lh : List ℕ) : Finset (Fin n × Fin n) :=
  univ.filter (fun p => p.1.val ∈ la ∨ p.2.val ∈ lh)

theorem hitPairs_compl (n : ℕ) (la lh : List ℕ) :
    univ \ hitPairs n la lh = (hits n la)ᶜ ×ˢ (hits n lh)ᶜ := by
  ext p
  simp [hitPairs, hits, not_or]

theorem pair_exact (n : ℕ) (la lh : List ℕ) :
    (hitPairs n la lh).card = n * n - (n - (hits n la).card) * (n - (hits n lh).card) := by
  have c := Finset.card_sdiff_add_card_eq_card (subset_univ (hitPairs n la lh))
  rw [hitPairs_compl, card_product, card_compl, card_compl, card_univ, Fintype.card_prod,
    Fintype.card_fin] at c
  omega

theorem pair_count (n : ℕ) (la lh : List ℕ) :
    (hitPairs n la lh).card ≤ (la.length + lh.length) * n := by
  have sub : hitPairs n la lh ⊆ hits n la ×ˢ univ ∪ univ ×ˢ hits n lh := by
    intro p hp
    simp only [hitPairs, mem_filter, mem_univ, true_and] at hp
    rcases hp with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨by simp [hits, h], mem_univ _⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_univ _, by simp [hits, h]⟩)
  calc (hitPairs n la lh).card
      ≤ (hits n la ×ˢ univ ∪ univ ×ˢ hits n lh).card := card_le_card sub
    _ ≤ (hits n la ×ˢ (univ : Finset (Fin n))).card +
          ((univ : Finset (Fin n)) ×ˢ hits n lh).card := card_union_le _ _
    _ = (hits n la).card * n + n * (hits n lh).card := by
        rw [card_product, card_product, card_univ, Fintype.card_fin]
    _ ≤ la.length * n + n * lh.length :=
        Nat.add_le_add (Nat.mul_le_mul_right n (hits_card n la))
          (Nat.mul_le_mul_left n (hits_card n lh))
    _ = (la.length + lh.length) * n := by ring

/-- (1) of the note, averaged over independent other sources: the probability of a
coordinate match is at most `1/n` times the mean list count. -/
theorem mean_bound {Ω : Type} [Fintype Ω] (n : ℕ) (hn : 0 < n) (la lh : Ω → List ℕ) :
    (∑ ω, ((hitPairs n (la ω) (lh ω)).card : ℚ)) / (Fintype.card Ω * (n * n)) ≤
      (1 / n) * ((∑ ω, (((la ω).length + (lh ω).length : ℕ) : ℚ)) / Fintype.card Ω) := by
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · rw [h0]; simp
  have hq : (0 : ℚ) < n := by exact_mod_cast hn
  have hΩ : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast hpos
  have each : ∀ ω, ((hitPairs n (la ω) (lh ω)).card : ℚ) ≤
      (((la ω).length + (lh ω).length : ℕ) : ℚ) * n := fun ω => by
    exact_mod_cast pair_count n (la ω) (lh ω)
  have sum := Finset.sum_le_sum (fun ω (_ : ω ∈ (univ : Finset Ω)) => each ω)
  rw [← Finset.sum_mul] at sum
  rw [div_le_iff₀ (by positivity)]
  calc (∑ ω, ((hitPairs n (la ω) (lh ω)).card : ℚ))
      ≤ (∑ ω, (((la ω).length + (lh ω).length : ℕ) : ℚ)) * n := sum
    _ = 1 / n * ((∑ ω, (((la ω).length + (lh ω).length : ℕ) : ℚ)) / Fintype.card Ω) *
          (Fintype.card Ω * (n * n)) := by
        field_simp

/-- The route's case: `f = 2^−128`. -/
theorem mean_bound_128 {Ω : Type} [Fintype Ω] (la lh : Ω → List ℕ) :
    (∑ ω, ((hitPairs (2^128) (la ω) (lh ω)).card : ℚ)) / (Fintype.card Ω * (2^128 * 2^128)) ≤
      (1 / 2^128) * ((∑ ω, (((la ω).length + (lh ω).length : ℕ) : ℚ)) / Fintype.card Ω) := by
  have := mean_bound (Ω := Ω) (2^128) (by positivity) la lh
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

#print axioms pair_exact
#print axioms pair_count
#print axioms mean_bound
#print axioms mean_bound_128
end Alias29.U2752.PlayerPath
-- Paired import measurement W22.I15.
