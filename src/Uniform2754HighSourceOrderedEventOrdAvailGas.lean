import Uniform2754HighSourceOrderedEventOrdAvail
/-!
Kid-gas counting form of the availability lemma (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names (`av*`).
Imports `OrdAvail` (`avail_card`).

* `av_powerset_sum` : `∑ A ∈ Y.powerset, x ^ A.card = (1 + x) ^ Y.card`.
* `av_powerset_sum_le` : for `0 ≤ x` and `Y.card ≤ m` the sum is `≤ (1 + x) ^ m`.
* `av_kid_gas_le` : the kid gas over a slice `T` made of `R` runs and a set `U` of unpaired sites, with at most one root,
  is `≤ (1 + x) ^ (L + R + 2 * U.card + 2)` with `L = ∑ r < R, 2 * l r`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem av_powerset_sum (x : ℚ) (Y : Finset Site) :
    ∑ A ∈ Y.powerset, x ^ A.card = (1 + x) ^ Y.card := by
  have h := Finset.prod_one_add (s := Y) (f := fun _ : Site => x)
  simp only [Finset.prod_const] at h
  exact h.symm

theorem av_pow_mono {x : ℚ} (hx : 0 ≤ x) {n m : ℕ} (h : n ≤ m) : (1 + x) ^ n ≤ (1 + x) ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : 1 ≤ (1 + x) ^ d := one_le_pow₀ (by linarith)
  have h2 : 0 ≤ (1 + x) ^ n := pow_nonneg (by linarith) _
  calc (1 + x) ^ n = (1 + x) ^ n * 1 := (mul_one _).symm
    _ ≤ (1 + x) ^ n * (1 + x) ^ d := mul_le_mul_of_nonneg_left h1 h2
    _ = (1 + x) ^ (n + d) := (pow_add _ _ _).symm

theorem av_powerset_sum_le {x : ℚ} (hx : 0 ≤ x) (Y : Finset Site) {m : ℕ} (hm : Y.card ≤ m) :
    ∑ A ∈ Y.powerset, x ^ A.card ≤ (1 + x) ^ m := by
  rw [av_powerset_sum]
  exact av_pow_mono hx hm

theorem av_kid_gas_le {x : ℚ} (hx : 0 ≤ x) (R : ℕ) (xs : ℕ → Site) (l : ℕ → ℕ) (U roots T : Finset Site)
    (hroots : roots.card ≤ 1)
    (hT : T ⊆ U ∪ (Finset.range R).biUnion (fun r => avIvl (xs r) (l r) ∪ avIvl (sh (xs r)) (l r))) :
    ∑ A ∈ (kids (T ∪ roots)).powerset, x ^ A.card ≤
      (1 + x) ^ ((∑ r ∈ Finset.range R, 2 * l r) + R + 2 * U.card + 2) :=
  av_powerset_sum_le hx _ (avail_card R xs l U roots T hroots hT)

end

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
