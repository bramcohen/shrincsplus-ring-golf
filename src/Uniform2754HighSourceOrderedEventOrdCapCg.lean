import Uniform2754HighSourceOrderedEventSpecialCg
/-!
The compounded root factor bound with the cap 21/20 instead of 15/13 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`Cg_le_of_prod_cap` : for root factors `GamN s >= D^4` with `20 * prod_(s < 46) GamN s <= 21 * (D^4)^46`, the compounded factor
`Cg (fun s => GamN s / D^4) n 0` is at most `21/20` for every `n <= 46`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem Cg_le_of_prod_cap {D : ℕ} (hD : 0 < D) {GamN : ℕ → ℕ} (hG1 : ∀ s, D ^ 4 ≤ GamN s)
    (hprod : 20 * (∏ s ∈ Finset.range 46, GamN s) ≤ 21 * (D ^ 4) ^ 46) {n : ℕ} (hn : n ≤ 46) :
    Cg (fun s => (GamN s : ℚ) / (D : ℚ) ^ 4) n 0 ≤ 21 / 20 := by
  set Γ : ℕ → ℚ := fun s => (GamN s : ℚ) / (D : ℚ) ^ 4 with hΓ
  have hD4 : (0 : ℚ) < (D : ℚ) ^ 4 := by positivity
  have hΓ1 : ∀ s, 1 ≤ Γ s := by
    intro s
    rw [hΓ]
    show 1 ≤ (GamN s : ℚ) / (D : ℚ) ^ 4
    rw [le_div_iff₀ hD4, one_mul]
    exact_mod_cast hG1 s
  have h46le := Cg_le_of_le Γ hΓ1 hn
  rw [Cg_eq_prod Γ 46 0] at h46le
  have hq46 : ∏ s ∈ Finset.range 46, Γ (0 + s) =
      ((∏ s ∈ Finset.range 46, GamN s : ℕ) : ℚ) / (((D ^ 4) ^ 46 : ℕ) : ℚ) := by
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    simp only [zero_add, hΓ]
  have hcast : (20 : ℚ) * ((∏ s ∈ Finset.range 46, GamN s : ℕ) : ℚ) ≤
      21 * (((D ^ 4) ^ 46 : ℕ) : ℚ) := by exact_mod_cast hprod
  have hpos : (0 : ℚ) < (((D ^ 4) ^ 46 : ℕ) : ℚ) := by positivity
  have hp : ∏ s ∈ Finset.range 46, Γ (0 + s) ≤ 21 / 20 := by
    rw [hq46, div_le_div_iff₀ hpos (by norm_num)]
    linarith
  exact le_trans h46le hp

#print axioms Cg_le_of_prod_cap
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
