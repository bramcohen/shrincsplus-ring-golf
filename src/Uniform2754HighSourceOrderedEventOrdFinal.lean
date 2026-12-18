import Uniform2754HighSourceOrderedEventOrdRecProof
/-!
The final glue for one row (clyde-highdeep).  No `sorry`.  Additive.  Imports `...OrdRecProof`.

* `GC_le_13_10` : from the special block of `GC_le_Cg_add_wo_of_labelled` (site weights `Sg`,
  root factors `Γ`), `hCg : Cg Γ N 0 <= 15/13` and the one input
  `hwo : wo q r F roots a b N <= 3/10 - 2/13`, conclude `GC N 0 ∅ <= 13/10`.
  The labelled bound is `labelledBound_holds`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem GC_le_13_10 {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F)
    (roots : ℕ → Finset Site) {a b : ℕ → ℚ} (Sg : ℕ → Site → ℚ) (Γ : ℕ → ℚ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ t x, 0 ≤ Sg t x) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Γ t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ Sg t x)
    (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Sg t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c)) - 1 ≤ Sg t x)
    (N : ℕ) (hCg : Cg Γ N 0 ≤ 15 / 13)
    (hwo : wo q r F roots a b N ≤ 3 / 10 - 2 / 13) :
    GC q r F roots a b N 0 ∅ ≤ 13 / 10 := by
  have h := GC_le_Cg_add_wo_of_labelled hr roots Sg Γ ha hb hroot1 hS0 hΓ1 hGam hHit hEv hGen N
    (labelledBound_holds hr roots ha hb hroot1 N)
  linarith

#print axioms GC_le_13_10
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
