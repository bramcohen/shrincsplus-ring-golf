import Uniform2754HighSourceOrderedEventOrdRcEmpty
/-!
The `C_t` factor of the empty root charge (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

`Rcrec2_empty_le` : if `pp s * Sfix2 .. ∅ (s+1) c ≤ v s` for every kid `c` at every date `s` (`RatesOK` and nonnegative `a`, `b`), then
`Rcrec2 .. n t ∅ ≤ ∏ s ∈ range n, (1 + v (t+s)) ^ (2 * (roots (t+s)).card)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem kids_single_card_le (x : Site) : (kids ({x} : Finset Site)).card ≤ 2 :=
  calc (kids ({x} : Finset Site)).card ≤ (({x} : Finset Site) ×ˢ (Finset.univ : Finset Bool)).card :=
        Finset.card_image_le
    _ = 2 := by simp

theorem Rcrec2_empty_le {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (P : Finset Pin) (N : ℕ) (v : ℕ → ℚ)
    (hv : ∀ s c, pp q r F s * Sfix2 q r F roots a b P N ∅ (s + 1) c ≤ v s) (n t : ℕ) :
    Rcrec2 q r F roots a b P N n t ∅ ≤
      ∏ s ∈ Finset.range n, (1 + v (t + s)) ^ (2 * (roots (t + s)).card) := by
  rw [Rcrec2_empty]
  have hnn : ∀ s c, 0 ≤ pp q r F s * Sfix2 q r F roots a b P N ∅ (s + 1) c :=
    fun s c => mul_nonneg (hr.hpp s) (Sfix2_nonneg hr roots ha hb P N ∅ (s + 1) c)
  have hv0 : ∀ s, 0 ≤ v s := fun s => le_trans (hnn s ⟨0, by norm_num⟩) (hv s ⟨0, by norm_num⟩)
  refine Finset.prod_le_prod (fun s _ => ?_) (fun s _ => ?_)
  · exact Finset.prod_nonneg fun x _ => Finset.prod_nonneg fun c _ => by linarith [hnn (t + s) c]
  · have hx : ∀ x : Site, ∏ c ∈ kids ({x} : Finset Site),
        (1 + pp q r F (t + s) * Sfix2 q r F roots a b P N ∅ (t + s + 1) c) ≤ (1 + v (t + s)) ^ 2 := by
      intro x
      calc ∏ c ∈ kids ({x} : Finset Site),
            (1 + pp q r F (t + s) * Sfix2 q r F roots a b P N ∅ (t + s + 1) c)
          ≤ ∏ c ∈ kids ({x} : Finset Site), (1 + v (t + s)) :=
            Finset.prod_le_prod (fun c _ => by linarith [hnn (t + s) c])
              (fun c _ => by linarith [hv (t + s) c])
        _ = (1 + v (t + s)) ^ (kids ({x} : Finset Site)).card := Finset.prod_const _
        _ ≤ (1 + v (t + s)) ^ 2 :=
            pow_le_pow_right₀ (by linarith [hv0 (t + s)]) (kids_single_card_le x)
    calc ∏ x ∈ roots (t + s), ∏ c ∈ kids ({x} : Finset Site),
          (1 + pp q r F (t + s) * Sfix2 q r F roots a b P N ∅ (t + s + 1) c)
        ≤ ∏ x ∈ roots (t + s), (1 + v (t + s)) ^ 2 :=
          Finset.prod_le_prod (fun x _ => Finset.prod_nonneg fun c _ => by linarith [hnn (t + s) c])
            (fun x _ => hx x)
      _ = (1 + v (t + s)) ^ (2 * (roots (t + s)).card) := by
          rw [Finset.prod_const, ← pow_mul]

#print axioms kids_single_card_le
#print axioms Rcrec2_empty_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
