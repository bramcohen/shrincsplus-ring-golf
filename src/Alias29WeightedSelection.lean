import Alias29ContactsMasks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Finset
open scoped Classical
noncomputable section

/-- A continuation has nonnegative contributions on the unsimplified sample.
Only realizations satisfying the incoming event need to be covered. -/
structure Selection {A : Type} (S : Finset A) (event : A → Prop) (value : A → ℚ)
    (D : Type) where
  keys : Finset D
  mass : D → A → ℚ
  positive : ∀ d ∈ keys, ∀ a ∈ S, 0 ≤ mass d a
  covers : ∀ a ∈ S, event a → value a ≤ ∑ d ∈ keys, mass d a

namespace Selection
variable {A D E : Type} {S : Finset A} {event : A → Prop} {value : A → ℚ}

/-- The earlier policy is allowed to inspect the selected downstream description.
The support test avoids obligations for descriptions absent at this realization. -/
structure Step (s : Selection S event value D) (E : Type) where
  options : D → Finset E
  weight : D → E → A → ℚ
  positive : ∀ d ∈ s.keys, ∀ e ∈ options d, ∀ a ∈ S, 0 ≤ weight d e a
  covers : ∀ a ∈ S, event a → ∀ d ∈ s.keys, 0 < s.mass d a →
    1 ≤ ∑ e ∈ options d, weight d e a

def extend (s : Selection S event value D) (c : Step s E) :
    Selection S event value (Σ _ : D, E) where
  keys := s.keys.sigma c.options
  mass de a := s.mass de.1 a * c.weight de.1 de.2 a
  positive := by
    intro de h a ha
    obtain ⟨hd,he⟩ := mem_sigma.mp h
    exact mul_nonneg (s.positive _ hd _ ha) (c.positive _ hd _ he _ ha)
  covers := by
    intro a ha h
    refine (s.covers a ha h).trans ?_
    rw [sum_sigma]
    apply sum_le_sum
    intro d hd
    simp only [← mul_sum]
    rcases (s.positive d hd a ha).eq_or_lt with e | t
    · simp [←e]
    exact le_mul_of_one_le_right t.le (c.covers a ha h d hd t)

/-- Apply individual prices only after fixing the continuation and its extension. -/
theorem bound (s : Selection S event value D) (cost : D → ℚ)
    (price : ∀ d ∈ s.keys, (∑ a ∈ S, s.mass d a) ≤ cost d) :
    (∑ a ∈ S, Masks.ind (event a) * value a) ≤ ∑ d ∈ s.keys, cost d := by
  refine le_trans ?_ (sum_le_sum price)
  rw [sum_comm]
  refine sum_le_sum fun a ha => ?_
  by_cases h : event a
  · simpa [Masks.ind,h] using s.covers a ha h
  simp only [Masks.ind,if_neg h,zero_mul]
  exact sum_nonneg fun d hd => s.positive _ hd _ ha

theorem scaled (s : Selection S event value D) (c : Step s E) {scale P : ℚ}
    (hn : 0 ≤ scale) (fee : D → E → ℚ)
    (price : ∀ d ∈ s.keys, ∀ e ∈ c.options d,
      (∑ a ∈ S, s.mass d a * c.weight d e a) ≤ scale * fee d e)
    (total : (∑ d ∈ s.keys, ∑ e ∈ c.options d, fee d e) ≤ P) :
    (∑ a ∈ S, Masks.ind (event a) * value a) ≤ scale * P := by
  refine ((s.extend c).bound (fun de => scale * fee de.1 de.2) ?_).trans ?_
  · intro de h
    obtain ⟨hd,he⟩ := mem_sigma.mp h
    exact price _ hd _ he
  change (∑ de ∈ s.keys.sigma c.options, scale * fee de.1 de.2) ≤ _
  rw [sum_sigma]
  simpa only [mul_sum] using mul_le_mul_of_nonneg_left total hn

/-- One positive quota can be met fractionally without choosing a single best witness. -/
theorem fractional (L : Finset E) (x : E → ℚ) (v : ℚ) (hv : 0 < v)
    (hx : ∀ e ∈ L, 0 ≤ x e) (demand : v ≤ ∑ e ∈ L, x e) :
    1 ≤ ∑ e ∈ L, min 1 (x e / v) := by
  by_cases big : ∃ e ∈ L, v ≤ x e
  · obtain ⟨e,he,t⟩ := big
    have m := single_le_sum (f:=fun j => min 1 (x j / v))
      (fun j hj => le_min zero_le_one (div_nonneg (hx j hj) hv.le)) he
    exact (le_min le_rfl ((one_le_div hv).mpr t)).trans m
  push Not at big
  refine le_trans ((one_le_div hv).mpr demand) ?_
  rw [sum_div]
  exact sum_le_sum fun e he => le_min ((div_le_one hv).mpr (big e he).le) le_rfl
end Selection
#print axioms Selection.scaled
#print axioms Selection.fractional
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
