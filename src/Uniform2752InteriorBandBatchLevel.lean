import Uniform2752InteriorBandLevelCost

/-! One catalog batch is bounded by the grid-point price with
the exact multiplicity for the split of named heads. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Family.Batch
open Finset RootElim _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small Large Large.Direct
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} {g : Family ι} {J : Finset ι} {x : ι → Arc}

theorem price_level (b : g.Batch J x) {r : ℚ} {R : ℕ} (up : r ≤ R)
    (c i z : ℕ) (hz : z ≤ b.k) (live : b.G.card = 0 → b.k = 0)
    (den : b.denom = ↑(∏ j ∈ range b.k, (c-8*j))) :
    (Nat.choose (i+z) i : ℚ) * (b.lists r).price z / 26^(i+z) ≤
      premium (b.fixed.image x) / 26^i * levelValue R b.fixed.card b.k b.G.card c i z := by
  rw [← level_eq R b.fixed.card b.k b.G.card c i z _ hz live,← den]
  have nn : 0 ≤ premium (b.fixed.image x) :=
    prod_nonneg fun _ _ => zero_le_one.trans (surcharge_ge _)
  simp only [Lists.price,lists]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) (by positivity)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (fall_le up _) nn) b.pos.le

#print axioms price_level
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Family.Batch
