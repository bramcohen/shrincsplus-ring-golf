import Uniform2752InteriorBandMixMass
import Uniform2752InteriorBandAgePayment

/-! The two finite sieve bills suffice for payment of an
entire physical catalog. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Family.Catalog
open Finset BandSites Columns Large Large.Ref RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} [Fintype ι] {g : Family ι} {J : Finset ι} {x : ι → Arc}
    (c : Catalog g J x) (w : Target)

theorem grid_bill {H : Slot → ℚ} {P : ι → ℚ} (h : (g.layout w).model.Hyp H P)
    (D : Finset Slot) (r fee : ℚ) (b q : ℕ)
    (bd : ∀ S ∈ c.sets, c.menu.count S ≤ b) (valid : Supported c.menu q)
    (table : ℕ → (i : ℕ) → Prices q i)
    (pay : ∀ i ≤ b, ∀ p ∈ c.menu.picks i, ∀ z ≤ (c.batch p.1).k,
      (Nat.choose (i+z) i : ℚ) * ((c.batch p.1).lists r).price z / 26^(i+z) ≤
        (table (min 7 (i+z)) i).rate (restOf p) (code p).1)
    (cap : ∀ j ≤ 7, ∑ i ∈ range (b+1), (table j i).bill ≤ fee) :
    (g.frame w).Payment (g.layout w) D false fee r := by
  refine c.age_payment w h D r fee b bd (fun j i => (table j i).rate)
    (fun j _ i _ _ hr => (table j i).nn valid hr) pay ?_
  intro j hj
  exact (sum_le_sum fun i _ => (table j i).paid valid).trans (cap j hj)

#print axioms grid_bill
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Family.Catalog
