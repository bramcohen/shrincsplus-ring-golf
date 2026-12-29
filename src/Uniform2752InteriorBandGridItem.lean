import Uniform2752InteriorBandMixItem
import Uniform2752InteriorBandBatchLevel

/-! Charge one actual batch at the rounded-up grid point using
the same small-marker count that was selected for its profile. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Family.Batch
open Finset Large Large.Ref RootElim
open Uniform2752InteriorBandSieveShortRef (menuOf)
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} {g : Family ι} {J : Finset ι} {x : ι → Arc} (a : g.Batch J x)

def gridRate (R c i z : ℕ) :=
  Small.levelValue R a.fixed.card a.k a.G.card c i z / 26^i

theorem grid_item {q i : ℕ} (b : Prices q i) {p : Pick i} (h : Deletes (restOf p) p)
    (v : Profile.Valid p.1) (size : p.1.card ≤ q) (skip : ¬ (p.1.card = 3 ∧ (missing p.1).card = 0))
    (image : a.fixed.image x = p.1) {r : ℚ} {R : ℕ} (up : r ≤ R)
    (c z : ℕ) (hz : z ≤ a.k) (live : a.G.card = 0 → a.k = 0)
    (den : a.denom = ↑(∏ j ∈ range a.k, (c-8*j))) (caps : List ℕ)
    (small : p.1.card ≤ 5 → (missing p.1).card ≤ 36 →
      ∀ k ∈ keys i, k.2.2.2.1 = Profile.col p.1 →
      (p.1.card,(missing p.1).card,need caps p.1) ∈ menuOf caps k →
      (k.2.2.2.2 : ℚ) / 91 * a.gridRate R c i z ≤ b.short k)
    (large : ¬ (p.1.card ≤ 5 ∧ (missing p.1).card ≤ 36) →
      ∀ l ≤ (missing p.1).card, (i = 0 → l = (missing p.1).card) →
      a.gridRate R c i z ≤ b.long (p.1.card,endsOf p.1,Profile.col p.1) l) :
    (Nat.choose (i+z) i : ℚ) * (a.lists r).price z / 26^(i+z) ≤ b.rate (restOf p) (code p).1 := by
  refine (a.price_level up c i z hz live den).trans ?_
  rw [image,div_mul_eq_mul_div,mul_div_assoc]
  exact b.item h v size skip caps _ small large

#print axioms grid_item
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Family.Batch
