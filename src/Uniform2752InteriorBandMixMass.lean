import Uniform2752InteriorBandShortPick
import Uniform2752InteriorBandLongDomain

/-! Combine the two actual payment sums without an assumption
about how the physical completions are divided between them. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Profile Direct
open Uniform2752InteriorBandSieveShortRef (BinKey)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open scoped Classical
noncomputable section
set_option autoImplicit false

structure Supported (d : Menu) (q : ℕ) : Prop where
  valid : ∀ S ∈ d.sets, Valid S
  size : ∀ S ∈ d.sets, S.card ≤ q
  skip : ∀ S ∈ d.sets, ¬ (S.card = 3 ∧ (missing S).card = 0)

theorem Supported.into {d : Menu} {q : ℕ} (h : Supported d q) (i : ℕ) :
    ∀ R ∈ (d.picks i).image restOf, groupOf i R ∈ domain q i := by
  intro R hr
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  obtain ⟨hs,del⟩ := d.valid hp
  have v := h.valid _ hs
  exact (group_mem (remains del v) v (h.size _ hs) (h.skip _ hs)).1

structure Prices (q i : ℕ) where
  short : BinKey → ℚ
  long : GroupKey → ℕ → ℚ
  short_nn : ∀ k ∈ keys i, 0 ≤ short k
  long_nn : ∀ k ∈ domain q i, ∀ l, 0 ≤ long k l
  stop : ∀ k ∈ domain q i, ∀ l, maxGap k.1 k.2.1 < l → long k l = 0

namespace Prices
variable {d : Menu} {q i : ℕ} (p : Prices q i)

def rate : ByAge i := fun R g => shortRate (keys i) p.short R g + longRate i p.long R g

def bill := (∑ k ∈ keys i, (coefficient k : ℚ) * p.short k) +
  ∑ k ∈ domain q i, longBill i p.long k

theorem nn (h : Supported d q) {R : Finset Arc} (hr : R ∈ (d.picks i).image restOf)
    (g : Fin i → Fin 3) : 0 ≤ p.rate R g := by
  exact add_nonneg (shortRate_nn p.short_nn R g) (mul_nonneg
    (prod_nonneg fun _ _ => zero_le_one.trans (surcharge_ge _)) (p.long_nn _ (h.into i R hr) _))

theorem paid (h : Supported d q) : mass d i p.rate ≤ p.bill := by
  have e : mass d i p.rate =
      mass d i (shortRate (keys i) p.short) + mass d i (longRate i p.long) := by
    simp only [mass,rate,mul_add,sum_add_distrib]
  rw [e]
  exact add_le_add (short_mass d (fun S hs => (h.valid S hs).2.1) _ _ p.short_nn i)
    (long_mass d i _ _ h.valid (h.into i) (fun _ hk => key_ok hk) p.long_nn p.stop)

#print axioms paid
end Prices
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
