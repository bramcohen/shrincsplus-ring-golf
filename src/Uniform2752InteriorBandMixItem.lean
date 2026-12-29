import Uniform2752InteriorBandMixMass

/-! Compare a physical completion to its menu entry in the short
case or to its low-gap envelope in the long case. With no deletions
the envelope is evaluated at the exact gap. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref.Prices
open Finset Profile Direct
open Uniform2752InteriorBandSieveShortRef (menuOf)
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {q i : ℕ} (b : Prices q i)

theorem item {p : Pick i} {R : Finset Arc} (h : Deletes R p)
    (v : Valid p.1) (size : p.1.card ≤ q) (skip : ¬ (p.1.card = 3 ∧ (missing p.1).card = 0))
    (caps : List ℕ) (y : ℚ)
    (small : p.1.card ≤ 5 → (missing p.1).card ≤ 36 →
      ∀ k ∈ keys i, k.2.2.2.1 = col p.1 →
      (p.1.card,(missing p.1).card,need caps p.1) ∈ menuOf caps k →
      (k.2.2.2.2 : ℚ) / 91 * y ≤ b.short k)
    (large : ¬ (p.1.card ≤ 5 ∧ (missing p.1).card ≤ 36) →
      ∀ l ≤ (missing p.1).card, (i = 0 → l = (missing p.1).card) →
      y ≤ b.long (p.1.card,endsOf p.1,col p.1) l) :
    Family.premium p.1 * y ≤ b.rate R (code p).1 := by
  have r := remains h v
  have pos : 0 ≤ Family.premium R :=
    prod_nonneg fun _ _ => zero_le_one.trans (surcharge_ge _)
  unfold rate longRate
  by_cases a : p.1.card ≤ 5 ∧ (missing p.1).card ≤ 36
  · obtain ⟨k,hk,hit,c,fee,mem⟩ := short_pick h v a.1 a.2 (fun e g => skip ⟨e,g⟩) caps
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg pos
      (b.long_nn _ (group_mem r v size skip).1 _))
    rw [fee]
    exact (small a.1 a.2 k hk (c.trans r.column) mem).trans (shortRate_ge b.short_nn hk hit)
  refine le_add_of_nonneg_of_le (shortRate_nn b.short_nn R _) ?_
  rw [group_eq r,← r.fee]
  refine mul_le_mul_of_nonneg_left (large a _ h.gap ?_) pos
  intro zero
  subst i
  have card := r.size
  have sub : R ⊆ p.1 := by rw [← h.rest]; exact sdiff_subset
  have eq : R = p.1 := eq_of_subset_of_card_le sub (by omega)
  simp [eq]

#print axioms item
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref.Prices
