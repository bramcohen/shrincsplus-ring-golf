import Uniform2752InteriorBandFamilyPay
import Uniform2752InteriorBandChoose

/-! The first-root estimate with a price for every pair of
large- and small-donor head counts. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Large Large.Direct RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Family
variable {ι : Type} [Fintype ι] (g : Family ι) (w : Target)

variable {H : Slot → ℚ} {P : ι → ℚ} {D : Finset Slot} {r fee : ℚ}

def weight (r : ℚ) (T : Finset ι) (x : ι → Arc) (m : Finset ι) :=
  (g.layout w).model.baseCost g.first r m * ∏ i ∈ m, surchargeAt T x i

def allowance (y : ι) :=
  26 * rho ((g.frame w).offset ((g.layout w).atSite y)) / 2048

theorem split_payment {T : Finset ι} {x : ι → Arc} (directPart : g.DirectPart T x)
    (h : (g.layout w).model.Hyp H P) (small : Finset ι) (C : ℕ → ℕ → ℚ)
    (row : ∀ c, (g.layout w).model.ok D c → ∀ K ⊆ (g.layout w).model.nonheads D c,
      ∀ W ⊆ K, ∑ m ∈ (g.layout w).model.Mon g.first, g.weight w r T x m *
        ((g.layout w).model.residual (surchargeAt T x) ((m \ T) \ small) W *
         (g.layout w).model.residual (surchargeAt T x) ((m \ T) ∩ small) (K \ W)) ≤
        C W.card (K \ W).card * ∏ y ∈ K, g.allowance w y)
    (cap : ∀ n ≤ Fintype.card ι, Model.binSum C n ≤ fee) :
    (g.frame w).Payment (g.layout w) D false fee r := by
  refine g.mixed w directPart h ?_
  intro c hc K hK
  have a1 (i : ι) : 1 ≤ surchargeAt T x i := by
    unfold surchargeAt
    split
    · exact surcharge_ge _
    exact le_rfl
  refine Model.residual_bill (K := K) (w := g.weight w r T x) h a1 small
    (fun m => m \ T) C ?_ ?_ (row c hc K hK) (cap _ (card_le_univ K))
  · exact fun m _ => mul_nonneg (Model.baseCost_nonneg h _ _)
      (prod_nonneg fun i _ => zero_le_one.trans (a1 i))
  intro y
  exact div_nonneg (mul_nonneg (by norm_num) (rho_nonneg _)) (by norm_num)

#print axioms split_payment
end Family
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
