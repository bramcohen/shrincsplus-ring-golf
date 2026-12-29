import Uniform2752InteriorBandJoinedBound
import Uniform2752InteriorBandFamilySplit

/-! Turn the per-remnant prices into a mixed first-root payment.
The denominator 26 is paid once for each named destination. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Large Large.Direct RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Family
variable {ι : Type} [Fintype ι] (g : Family ι) (w : Target)

set_option maxHeartbeats 1500000

def quote (d : Menu) (f : ℕ → ℕ → Finset Arc → ℕ → ℚ) (i l : ℕ) :=
  (∑ R ∈ (d.picks i).image restOf, bins (f i l R) i 0) / 26^(i+l)

omit [Fintype ι] in
theorem normalize (K W : Finset ι) (sub : W ⊆ K) (d : Menu)
    (f : ℕ → ℕ → Finset Arc → ℕ → ℚ) :
    quote d f W.card (K \ W).card * ∏ y ∈ K, g.allowance w y =
      (∑ R ∈ (d.picks W.card).image restOf, bins (f W.card (K \ W).card R) W.card 0) *
        ∏ y ∈ K, rate (g.layout w) y := by
  have eq (y : ι) : g.allowance w y = 26 * rate (g.layout w) y := by
    unfold allowance rate
    rw [mul_div_assoc]
    rfl
  simp_rw [eq]
  have size : W.card + (K \ W).card = K.card := by
    rw [add_comm,card_sdiff_add_card_eq_card sub]
  rw [prod_mul_distrib,prod_const,quote,size,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem sieve_payment {T : Finset ι} {x : ι → Arc} (directPart : g.DirectPart T x)
    {H : Slot → ℚ} {P : ι → ℚ} (h : (g.layout w).model.Hyp H P)
    (D : Finset Slot) (r fee : ℚ) (small : Finset ι)
    (d : Menu) (l : Finset Arc → Small.Lists ι)
    (cover : ∀ m ∈ g.markers g.first, ∃ S ∈ d.sets, m ∈ (l S).group)
    (fit : ∀ S ∈ d.sets, (l S).Fits (g.layout w) w g.early T small (g.weight w r T x))
    (sites : ∀ S ∈ d.sets, ∃ v : Fin (d.count S) ≃ (l S).donors, ∀ j,
      (g.layout w).atSite (v j) = tailSite w g.first g.early (d.arc S j) ∧
        (v j).val ∉ T)
    (f : ℕ → ℕ → Finset Arc → ℕ → ℚ)
    (f0 : ∀ i z, ∀ R ∈ (d.picks i).image restOf, ∀ s, 0 ≤ f i z R s)
    (pay : ∀ i z, ∀ p ∈ d.picks i, ∀ s ≤ 128, (i = 0 → s = 0) →
      (missing (restOf p)).card - s ≤ (missing p.1).card →
        (l p.1).price z ≤ f i z (restOf p) s)
    (cap : ∀ n ≤ Fintype.card ι, Model.binSum (quote d f) n ≤ fee) :
    (g.frame w).Payment (g.layout w) D false fee r := by
  have a1 (i : ι) : 1 ≤ surchargeAt T x i := by
    unfold surchargeAt
    split
    · exact surcharge_ge _
    exact le_rfl
  refine g.split_payment w directPart h small (quote d f) ?_ cap
  intro c hc K hK W sub
  rw [g.normalize w K W sub]
  refine joined_bound h a1 w g.early (g.realizes w) T small K W sub (g.weight w r T x)
    (fun m => mul_nonneg (Model.baseCost_nonneg h _ _)
      (prod_nonneg fun i _ => zero_le_one.trans (a1 i))) _ d l
    (fun m hm => cover m (g.markers_of w hm)) fit ?_ _ (f0 _ _) (pay _ _)
  intro S hS
  obtain ⟨v,hv⟩ := sites S hS
  exact ⟨v,fun j => ⟨(hv j).1,if_neg (hv j).2⟩⟩

#print axioms sieve_payment

end Family
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
