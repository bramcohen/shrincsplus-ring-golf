import Uniform2752InteriorBandAgeRows
import Uniform2752InteriorBandAgeJoined
import Uniform2752InteriorBandCatalogPayment

/-! A single catalog can mix the long gap majorant with the
short completion menus keyed by the deleted ages. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Large Large.Direct RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Family
variable {ι : Type} [Fintype ι] (g : Family ι) (w : Target)

namespace Catalog
variable {g : Family ι} {J : Finset ι} {x : ι → Arc} (c : Catalog g J x)
set_option maxHeartbeats 2000000

theorem age_payment {H : Slot → ℚ} {P : ι → ℚ} (h : (g.layout w).model.Hyp H P)
    (D : Finset Slot) (r fee : ℚ)
    (b : ℕ) (bd : ∀ S ∈ c.sets, c.menu.count S ≤ b)
    (rates : AgeRates)
    (pos : ∀ j ≤ 7, ∀ i ≤ b, ∀ R ∈ (c.menu.picks i).image restOf, ∀ s, 0 ≤ rates j i R s)
    (pay : ∀ i ≤ b, ∀ p ∈ c.menu.picks i, ∀ z ≤ (c.batch p.1).k,
        (Nat.choose (i+z) i : ℚ) * ((c.batch p.1).lists r).price z / 26^(i+z) ≤
          rates (min 7 (i+z)) i (restOf p) (code p).1)
    (cap : ∀ j ≤ 7, ∑ i ∈ range (b+1), mass c.menu i (rates j i) ≤ fee) :
    (g.frame w).Payment (g.layout w) D false fee r := by
  let T := directSet J x
  let l := fun S => (c.batch S).lists r
  have a1 (i : ι) : 1 ≤ surchargeAt T x i := by
    unfold surchargeAt
    split
    · exact surcharge_ge _
    exact le_rfl
  have valid (i : ℕ) (p : Pick i) (hp : p ∈ c.menu.picks i) : i ≤ b := by
    by_contra! gt
    rw [no_picks c.menu bd gt] at hp
    exact notMem_empty p hp
  have nn (i z : ℕ) (R : Finset Arc) (hr : R ∈ (c.menu.picks i).image restOf) (u) :
      0 ≤ ageScale rates i z R u := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact mul_nonneg (pos _ (min_le_left _ _) i (valid i p hp) _ (mem_image_of_mem _ hp) u)
      (by positivity)
  refine g.split_payment w c.direct h Jᶜ (ageQuote c.menu rates) ?_
    (fun n _ => age_cap c.menu rates b fee bd pos cap n)
  intro path _ K _ W sub
  rw [g.age_normalize w K W sub]
  refine age_joined h a1 w g.early (g.realizes w) T Jᶜ K W sub (g.weight w r T x)
    (fun m => mul_nonneg (Model.baseCost_nonneg h _ _)
      (prod_nonneg fun i _ => zero_le_one.trans (a1 i))) _ c.menu l ?_
    (fun S _ => (c.batch S).fits w r) ?_ _ (nn _ _) ?_
  · intro m hm
    obtain ⟨S,hS,p,hp,eq⟩ := c.cover m (g.markers_of w hm)
    exact ⟨S,hS,mem_image.mpr ⟨p,hp,eq⟩⟩
  · intro S _
    obtain ⟨v,hv⟩ := c.sites w r S
    exact ⟨v,fun j => ⟨(hv j).1,if_neg (hv j).2⟩⟩
  intro p hp
  let z := (K \ W).card
  by_cases hz : z ≤ (c.batch p.1).k
  · have le := pay _ (valid _ p hp) p hp z hz
    have cp : 0 < (Nat.choose (W.card+z) W.card : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : W.card ≤ W.card+z)
    rw [div_le_iff₀ (by positivity),mul_comm (Nat.choose (W.card+z) W.card : ℚ)] at le
    rw [ageScale,← mul_div_assoc]
    exact (le_div_iff₀ cp).mpr le
  have zero : (l p.1).price z = 0 := by
    have lt : (l p.1).k < z := not_le.mp hz
    simp [Small.Lists.price,Nat.descFactorial_eq_zero_iff_lt.mpr lt]
  rw [show (l p.1).price (K \ W).card = 0 from zero]
  exact nn _ _ _ (mem_image_of_mem _ hp) _

#print axioms age_payment
end Catalog
end Family
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
