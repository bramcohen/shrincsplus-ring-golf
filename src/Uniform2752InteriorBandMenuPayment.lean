import Uniform2752InteriorBandMenu
import Uniform2752InteriorBandEmbeddings
import Uniform2752InteriorBandLayout

/-! Apply the large donor bound directly to residual sums in a
layout. The donor indices may depend on the whole large set. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Menu
open Finset RootElim BandSites Columns
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι : Type} [Fintype ι] {L : Layout ι} {a : ι → ℚ} {K : Finset ι}

theorem residual_payment (d : Menu) (w : Target) (early : L.first.val ≤ 27)
    (real : ∀ y ∈ K, w.Realizes L.first (L.atSite y))
    (m : Finset Arc → Finset ι)
    (sites : ∀ S ∈ d.sets, ∃ v : Fin (d.count S) ≃ m S, ∀ j,
      L.atSite (v j) = tailSite w L.first early (d.arc S j) ∧ a (v j) = 1)
    (f : Finset Arc → ℕ → ℚ)
    (f0 : ∀ R ∈ (d.picks K.card).image restOf, ∀ s, 0 ≤ f R s)
    (price : Finset Arc → ℚ)
    (pay : ∀ p ∈ d.picks K.card, ∀ s ≤ 128, (K.card = 0 → s = 0) →
      (missing (restOf p)).card - s ≤ (missing p.1).card → price p.1 ≤ f (restOf p) s) :
    ∑ S ∈ d.sets, L.model.residual a (m S) K * price S ≤
      (∑ R ∈ (d.picks K.card).image restOf, bins (f R) K.card 0) *
        ∏ y ∈ K, rho ((L.atSite y).role.date-L.first.val) / 2048 := by
  let u : Fin K.card ≃ K := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  let b := fun i => L.atSite (u i)
  have le := physical_erase w L.first early b (fun i => real _ (u i).property)
    (d.picks K.card) (fun _ hp => (d.valid hp).2) f f0 price pay
  have eq : (∏ i, rho ((b i).role.date-L.first.val) / 2048) =
      ∏ y ∈ K, rho ((L.atSite y).role.date-L.first.val) / 2048 := by
    rw [← prod_attach K]
    exact Fintype.prod_equiv u _ (fun y : K => rho ((L.atSite y).role.date-L.first.val) / 2048)
      (fun _ => rfl)
  rw [eq,d.expand] at le
  refine le_of_eq_of_le (sum_congr rfl fun S hS => ?_) le
  obtain ⟨v,hv⟩ := sites S hS
  rw [Model.residual_eq L.model a u v,sum_mul]
  refine sum_congr rfl fun e _ => congrArg (· * price S) (prod_congr rfl fun i _ => ?_)
  change excess (L.atSite (v (e i))) (b i) / 2048 / a (v (e i)) =
    tailCost w L.first early (b i) (d.arc S (e i))
  rw [(hv _).1,(hv _).2,div_one]
  rfl

#print axioms residual_payment
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Menu
