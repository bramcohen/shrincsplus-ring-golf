import Uniform2752InteriorBandAgeMass
import Uniform2752InteriorBandMenuPayment

/-! Transfer the age-dependent menu bound to physical residuals
by numbering destinations and large donors. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Menu
open Finset RootElim BandSites Columns
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι : Type} [Fintype ι] {L : Layout ι} {a : ι → ℚ} {K : Finset ι}

theorem age_transfer (d : Menu) (w : Target) (early : L.first.val ≤ 27)
    (real : ∀ y ∈ K, w.Realizes L.first (L.atSite y))
    (m : Finset Arc → Finset ι)
    (sites : ∀ S ∈ d.sets, ∃ v : Fin (d.count S) ≃ m S, ∀ j,
      L.atSite (v j) = tailSite w L.first early (d.arc S j) ∧ a (v j) = 1)
    (f : ByAge K.card)
    (f0 : ∀ R ∈ (d.picks K.card).image restOf, ∀ s, 0 ≤ f R s)
    (price : Finset Arc → ℚ)
    (pay : ∀ p ∈ d.picks K.card, price p.1 ≤ f (restOf p) (code p).1) :
    ∑ S ∈ d.sets, L.model.residual a (m S) K * price S ≤
      mass d K.card f *
        ∏ y ∈ K, rho ((L.atSite y).role.date-L.first.val) / 2048 := by
  let u : Fin K.card ≃ K := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  let b := fun i => L.atSite (u i)
  have le := d.by_age w L.first early b (fun i => real _ (u i).property) f f0 price pay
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

#print axioms age_transfer
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Menu
