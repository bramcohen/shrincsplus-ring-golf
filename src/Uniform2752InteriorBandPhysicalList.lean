import Uniform2752InteriorBandResidualList
import Uniform2752InteriorBandTargetColumns
import Uniform2752InteriorBandLayout

/-! The small-list sum at actual first-root coordinates. Endpoints
and other places already paid for need no remaining donor. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset RootElim BandSites Columns
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} [Fintype ι] {L : Layout ι} {H : Slot → ℚ} {P a : ι → ℚ}
  {k : ℕ} {K : Finset ι}

def age (x : Marker) : Fin 9 := ⟨6+x.1.val,by omega⟩

theorem physical_bound (h : L.model.Hyp H P) (a1 : ∀ i, 1 ≤ a i)
    (w : Target) (early : L.first.val ≤ 27)
    (real : ∀ y ∈ K, w.Realizes L.first (L.atSite y))
    (G : Finset ℤ) (F : Finset (Fin k → Marker)) (m : (Fin k → Marker) → Finset ι)
    (sites : ∀ p ∈ F, ∃ v : m p ↪ Fin k, ∀ j : m p,
      let x := p (v j)
      (0 < x.2.val ∧ x.2.val < 2^(age x).val) ∧
        L.atSite j = w.first L.first early (age x) x.2.val) :
    (∑ p ∈ F, (∏ j, weight G (p j)) * L.model.residual a (m p) K) ≤
      (k.descFactorial K.card : ℚ) * ((3 * G.card : ℚ)^(k-K.card) *
        ((3 * 1024)^K.card * ∏ y ∈ K, rho ((L.atSite y).role.date-L.first.val) / 2048)) := by
  let u : Fin K.card ≃ K := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  let edge := fun (i : Fin K.card) (x : Marker) =>
    w.charge L.first early (L.atSite (u i)) (age x) x.2.val (1/2048)
  refine residual_bound h a1 G u (fun y => rho ((L.atSite y).role.date-L.first.val) / 2048)
    (fun _ => div_nonneg (rho_nonneg _) (by norm_num)) edge
    (fun _ _ => Target.charge_nonneg _ _ _ _ _ _ (by norm_num)) ?_ F m ?_
  · intro i b
    simpa only [edge,age,Target.intensity,mul_one_div] using! w.small_column L.first early
      (L.atSite (u i)) b (c := 1/2048) (by norm_num) (real _ (u i).property)
  intro p hp
  obtain ⟨v,hv⟩ := sites p hp
  refine ⟨v,fun i j => ?_⟩
  obtain ⟨inside,eq⟩ := hv j
  change excess (L.atSite j) (L.atSite (u i)) / 2048 / a j ≤ _
  unfold edge Target.charge
  rw [if_pos inside,eq,mul_one_div]
  exact div_le_self (div_nonneg (excess_nonneg _ _) (by norm_num)) (a1 j)

#print axioms physical_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
