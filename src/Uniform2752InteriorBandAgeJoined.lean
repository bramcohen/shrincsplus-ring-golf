import Uniform2752InteriorBandAgeTransfer
import Uniform2752InteriorBandJoinedBound

/-! Bound one fixed split while retaining the ages of the large
donors in the short-completion charge. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset RootElim BandSites Columns Large
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {L : Layout ι} {a : ι → ℚ} {H : Slot → ℚ} {P : ι → ℚ}

theorem age_joined (h : L.model.Hyp H P) (a1 : ∀ i, 1 ≤ a i)
    (w : Target) (early : L.first.val ≤ 27) (real : ∀ y, w.Realizes L.first (L.atSite y))
    (T D K W : Finset ι) (sub : W ⊆ K)
    (cost : Finset ι → ℚ) (c0 : ∀ m, 0 ≤ cost m)
    (A : Finset (Finset ι)) (d : Menu) (l : Finset Arc → Small.Lists ι)
    (cover : ∀ m ∈ A, ∃ S ∈ d.sets, m ∈ (l S).group)
    (fit : ∀ S ∈ d.sets, (l S).Fits L w early T D cost)
    (sites : ∀ S ∈ d.sets, ∃ v : Fin (d.count S) ≃ (l S).donors, ∀ j,
      L.atSite (v j) = tailSite w L.first early (d.arc S j) ∧ a (v j) = 1)
    (f : ByAge W.card)
    (f0 : ∀ R ∈ (d.picks W.card).image restOf, ∀ s, 0 ≤ f R s)
    (pay : ∀ p ∈ d.picks W.card,
      (l p.1).price (K \ W).card ≤ f (restOf p) (code p).1) :
    ∑ m ∈ A, cost m * (L.model.residual a ((m \ T) \ D) W *
      L.model.residual a ((m \ T) ∩ D) (K \ W)) ≤
      mass d W.card f * ∏ y ∈ K, rate L y := by
  have nn := Small.Lists.nonneg h a1
  refine le_trans (cover_sum A d l cover _ (fun m => mul_nonneg (c0 m)
    (mul_nonneg (nn _ _) (nn _ _)))) ?_
  refine le_trans (sum_le_sum fun S hS => (l S).bound h a1 W (K \ W) w early
    (fun y _ => real y) T D cost c0 (fit S hS)) ?_
  rw [← sum_mul,← prod_sdiff sub,mul_comm (∏ y ∈ K \ W, rate L y),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (d.age_transfer w early (K := W) (fun y _ => real y) (fun S => (l S).donors)
      sites f f0 (fun S => (l S).price (K \ W).card) pay)
    (prod_nonneg fun _ _ => div_nonneg (rho_nonneg _) (by norm_num))

#print axioms age_joined
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
