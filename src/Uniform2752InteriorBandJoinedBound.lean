import Uniform2752InteriorBandLists
import Uniform2752InteriorBandMenuPayment

/-! Combine the ordered small list and the large donor menu. This
gives the full sum for a fixed partition of the destinations. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset RootElim BandSites Columns Large
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {L : Layout ι} {a : ι → ℚ} {H : Slot → ℚ} {P : ι → ℚ}

omit [Fintype ι] in
theorem cover_sum (A : Finset (Finset ι)) (d : Menu) (l : Finset Arc → Small.Lists ι)
    (cover : ∀ m ∈ A, ∃ S ∈ d.sets, m ∈ (l S).group)
    (g : Finset ι → ℚ) (g0 : ∀ m, 0 ≤ g m) :
    ∑ m ∈ A, g m ≤ ∑ S ∈ d.sets, ∑ m ∈ (l S).group, g m := by
  let z := fun m S => if m ∈ (l S).group then g m else 0
  refine le_trans (b := ∑ m ∈ A, ∑ S ∈ d.sets, z m S) ?_ ?_
  · refine sum_le_sum fun m hm => ?_
    obtain ⟨S,hS,mem⟩ := cover m hm
    have hz : ∀ T ∈ d.sets, 0 ≤ z m T := fun T _ => by
      unfold z
      split <;> first | exact g0 m | exact le_rfl
    simpa only [z,if_pos mem] using single_le_sum hz hS
  rw [sum_comm]
  refine sum_le_sum fun S _ => ?_
  unfold z
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun m hm => (mem_filter.mp hm).2) (fun m _ _ => g0 m)

def rate (L : Layout ι) (y : ι) : ℚ := rho ((L.atSite y).role.date-L.first.val) / 2048

theorem joined_bound (h : L.model.Hyp H P) (a1 : ∀ i, 1 ≤ a i)
    (w : Target) (early : L.first.val ≤ 27) (real : ∀ y, w.Realizes L.first (L.atSite y))
    (T D K W : Finset ι) (sub : W ⊆ K)
    (cost : Finset ι → ℚ) (c0 : ∀ m, 0 ≤ cost m)
    (A : Finset (Finset ι)) (d : Menu) (l : Finset Arc → Small.Lists ι)
    (cover : ∀ m ∈ A, ∃ S ∈ d.sets, m ∈ (l S).group)
    (fit : ∀ S ∈ d.sets, (l S).Fits L w early T D cost)
    (sites : ∀ S ∈ d.sets, ∃ v : Fin (d.count S) ≃ (l S).donors, ∀ j,
      L.atSite (v j) = tailSite w L.first early (d.arc S j) ∧ a (v j) = 1)
    (f : Finset Arc → ℕ → ℚ)
    (f0 : ∀ R ∈ (d.picks W.card).image restOf, ∀ s, 0 ≤ f R s)
    (pay : ∀ p ∈ d.picks W.card, ∀ s ≤ 128, (W.card = 0 → s = 0) →
      (missing (restOf p)).card - s ≤ (missing p.1).card →
        (l p.1).price (K \ W).card ≤ f (restOf p) s) :
    ∑ m ∈ A, cost m * (L.model.residual a ((m \ T) \ D) W *
      L.model.residual a ((m \ T) ∩ D) (K \ W)) ≤
      (∑ R ∈ (d.picks W.card).image restOf, bins (f R) W.card 0) * ∏ y ∈ K, rate L y := by
  have nn := Small.Lists.nonneg h a1
  refine le_trans (cover_sum A d l cover _ (fun m => mul_nonneg (c0 m)
    (mul_nonneg (nn _ _) (nn _ _)))) ?_
  refine le_trans (sum_le_sum fun S hS => (l S).bound h a1 W (K \ W) w early
    (fun y _ => real y) T D cost c0 (fit S hS)) ?_
  rw [← sum_mul,← prod_sdiff sub,mul_comm (∏ y ∈ K \ W, rate L y),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (d.residual_payment w early (K := W) (fun y _ => real y) (fun S => (l S).donors)
      sites f f0 (fun S => (l S).price (K \ W).card) pay)
    (prod_nonneg fun _ _ => div_nonneg (rho_nonneg _) (by norm_num))

#print axioms joined_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
