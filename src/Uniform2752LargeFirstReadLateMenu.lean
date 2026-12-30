import Uniform2752LargeFirstReadPointMenu
import Uniform2752LargeFirstTipPrice

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Uniform2752InteriorBandTariff Donor
namespace Board

theorem late_total (w : Path) (j s : ℕ) (lt : j < s) (late : 36 ≤ s)
    (K : Consts) (T : Terms) (P : ℕ → ℚ) (nn : ∀ i, 0 ≤ P i)
    (u : ℚ) (hu : 0 < u) (small : u ≤ 1)
    (cap : ∀ A ∈ Refresh.complete w s, ∀ y ∈ A, P (s+2+y.1) ≤ u) :
    (∑ m ∈ Refresh.menu w j s T, pricePick K T m * ∏ z ∈ pickSites w s m, P z.1) ≤
      P s + P (s+1) + Contacts.EndTree.fee (44-s) u := by
  rw [Refresh.menu,if_neg (not_lt.mpr lt.le),if_neg (not_lt.mpr late),
    sum_insert (by simp),sum_insert (by simp)]
  have free (i : Bool) : pricePick K T (.inl i) = 1 := rfl
  simp only [free,pickSites,prod_singleton,one_mul,← add_assoc]
  apply add_le_add_right
  refine le_trans (sum_image_le_of_nonneg (fun m _ =>
    mul_nonneg (pricePick_nonneg ..) (prod_nonneg fun _ _ => nn _))) ?_
  refine le_trans ?_ (complete_bill w s u hu small)
  refine sum_le_sum fun A ha => ?_
  have unit : pricePick K T (.inr (.inr A)) = 1 := rfl
  rw [unit,one_mul]
  change (∏ z ∈ A.image (tipKey w s), P z.1) ≤ u^A.card
  rw [prod_image (tip_inj late ha),← prod_const]
  exact prod_le_prod (fun _ _ => nn _) (cap A ha)

theorem unrestricted (w : Path) (j s : ℕ) (K : Consts) (T : Terms) (P : ℕ → ℚ)
    (a : ℕ × ℕ → ℚ) (v : ℚ) (nn : ∀ i, 0 ≤ P i)
    (ha : ∀ z, 0 ≤ a z) (hv : 0 ≤ v)
    (all : ∀ m ∈ Refresh.menu w j s T, ∀ z ∈ pickSites w s m, a z = 1)
    (total : (∑ m ∈ Refresh.menu w j s T, pricePick K T m * ∏ z ∈ pickSites w s m,
      P z.1) ≤ v) : pointMenu w j s K T P a v := by
  intro R
  by_cases hit : ∃ m ∈ Refresh.menu w j s T, R ⊆ pickSites w s m
  · obtain ⟨m,hm,h⟩ := hit
    rw [prod_eq_one (fun z hz => all m hm z (h hz)),mul_one]
    refine le_trans ?_ total
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    exact mul_nonneg (pricePick_nonneg ..) (prod_nonneg fun _ _ => nn _)
  rw [sum_eq_zero (fun m hm => if_neg fun h => hit ⟨m,hm,h⟩)]
  exact mul_nonneg hv (prod_nonneg fun _ _ => ha _)

#print axioms late_total
#print axioms unrestricted
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
