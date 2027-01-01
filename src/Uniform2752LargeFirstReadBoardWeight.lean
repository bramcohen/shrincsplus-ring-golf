import Uniform2752LargeFirstReadBoardSupport

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open BoundaryFrame UnionLaw Contacts.Sieve.Large Contacts.Sieve.Small
open Uniform2752InteriorBandTariff
namespace Board

variable {q : ℕ} (P : Plan q) (k : Fin 3) (j : ℕ) (w : Path) (β : ℚ)
    (K : Consts) (T : ℕ → Terms) (U : Finset ℕ)

def factor (y : Bundle P) := listFee (gaps y.1.toFinset) (P.need y.1) y.2

theorem factor_nn (y : Bundle P) : 0 ≤ factor P y := by
  unfold factor listFee Contacts.Sieve.Small.weight
  exact prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

def firstWeight (y : Bundle P) :=
  if firstLive P k j w y then β * factor P y else 0

def ordinaryWeight (s : ↥U) (m : Refresh.Pick) :=
  if paidLive k w s.val m then pricePick K (T s.val) m else 0

theorem first_nn (pos : 0 ≤ β) (y : Bundle P) : 0 ≤ firstWeight P k j w β y := by
  unfold firstWeight
  split
  · exact mul_nonneg pos (factor_nn P y)
  exact le_rfl

theorem ordinary_nn (s : ↥U) (m : Refresh.Pick) :
    0 ≤ ordinaryWeight k w K T U s m := by
  unfold ordinaryWeight
  split
  · exact pricePick_nonneg _ _ _
  exact le_rfl

theorem term_le (pos : 0 ≤ β) (y : Bundle P) (m : ↥U → Refresh.Pick) (v V : ℚ)
    (nn : 0 ≤ V) (le : v ≤ V)
    (ok : v ≠ 0 → firstLive P k j w y ∧ ∀ s : ↥U, paidLive k w s.val (m s)) :
    β * (pickCost U K T m * factor P y * v) ≤
      (firstWeight P k j w β y * ∏ i, ordinaryWeight k w K T U i (m i)) * V := by
  by_cases hv : v = 0
  · rw [hv,mul_zero,mul_zero]
    exact mul_nonneg (mul_nonneg (first_nn P k j w β pos y)
      (prod_nonneg fun i _ => ordinary_nn k w K T U i (m i))) nn
  obtain ⟨first,all⟩ := ok hv
  have prod : (∏ i, ordinaryWeight k w K T U i (m i)) = pickCost U K T m :=
    prod_congr rfl fun i _ => if_pos (all i)
  rw [prod,firstWeight,if_pos first]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left le
    (mul_nonneg (mul_nonneg pos (factor_nn P y)) (show 0 ≤ pickCost U K T m from
      prod_nonneg fun _ _ => pricePick_nonneg _ _ _)))
  ac_rfl

#print axioms term_le
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
