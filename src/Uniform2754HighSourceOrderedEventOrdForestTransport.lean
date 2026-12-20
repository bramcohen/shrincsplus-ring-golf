import Uniform2754HighSourceOrderedEventOrdForestNormal

/-! Compare the normalized joint charge with the schedule on the same
finite family space. Several histories can share a single gas budget. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000

open RunChain Finset
open scoped Classical

variable {N n : ℕ} {roots : ℕ → Slice} {C L : ℝ}

theorem sum_transport (D : Schedule) (J : Family N → ℝ)
    (W : Family N → Family N → ℝ)
    (hC : 0 ≤ C) (hk : 1 ≤ D.kap (9+n))
    (hsteps : ∀ i, 9 < i → i < 9+n → D.Step i)
    (row : ∀ Y ∈ middle roots N n, J Y ≤ ∑ Z ∈ middle roots N n, W Y Z)
    (col : ∀ Z ∈ middle roots N n, ∑ Y ∈ middle roots N n, W Y Z ≤
      C * D.mass (readDay Z) n 9 ∅)
    (htail : ∑ Y ∈ RunChain.tail roots N (10+n), J Y ≤ L) :
    ∑ Y ∈ RunChain.late roots N, J Y ≤ C * (D.normalizer n 9 - 1) + L := by
  have split : ∑ Y ∈ RunChain.late roots N, J Y =
      (∑ Y ∈ middle roots N n, J Y) + ∑ Y ∈ RunChain.tail roots N (10+n), J Y :=
    (sum_filter_add_sum_filter_not _ (TailEmpty (10+n)) J).symm
  rw [split]
  refine add_le_add (le_trans (sum_le_sum row) ?_) htail
  rw [sum_comm]
  refine (sum_le_sum col).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (middle_le D roots N n hk hsteps) hC

theorem sum_blocks {ι : Type} [DecidableEq ι] (D : Schedule) (J : Family N → ℝ)
    (f g : Family N → ι) (keys : Finset ι)
    (hf : ∀ Y ∈ middle roots N n, f Y ∈ keys)
    (hg : ∀ Z ∈ middle roots N n, g Z ∈ keys)
    (hC : 0 ≤ C) (hk : 1 ≤ D.kap (9+n))
    (hsteps : ∀ i, 9 < i → i < 9+n → D.Step i)
    (block : ∀ j ∈ keys, ∑ Y ∈ (middle roots N n).filter (fun Y => f Y = j), J Y ≤
      C * ∑ Z ∈ (middle roots N n).filter (fun Z => g Z = j), D.mass (readDay Z) n 9 ∅)
    (htail : ∑ Y ∈ RunChain.tail roots N (10+n), J Y ≤ L) :
    ∑ Y ∈ RunChain.late roots N, J Y ≤ C * (D.normalizer n 9 - 1) + L := by
  rw [← sum_filter_add_sum_filter_not _ (TailEmpty (10+n)) J]
  refine add_le_add ?_ htail
  have hs := sum_le_sum block
  rw [← mul_sum,sum_fiberwise_of_maps_to hf,sum_fiberwise_of_maps_to hg] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (middle_le D roots N n hk hsteps) hC)

variable (h : Bool)
local notation "b" => Rows.bits (rows h)


variable (path : ℕ → Site) (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))

local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param

include hp in
theorem late_le_transport (D : Schedule) (hN : N ≤ 46)
    (W : Family N → Family N → ℝ)
    (hC : 0 ≤ C) (hk : 1 ≤ D.kap (9+n))
    (hsteps : ∀ i, 9 < i → i < 9+n → D.Step i)
    (row : ∀ Y ∈ middle R N n, jointCharge h path Y ≤ ∑ Z ∈ middle R N n, W Y Z)
    (col : ∀ Z ∈ middle R N n, ∑ Y ∈ middle R N n, W Y Z ≤
      C * D.mass (readDay Z) n 9 ∅)
    (htail : ∑ Y ∈ RunChain.tail R N (10+n), jointCharge h path Y ≤ L)
    (fit : C * (D.normalizer n 9 - 1) + L ≤ 5/21) :
    woLate2 Q r F R A B N ≤ 1/4 :=
  late_le h path hp hN ((sum_transport D _ W hC hk hsteps row col htail).trans fit)

#print axioms late_le_transport
#print axioms sum_transport
#print axioms sum_blocks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
