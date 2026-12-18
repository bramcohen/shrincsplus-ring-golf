import Uniform2754WorkerPriceTable

namespace Uniform2754.PriceTable
open EndCovers EndMarker Finset

-- Moments include the archive's print-rounding margin. The comparison is
-- conditional on the supplied data bounding the corresponding true moments.
def column (r : Row) (m c : ℕ) : ℚ :=
  ∑ k ∈ range (r.q+1), if min 11 (c+k) = m then
    (coeff c k : ℚ) * r.moment k * g r.width r.t ^ k * markDouble c k else 0

def price (r : Row) (m : ℕ) : ℚ :=
  r.target * (2 * r.q / (spanDen r : ℚ)) *
    ∑ c ∈ range 3, column r m c / (1024 : ℚ)^c

theorem column_eq (r : Row) (m c : ℕ) (hg : g r.width r.t = 1) :
    column r m c = (mass r m c : ℚ) / r.momentDen := by
  rw [mass, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Nat.cast_sum, Finset.sum_div]
  apply sum_congr rfl
  intro k _
  by_cases h : min 11 (c+k) = m
  · simp only [h, if_true, Row.moment, hg, one_pow, Nat.cast_mul]
    ring
  simp [h]

set_option maxHeartbeats 1000000

theorem price_eq (r : Row) (m : ℕ) (hg : g r.width r.t = 1)
    (ht : 0 < r.targetDen) (hd : 0 < r.momentDen) :
    price r m = (num r m : ℚ) / den r := by
  have hs : 0 < spanDen r := by unfold spanDen; positivity
  unfold price Row.target num den
  simp only [sum_range_succ, sum_range_zero, column_eq r m _ hg]
  push_cast
  field_simp
  ring

theorem price_le (r : Row) (h : check r = true) (m : ℕ) (hm : m ∈ r.sizes) :
    price r m ≤ ((r.ticks m : ℚ) - 1) / (1025*1024) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hi,_,_,hl,hu,ht,hd,_⟩,hall⟩ := h
  obtain ⟨_,_,hp,hcheck⟩ := hall m hm
  have hden : 0 < (den r : ℚ) := by unfold den spanDen; positivity
  rw [price_eq r m (g_one _ _ hi hl hu) ht hd, div_le_div_iff₀ hden (by norm_num)]
  have hc : ((num r m * (1025*1024) : ℕ) : ℚ) ≤ (((r.ticks m - 1) * den r : ℕ) : ℚ) := Nat.cast_le.mpr hcheck
  push_cast [Nat.cast_sub (show 1 ≤ r.ticks m from hp)] at hc
  norm_num
  exact hc

#print axioms g_one
#print axioms price_le
end Uniform2754.PriceTable
