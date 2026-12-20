import Uniform2754WorkerPriceBridge
import Uniform2754HighEndpointLink
import Uniform2754HighEndpointCoverWired

namespace Uniform2754.PriceBridge
open PriceTable Finset
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

/-! `BookedCovers` at projected cells (UNTESTED).  A price-table row is exactly the review's
projected price (`price_eq_review`, using `genCount = coeff` and `g = 1`), so the archived
comparison `PriceTable.projected` gives `reviewProjected (T k n j) (M k n j) n j (m+3) <= endTicks / 2^20`
at every cell `proj k n j m` selects: the projected half of `Link.BookedCovers`. -/

theorem price_eq_review (r : Row) (m : ℕ) (hg : g r.width r.t = 1) (ht : 1 ≤ r.t) :
    price r m = Link.reviewProjected r.target r.moment r.q (r.t - 1) m := by
  have h45 : 45 - (r.t - 1) = 46 - r.t := by omega
  unfold price column Link.reviewProjected spanDen
  simp only [hg, one_pow, mul_one, _root_.Uniform2754.EndCoverWired.genCount_eq_coeff, h45]
  rw [mul_assoc, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [Finset.sum_div, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split_ifs
  · push_cast
    ring
  · simp

theorem sub_one_div_le (x : ℚ) (hx : 0 ≤ x) : (x - 1) / (1025 * 1024) ≤ x / 2 ^ 20 := by
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  first | linarith | nlinarith [hx] | (norm_num; linarith)

theorem booked_projected (k : Fin 3) (n j : ℕ) (m : Fin 9) (h : proj k n j m) :
    Link.reviewProjected (T k n j) (M k n j) n j (m.val + 3) ≤
      (EndTable.endTicks k.val n j m.val : ℚ) / 2 ^ 20 := by
  have hb := proj_bounds h
  obtain ⟨r, hr, hm⟩ := h
  obtain ⟨hmem, hidx, hq, ht⟩ := lookup_spec hr
  have hT : T k n j = r.target := by simp [T, hr]
  have hM : M k n j = r.moment := by funext a; simp [M, hr]
  have hg : g r.width r.t = 1 := by
    have := g_one r.idx r.t (by omega) (by omega) (by omega)
    exact this
  have hp := PriceTable.projected r hmem (m.val + 3) hm
  have hj : r.t - 1 = j := by omega
  have htk : r.ticks (m.val + 3) = EndTable.endTicks k.val n j m.val := by
    simp only [Row.ticks, Nat.add_sub_cancel, hj, hidx, hq]
  rw [hT, hM, ← hq, ← hj, ← price_eq_review r _ hg (by omega)]
  rw [htk] at hp
  have hx : (0 : ℚ) ≤ (EndTable.endTicks k.val n j m.val : ℚ) := Nat.cast_nonneg _
  rw [hq, hj]
  exact hp.trans (sub_one_div_le _ hx)

#print axioms price_eq_review
#print axioms booked_projected
end Uniform2754.PriceBridge
