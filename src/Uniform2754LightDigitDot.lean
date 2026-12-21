import Uniform2754LightDigitRows
import Uniform2754LightPackedDot
/-! A single packed multiplication discharges an arrival dot product.
The radix is chosen against a uniform cap on the reversed tariff digits
and an arrival mass bound. No digit of the convolution can reach it. -/

namespace Uniform2754.LightDigitDot
open Finset Alias29.Radix Uniform2754.LightKronecker Uniform2754.LightPackedDot

def revPrice (L : ℕ) (price : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < L then price (L - 1 - j) else 0

theorem conv_bound {L R C : ℕ} (a price : ℕ → ℕ)
    (ha : ∀ j, L ≤ j → a j = 0) (hp : ∀ j < L, price j ≤ C)
    (big : (∑ j ∈ range L, a j) * C < R) (n : ℕ) :
    conv a (revPrice L price) n < R := by
  unfold conv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine lt_of_le_of_lt ?_ big
  rw [sum_mul]
  have grow : (∑ j ∈ range L, a j * C) = ∑ j ∈ range (L+n+1), a j * C := by
    refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
    rw [ha j (by simpa using hj), zero_mul]
  rw [grow]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (show n+1 ≤ L+n+1 by omega))
    (fun _ _ _ => Nat.zero_le _)) ?_
  refine sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
  unfold revPrice
  split
  · exact hp _ (by omega)
  · exact Nat.zero_le _

theorem extract {L R C : ℕ} (hL : 0 < L) (a price : ℕ → ℕ)
    (ha : ∀ j, L ≤ j → a j = 0) (hp : ∀ j < L, price j ≤ C)
    (big : (∑ j ∈ range L, a j) * C < R) :
    unpack R (encode R L a * encode R L (revPrice L price)) (L-1) =
      ∑ j ∈ range L, a j * price j := by
  have hz : ∀ j, L * 1 ≤ j → revPrice L price j = 0 := by
    intro j hj
    rw [revPrice, if_neg (by omega)]
  have h := dot_digit R L 1 (by omega) hL a (revPrice L price) ha hz
    (conv_bound a price ha hp big) 0 (by decide)
  simp only [mul_one, mul_zero, zero_add, add_zero] at h
  rw [h]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [revPrice, if_pos (by omega), show L-1-(L-1-j) = j by omega]

end Uniform2754.LightDigitDot

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
namespace Sources
open _root_.Uniform2754.LightDigitDot _root_.Alias29.Radix

def digitLane (i : Fin 3) (q : ℕ) (w : Window) (x : ℕ) :=
  if x < (q+1)^2 ∧ w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then
    JoinedAge.Gate.word (den (Event.width i) 7) (num (Event.width i) 7) q
      w.k w.x w.y w.z w.ty w.tz x
  else 0

theorem of_packed_digit {i : Fin 3} {q : ℕ} {h j : Bool} {w : Window} {limit : ℕ}
    (R scale C : ℕ) (price : ℕ → ℕ) (hs : 0 < scale)
    (tariff : ∀ x < (q+1)^2, w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q →
      digitTariff i q h j w x * scale ≤ price x * digitDen q w x)
    (hp : ∀ x < (q+1)^2, price x ≤ C)
    (big : (∑ x ∈ range ((q+1)^2), digitLane i q w x) * C < R)
    (check : 2^144 * _root_.Alias29.Radix.unpack R
      (_root_.Alias29.Radix.encode R ((q+1)^2) (digitLane i q w) * _root_.Alias29.Radix.encode R ((q+1)^2) (revPrice ((q+1)^2) price))
      ((q+1)^2 - 1) ≤ limit * scale) :
    DigitRows i q h j w limit := by
  refine ⟨scale, price, hs, tariff, ?_⟩
  have zero : ∀ x, (q+1)^2 ≤ x → digitLane i q w x = 0 := by
    intro x hx
    simp [digitLane, Nat.not_lt.mpr hx]
  rw [extract (by positivity) _ _ zero hp big] at check
  refine le_trans (Nat.mul_le_mul_left _ (le_of_eq (sum_congr rfl ?_))) check
  intro x hx
  simp only [digitLane, mem_range.mp hx, true_and, JoinedAge.Gate.word_eq, digitArrival]
  rw [ite_mul, zero_mul]

#print axioms of_packed_digit
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
