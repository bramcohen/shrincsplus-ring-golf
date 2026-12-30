import HeavyRouteStops2752
import HeavyPackedPrice2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RouteDigits

open Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Uniform2754.HighSource

open Packed Fourth.Batch40
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
variable {p : Fin 44} {d : ℕ}

open JointPrice Reentry.Uniform2754.HighSource.LateCount
open _root_.Alias29.FastEnd

def tail (p : Fin 44) (n : ℕ) (z : Key) :=
  (∑ e ∈ Icc 11 n, atDegree (span p.val) e (fun _ => 1) * (2 * z.2.coeff n e)) *
    leafFactor n (p.val+1)

def rate (L : Book) (p : Fin 44) (n d : ℕ) (z : Key) :=
  if 40 ≤ p.val then
    z.2.coeff n d * (sizeFactor d * atDegree (span p.val) d (fun _ => 1) *
      read44 p.val n z.2.recent z.1 0 + sizeFactor d * carried p d 44 *
      read44 p.val n z.2.recent z.1 1)
  else if d < 11 then
    z.2.coeff n d * (offA p d * read40 L p.val n z.2.recent z.1 0 +
      carried p d 40 * read40 L p.val n z.2.recent z.1 1)
  else tail p n z

theorem rate_le (L : Book) (ok : L.valid) (hp : 36 ≤ p.val) {n : ℕ} (hn : n ≤ 45)
    (hd : d ∈ degrees p n) {z : Key} (hz : z ∈ cells n) :
    price p n d z ≤ rate L p n d z := by
  rw [quote_eq L ok hp hz]
  by_cases stop : 40 ≤ p.val
  · rw [degrees,if_pos stop,mem_Icc] at hd
    have a : 0 < d := by omega
    have b := hd.2.trans hn
    rw [quoteAt,rate,if_pos stop,if_pos stop]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (offB_le hp a b) (by simp only [read44]; positivity))
      (mul_le_mul_of_nonneg_right (carryB_le hp a b) (by simp only [read44]; positivity)))
      (z.2.coeffNN _ _)
  rw [quoteAt,rate,if_neg stop,if_neg stop]
  by_cases small : d < 11
  · rw [if_pos small,if_pos small]
    rw [degrees,if_neg stop] at hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    have a : 0 < i.val+3 := by omega
    have b : i.val+3 ≤ 45 := by omega
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (offA_le hp a b) (by simp only [read40]; positivity))
      (mul_le_mul_of_nonneg_right (carried_le hp (lt_of_not_ge stop) a b)
        (by simp only [read40]; positivity))) (z.2.coeffNN _ _)
  rw [if_neg small,if_neg small,priceTail,tail]
  refine mul_le_mul_of_nonneg_right (sum_le_sum ?_) (by unfold leafFactor; positivity)
  intro e he
  rw [mem_Icc] at he
  exact mul_le_mul_of_nonneg_right (constant_le (height hp) (by omega) (he.2.trans hn))
    (mul_nonneg (by norm_num) (z.2.coeffNN _ _))

#print axioms rate_le
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
