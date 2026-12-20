import Uniform2754SmallSelect
import Mathlib.Algebra.BigOperators.Field
namespace Uniform2754.Small
open Finset
noncomputable section
set_option maxHeartbeats 1400000

/-- Interpolate after combining all the duration bins. The zero-width case
is literally the first endpoint, so no division is needed for that case. -/
def blend (m w : ℕ) (a b : ℚ) : ℚ :=
  if m=0 then a else (((m-w:ℕ):ℚ)*a + w*b)/m

theorem blend_chord {f : ℕ → ℚ} {n m w : ℕ} (cv : ConvexRow f n)
    (hw : w ≤ m) (hm : m ≤ n) {a b : ℚ} (lo : f 0 ≤ a) (hi : f m ≤ b) :
    f w ≤ blend m w a b := by
  unfold blend
  split
  · have : w=0 := by omega
    simpa [this]
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact (chord cv hw hm).trans (add_le_add
      (mul_le_mul_of_nonneg_left lo (by positivity))
      (mul_le_mul_of_nonneg_left hi (by positivity)))

variable {ι : Type} {m w : ℕ}

theorem blend_sum (s : Finset ι) (p f g : ι → ℚ) :
    ∑ i ∈ s, p i * blend m w (f i) (g i) =
    blend m w (∑ i ∈ s, p i * f i) (∑ i ∈ s, p i * g i) := by
  by_cases hm : m = 0
  · simp [blend,hm]
  simp only [blend, if_neg hm,mul_div_assoc', ←sum_div, mul_add, sum_add_distrib, mul_sum]
  congr 2
  all_goals apply sum_congr rfl; intros; ring

theorem blend_mono {a b c d : ℚ} (low : a ≤ c) (high : b ≤ d) :
    blend m w a b ≤ blend m w c d := by
  unfold blend
  split
  · exact low
  · exact div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left low (by positivity))
      (mul_le_mul_of_nonneg_left high (by positivity))) (by positivity)

/-- One pair of contracted sums bounds every physical peak, even when
different slots attain the two endpoint maxima. -/
theorem contract (s : Finset ι) (p f g v : ι → ℚ) {a b : ℚ}
    (pos : ∀ i ∈ s, 0 ≤ p i) (upper : ∀ i ∈ s, v i ≤ blend m w (f i) (g i))
    (lo : ∑ i ∈ s, p i * f i ≤ a) (hi : ∑ i ∈ s, p i * g i ≤ b) :
    ∑ i ∈ s, p i * v i ≤ blend m w a b := by
  apply le_trans (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (upper i hi) (pos i hi)))
  rw [blend_sum]
  exact blend_mono lo hi

/-- Common endpoint across every duration split and every survivor count. -/
theorem destination {q S k x y h t l i a b : ℕ}
    (balance : i+a+b=k+t+l) (hl : l ≤ h) (live : k+t+x+y+h ≤ min S q) :
    min (S-i-(y+b)-a-x) (q-i-(y+b)-a-x) = min S q-k-x-y-t-l ∧
    h-l ≤ min S q-k-x-y-t-l := by omega

def row (n h N : ℕ) (r rW rH c d : ℚ) (z : ℕ → ℚ) (price : ℕ → ℕ → ℚ)
    (weight : ℕ → ℚ) (w : ℕ) :=
  selected r rH N (h+w) z +
  (∑ l ∈ range (h+1), weight l * selected r rW n w (price l)) + (c+d*w)

theorem row_convex {n h N : ℕ} {r rW rH c d : ℚ} {z : ℕ → ℚ}
    {price : ℕ → ℕ → ℚ} {weight : ℕ → ℚ}
    (fit : h+n ≤ N) (rr : 0 ≤ r) (rw : 0 ≤ rW) (rh : 0 ≤ rH)
    (oz : ∀ i, 0 ≤ z i) (op : ∀ l, ∀ i, 0 ≤ price l i) (ow : ∀ l, 0 ≤ weight l) :
    ConvexRow (row n h N r rW rH c d z price weight) n :=
  ((overflow_convex rr rh fit oz).add (ConvexRow.mix (range (h+1)) weight
    (fun l w => selected r rW n w (price l)) (fun l _ => ow l)
    (fun l _ => selected_convex rr rw n (op l)))).add (ConvexRow.affine c d)

#print axioms contract
#print axioms row_convex
#print axioms destination
end
end Uniform2754.Small
