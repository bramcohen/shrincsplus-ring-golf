import RetainProducts2752
import WarmDigits2752
import Mathlib.Data.Nat.Choose.Basic

namespace RetainPacked2752.Products
open WarmDigits2752 Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem add_eq (f : ℕ → ℕ) (m : ℕ) : add f m = ∑ j ∈ range m, f j := by
  induction m with
  | zero => simp [add]
  | succ m ih => rw [add, ih, sum_range_succ]

def pad (f : ℕ → ℕ) (m i : ℕ) := if i < m then f i else 0

theorem pad_le (f : ℕ → ℕ) (m i : ℕ) : pad f m i ≤ add f m := by
  rw [add_eq, pad]
  split
  · exact single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.mpr ‹i < m›)
  · exact Nat.zero_le _

theorem sum_pad (f : ℕ → ℕ) (m k : ℕ) :
    ∑ j ∈ range k, pad f m j ≤ add f m := by
  rw [add_eq]
  by_cases h : m ≤ k
  · apply le_of_eq
    calc
      _ = ∑ j ∈ range m, pad f m j := by
        symm
        apply sum_subset (range_mono h)
        intro j _ hj
        simp only [pad, if_neg (mt mem_range.mpr hj)]
      _ = _ := sum_congr rfl fun j hj => if_pos (mem_range.mp hj)
  · calc
      _ = ∑ j ∈ range k, f j := sum_congr rfl fun j hj =>
          if_pos (lt_of_lt_of_le (mem_range.mp hj) (Nat.le_of_not_ge h))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_of_not_ge h))
        (fun _ _ _ => Nat.zero_le _)

theorem read_word (f : ℕ → ℕ) (b m : ℕ) (h : add f m < 2^b) (i : ℕ) :
    digit (word b f m) b i = pad f m i := by
  have eq : word b f m = ∑ j ∈ range m, pad f m j * 2^(b*j) := by
    rw [word, add_eq]
    exact sum_congr rfl fun j hj => by rw [pad, if_pos (mem_range.mp hj)]
  rw [eq, digit_sum _ _ _ _ (fun t _ => lt_of_le_of_lt (pad_le f m t) h)]
  split
  · rfl
  · symm
    exact if_neg ‹¬ i < m›

theorem product_eq (f g : ℕ → ℕ) (m n i : ℕ) :
    product f g m n i =
      ∑ j ∈ range (i+1), pad f m j * pad g n (i-j) := by
  let b := stride f g m n
  have hb : (add f m + 1) * (add g n + 1) < 2^b := Nat.lt_log2_self
  simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one] at hb
  have hf := read_word f b m (by omega)
  have hg := read_word g b n (by omega)
  change digit (word b f m * word b g n) b i = _
  rw [mul_digit]
  · simp only [hf, hg]
  · intro t _
    simp only [hf, hg]
    calc
      _ ≤ ∑ j ∈ range (t+1), pad f m j * add g n :=
        sum_le_sum fun j _ => Nat.mul_le_mul_left _ (pad_le g n (t-j))
      _ ≤ add f m * add g n := by
        rw [← sum_mul]
        exact Nat.mul_le_mul_right _ (sum_pad f m _)
      _ < 2^b := by omega

theorem corr_eq (d L : ℕ) (f g : ℕ → ℕ) (z : ℕ) (hz : z ≤ L) :
    corr d L f g z = ∑ j ∈ range (d+1), f j * g (z+j) := by
  unfold corr
  rw [product_eq, ← sum_range_reflect (fun j => f j * g (z+j)) (d+1)]
  let a := fun j => pad (fun i => f (d-i)) (d+1) j * pad g (d+L+1) (d+z-j)
  calc
    _ = ∑ j ∈ range (d+1), a j := by
      symm
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      simp only [mem_range] at hj
      simp only [a, pad, if_neg hj, zero_mul]
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      simp only [a, pad, if_pos hj', if_pos (show d+z-j < d+L+1 by omega)]
      rw [show d+z-j = z+(d-j) by omega]
      <;> rfl

private theorem factorial_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]

theorem scale_mul {L j : ℕ} (hj : j ≤ L) : scale L j * j.factorial = L.factorial := by
  rw [scale, factorial_eq, factorial_eq, Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj)]

theorem bin_factor {L n j : ℕ} (hn : n ≤ L) (hj : j ≤ n) :
    scale L j * scale L (n-j) = fact L * scale L n * n.choose j := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (n-j)))
  calc
    _ = (scale L j * j.factorial) * (scale L (n-j) * (n-j).factorial) := by ac_rfl
    _ = L.factorial * L.factorial := by rw [scale_mul (hj.trans hn), scale_mul (by omega)]
    _ = fact L * (scale L n * (n.choose j * j.factorial * (n-j).factorial)) := by
      rw [Nat.choose_mul_factorial_mul_factorial hj, scale_mul hn, factorial_eq]
    _ = _ := by ac_rfl

theorem bin_eq (L : ℕ) (w : ℕ → ℕ) (n : ℕ) (hn : n ≤ L) :
    bin L w n = ∑ j ∈ range (n+1), n.choose j * w j := by
  have pos : 0 < scale L n := by
    have h : 0 < scale L n * n.factorial := by rw [scale_mul hn]; exact Nat.factorial_pos _
    exact Nat.pos_of_mul_pos_right h
  have eq : product (fun j => scale L j * w j) (scale L) (L+1) (L+1) n =
      fact L * scale L n * ∑ j ∈ range (n+1), n.choose j * w j := by
    rw [product_eq, Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    simp only [pad, if_pos (show j < L+1 by omega), if_pos (show n-j < L+1 by omega)]
    rw [← mul_assoc, ← bin_factor hn hj']
    ac_rfl
  unfold bin
  rw [eq, Nat.mul_div_cancel_left _ (Nat.mul_pos (by rw [factorial_eq]; exact Nat.factorial_pos _) pos)]

end RetainPacked2752.Products
