import Uniform2754LateProductDotRaw
import Alias29Radix

namespace Uniform2754.LateProduct.Dot
open Finset
set_option maxHeartbeats 1200000

theorem digits_sum (f : ℕ → ℕ) (m : ℕ) :
    Raw.digits f m = ∑ r ∈ range m, f r := by
  induction m with
  | zero => simp [Raw.digits]
  | succ m ih => rw [Raw.digits, ih, sum_range_succ]

private theorem read_eq (b x r : ℕ) :
    Alias29.Radix.unpack b x r = x / b^r % b := by
  induction r generalizing x with
  | zero => simp [Alias29.Radix.unpack]
  | succ r ih => rw [Alias29.Radix.unpack, ih, Nat.div_div_eq_div_mul, pow_succ']

theorem pack_get {m W : ℕ} {f : ℕ → ℕ} (ok : pack m f = some W)
    (r : ℕ) (hr : r < m) : W / base^r % base = f r := by
  unfold pack at ok
  split at ok
  · rename_i h
    have fit : ∀ a < m, f a < base := by
      simpa only [List.all_eq_true, List.mem_range, decide_eq_true_eq] using h
    rw [← Option.some.inj ok, digits_sum, ← read_eq]
    exact Alias29.Radix.extract base (by unfold base; positivity) m f fit r hr
  · contradiction

theorem dot_get {n u b k X P W : ℕ} {i : Bool} {C : Bool → ℕ}
    (ok : dot n u b k i X P C = some W) {e l : ℕ} (h : k+e+l ≤ n) :
    W / base^(e+(n-k+1)*l) % base = cell u b k e l i X P C := by
  let w := n-k+1
  have he : e < w := by unfold w; omega
  have hl : l+1 ≤ w := by unfold w; omega
  have hr : e+w*l < w*w := calc
    _ < w + w*l := Nat.add_lt_add_right he _
    _ = w*(l+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left w hl
  have a := pack_get (m := w*w) (f := entry u b k w i X P C) ok _ hr
  rw [a, entry, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt he, zero_add,
    if_pos (show e+l < w by unfold w; omega)]

theorem ceil_le (a d : ℕ) (hd : 0 < d) : a ≤ (a+d-1) / d * d := by
  have z := Nat.mod_add_div (a+d-1) d
  rw [Nat.mul_comm d] at z
  have m := Nat.mod_lt (a+d-1) hd
  omega

end Uniform2754.LateProduct.Dot
