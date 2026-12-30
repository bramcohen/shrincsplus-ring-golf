import RetainRankOutput2752

/-! Recombine 590-bit input limbs at the survivor digits. -/
namespace RetainPacked2752.RankLimbs
open Finset RetainBatch2752 WarmDigits2752 RankDot
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2048

def count (n : ℕ) (V : Vec) := (add V (n+1)).log2 / 590 + 1
def part (V : Vec) (j : ℕ) : Vec := fun e => read 590 j (V e)

theorem restore (n : ℕ) (V : Vec) (e : ℕ) (he : e ≤ n) :
    (∑ j ∈ range (count n V), part V j e * 2^(590*j)) = V e := by
  have h := Products.pad_le V (n+1) e
  rw [Products.pad, if_pos (by omega : e < n+1)] at h
  have lt : V e < 2^(590*count n V) := by
    refine lt_of_le_of_lt h (lt_of_lt_of_le Nat.lt_log2_self ?_)
    apply Nat.pow_le_pow_right (by decide)
    unfold count
    omega
  simp only [part, read, ← digit_pow, ← cut_eq_sum, cut_eq, Nat.mod_eq_of_lt lt]

theorem dot_eq (n : ℕ) (P V : Vec) :
    (∑ j ∈ range (count n V), 2^(590*j) * dot P (part V j) (n+1)) =
      dot P V (n+1) := by
  simp only [dot, Products.add_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  conv_rhs => rw [← restore n V e (Nat.le_of_lt_succ (mem_range.mp he)), sum_mul]
  exact sum_congr rfl fun j _ => by ac_rfl

def fuse (q c : ℕ) (w : State) (K : ℕ) (A : ℕ → ℕ) (h : Bool) (t : Fin 4) :=
  scatter c (dest q c w h t)
    (fun s => add (fun j => (read 1363 s (A j)) <<< (590*j)) K)

theorem fuse_eq (F : Price) (q c : ℕ) (w : State) (K : ℕ) (A : ℕ → ℕ)
    (h : Bool) (t : Fin 4) :
    value (priceAt F) (fuse q c w K A h t) =
      ∑ j ∈ range K, 2^(590*j) * value (priceAt F) (emitTag q c w h t (A j)) := by
  simp only [fuse, scatter_eq, Products.add_eq, Nat.shiftLeft_eq, sum_mul, tag_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
  ac_rfl

def emitAll (q c : ℕ) (w : State) (M K : ℕ) (A : ℕ → Bool → Fin 4 → ℕ) :=
  let lane := fun h =>
    let f := fun t => fuse q c w K (fun j => A j h t) h t
    f 0 ++ f 1 ++ f 2 ++ f 3
  scale M (lane true ++ lane false)

theorem emitAll_eq (F : Price) (q c : ℕ) (w : State) (M K : ℕ) (A : ℕ → Bool → Fin 4 → ℕ) :
    value (priceAt F) (emitAll q c w M K A) =
      ∑ j ∈ range K, 2^(590*j) * value (priceAt F) (emit q c w M (A j)) := by
  simp only [emitAll, emit, scale_eq, append_eq, fuse_eq]
  simp only [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.mul_left_comm (2^(590*j)) M]
  simp only [Nat.mul_add]

end RetainPacked2752.RankLimbs
