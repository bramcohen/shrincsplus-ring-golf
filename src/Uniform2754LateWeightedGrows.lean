import Uniform2754LateWeightedCollapse

/-! Scalar and additive closure of the geometric estimate after thinning. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


def Grows (R : ℚ) (f : ℕ → ℕ → ℚ) :=
  ∀ k ≥ 5, mix k (f k) ≤ R^(k-5) * mix 5 (f 5)

variable {R φ r : ℚ} {f g : ℕ → ℕ → ℚ}

theorem Grows.congr (h : Grows R f) (e : ∀ k ≥ 5, ∀ i ≤ k, f k i = g k i) :
    Grows R g := by
  intro k hk
  rw [←mix_congr k (e k hk),←mix_congr 5 (e 5 le_rfl)]
  exact h k hk

theorem Grows.scale (h : Grows R f) {a : ℚ} (nn : 0 ≤ a) :
    Grows R (fun k i => a * f k i) := by
  intro k hk
  rw [mix_mul,mix_mul,mul_left_comm (R^(k-5))]
  exact mul_le_mul_of_nonneg_left (h k hk) nn

theorem Grows.add (hf : Grows R f) (hg : Grows R g) :
    Grows R (fun k i => f k i + g k i) := by
  intro k hk
  rw [mix_add,mix_add,mul_add]
  exact add_le_add (hf k hk) (hg k hk)

theorem mix_last (k : ℕ) (f : ℕ → ℚ) :
    mix k (fun i => if i = k then f i else 0) = f k := by
  rw [mix,list_sum,Finset.sum_eq_single_of_mem k (by simp)]
  · simp [choose_eq]
  · intro i _ ne
    simp [ne]

def averaged (φ : ℚ) (c : ℕ) (v : ℕ → ℚ) (k i : ℕ) :=
  φ^(k-i) * v (c+i) / 2^k

theorem Growth.averaged_bound {v : ℕ → ℚ} (h : Growth φ r v) (p : 0 ≤ φ)
    (nn : ∀ i, 0 ≤ v i) (pos : 0 ≤ R) (cap : φ+r ≤ 2*R) (c : ℕ) :
    Grows R (averaged φ c v) := by
  intro k hk
  unfold averaged
  rw [mix_thin,mix_thin]
  exact h.bound p nn pos cap k hk c

theorem Growth.last_bound {v : ℕ → ℚ} (h : Growth φ r v) (p : 0 ≤ φ)
    (nn : ∀ i, 0 ≤ v i) (pos : 0 ≤ R) (cap : φ+r ≤ 2*R) (c : ℕ) :
    Grows R (fun k i => if i = k then averaged φ c v k i else 0) := by
  intro k hk
  rw [mix_last,mix_last]
  simp only [averaged,Nat.sub_self,pow_zero,one_mul]
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show k+1-5=k-5+1 by omega,pow_succ' R,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih pos)
    rw [pow_succ]
    have hh := (h.tail (c+k) (by omega)).trans
      (mul_le_mul_of_nonneg_right (by linarith : r ≤ 2*R) (nn (c+k)))
    rw [←Nat.add_assoc]
    exact (div_le_div_of_nonneg_right hh (by positivity : (0:ℚ) ≤ 2^k*2)).trans_eq (by ring)

#print axioms Growth.last_bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
