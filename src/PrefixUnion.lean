import RootEarlyFM
namespace Short2755.Primary.RootGame.PrefixMean
open Windows RateAudit Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option exponentiation.threshold 10000
variable {I : Type} [Fintype I] {μ : Law I} {q : ℕ} (a : FactorialCount μ q)
    (flag : I → ℕ → Prop)

def marks (m : ℕ) (i : I) := ∑ k ∈ range m, if flag i k then (1:ℚ) else 0
def share (i : I) := if ∃ k < a.n i, flag i k then (1:ℚ)/a.n i else 0

omit [Fintype I] in
theorem markPos (m : ℕ) (i : I) : 0 ≤ marks flag m i :=
  Finset.sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

theorem markPaid (m : ℕ) (i : I) (h : a.n i ≤ m) :
    2*(a.n i:ℚ)*share a flag i ≤ 2*marks flag m i := by
  unfold share
  by_cases t : ∃ k < a.n i, flag i k
  · rw [if_pos t]
    obtain ⟨k,hk,e⟩ := t
    have pos : 0 < (a.n i:ℚ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
    have b : 1 ≤ marks flag m i := by
      have b := single_le_sum (s:=range m) (f:=fun j => if flag i j then (1:ℚ) else 0)
        (fun _ _ => ite_nonneg zero_le_one le_rfl) (mem_range.mpr (hk.trans_le h))
      rw [if_pos e] at b
      exact b
    rw [mul_assoc,mul_one_div,div_self pos.ne']
    exact mul_le_mul_of_nonneg_left b (by norm_num)
  · rw [if_neg t,mul_zero]
    exact mul_nonneg (by norm_num) (markPos flag m i)

#print axioms markPaid
end
end Short2755.Primary.RootGame.PrefixMean
