import PrefixPhysical
namespace Short2755.Primary.RootGame.PrefixMean
open Windows Distinct CountCert Finset FitsCert RateAudit ShrincsGolfCandidate.CodeW HighTail
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000

def average (a : Bad) (m : ℕ) := (draw a).ev fun j =>
  single ((draw a).wt j) (fun n => hits (full (cls j)) n []) m 0

theorem zeroLess {p : ℚ} (lo : 0 ≤ p) (hi : p ≤ 1) (k : Fin 3) (m : ℕ) :
    0 ≤ single p (fun n => hits (full k) n []) m 0 := by
  induction m with
  | zero => exact (empty k).ge
  | succ n ih =>
    rw [single]
    linarith only [ih,mul_le_mul_of_nonneg_left (rises lo hi (increasing k) n 0) lo]

theorem folded (a : Bad) (m n : ℕ) (le : m ≤ n) (ub : n ≤ 2^40+71761947897) :
    n * average a m ≤ m * 16 * average a n := by
  unfold average Law.ev
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  dsimp only
  rw [mul_left_comm _ ((draw a).wt j),mul_left_comm ((m:ℚ)*16) ((draw a).wt j)]
  by_cases mem : j ∈ live a
  · apply mul_le_mul_of_nonneg_left _ ((draw a).pos j)
    have e : (draw a).wt j = rate (weight a) (cls j) := if_pos mem
    rw [e]
    have hl : (Zm:ℚ) ≤ weight a := by exact_mod_cast (liveMass a).1
    have hu : (weight a:ℚ) ≤ Z := by exact_mod_cast (liveMass a).2
    obtain ⟨safe,lb,_,_⟩ := control hl hu (cls j)
    have freq : ∀ k : Fin 3, 0 < rate Z k ∧
        1 + ((2^40+71761947897:ℕ):ℚ)*rate Zm k ≤ 16 := by decide +kernel
    have pos := (freq _).1.trans_le lb
    have h := safe.hi.trans (by norm_num : (1:ℚ)/2 ≤ 1)
    have factor : 1 + (n:ℚ)*rate (weight a) (cls j) ≤ 16 := by
      refine le_trans ?_ (freq (cls j)).2
      apply add_le_add le_rfl
      apply mul_le_mul (by exact_mod_cast ub) _ pos.le (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by decide +kernel) hl
    exact (thin h (f:=fun i => hits (full (cls j)) i []) (empty _) (increasing _) pos le).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left factor (by positivity))
        (zeroLess pos.le h _ _))
  · have e : (draw a).wt j = 0 := if_neg mem
    rw [e,zero_mul,zero_mul]
#print axioms folded
end
end Short2755.Primary.RootGame.PrefixMean
