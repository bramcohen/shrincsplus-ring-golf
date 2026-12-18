import PrefixEight
import PrefixUnion
namespace Short2755.Primary.RootGame.PrefixMean
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 10000
variable {I : Type} [Fintype I] {μ : Law I} {q : ℕ} (a : FactorialCount μ q)
    (flag : I → ℕ → Prop)
theorem markShort (lo : 380688 ≤ q) (hi : q ≤ 2^48)
    (avg : μ.ev (marks flag 8) ≤ 8*(((q:ℚ)+1024)*16*(1/2/scale)/(2^40+1024))) :
    μ.ev (terminalCost a.n tightG (share a flag)) ≤ q*firstFee := by
  have pt (i : I) : terminalCost a.n tightG (share a flag) i ≤
      2*marks flag 8 i + 2*((a.n i).choose 8:ℚ) := by
    have m := markPos flag 8 i
    unfold terminalCost
    by_cases h : 8 ≤ a.n i
    · have b : (1:ℚ) ≤ (a.n i).choose 8 := by exact_mod_cast Nat.choose_pos h
      have two : terminalCost a.n tightG (share a flag) i ≤ 2 := by
        unfold terminalCost
        split
        · norm_num
        have pos : 0 < (a.n i:ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h)
        unfold share
        split
        · rw [mul_assoc,mul_one_div,div_self pos.ne',mul_one]
        · norm_num
      exact two.trans (le_add_of_nonneg_of_le (mul_nonneg (by norm_num) m)
        (le_mul_of_one_le_right (by norm_num) b))
    · rw [if_neg (show ¬tightG.cap < a.n i by change ¬1024 < a.n i; omega)]
      exact le_add_of_le_of_nonneg (markPaid a flag 8 i (by omega)) (by positivity)
  apply (mono μ pt).trans
  rw [add,mul,mul]
  have t : (380688:ℚ) ≤ q := by exact_mod_cast lo
  have delta : 0 ≤ firstFee-16*16*(1/2/scale)/(2^40+1024) := by decide +kernel
  have lim : 16*((380688+1024)*16*(1/2/scale)/(2^40+1024))+2*(1/2^344) ≤
      380688*firstFee := by decide +kernel
  linarith only [avg,eight a hi,lim,mul_le_mul_of_nonneg_right t delta]

#print axioms markShort
end
end Short2755.Primary.RootGame.PrefixMean
