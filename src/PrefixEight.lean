import PrefixFold
import SeventeenCap
import RootEarlyFM
namespace Short2755.Primary.RootGame.PrefixMean
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 10000

variable {I : Type} [Fintype I] {μ : Law I} {q : ℕ}

theorem eight (a : FactorialCount μ q) (h : q ≤ 2^48) :
    μ.ev (fun i => ((a.n i).choose 8 : ℚ)) ≤ 1/2^344 := by
  apply (a.moments 8).trans
  have u : (q.choose 8:ℚ) ≤ (q:ℚ)^8 / (Nat.factorial 8:ℕ) := Nat.choose_le_pow_div 8 q
  have t : (q:ℚ) ≤ 2^48 := by exact_mod_cast h
  apply (mul_le_mul_of_nonneg_right (u.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) t 8) (by positivity))) (by positivity : 0 ≤ s^8)).trans
  decide +kernel

def firstFee : ℚ := (1/40000)/2^127

theorem short (a : FactorialCount μ q) (lo : 380688 ≤ q) (hi : q ≤ 2^48)
    (z : I → ℚ) (nn : ∀ i, 0 ≤ z i) (unit : ∀ i, z i ≤ 1)
    (avg : μ.ev z ≤ ((q:ℚ)+1024)*16*(1/2/scale)/(2^40+1024)) :
    μ.ev (terminalCost a.n tightG z) ≤ q*firstFee := by
  have pt (i : I) : terminalCost a.n tightG z i ≤
      16*z i + 2048*((a.n i).choose 8:ℚ) := by
    have k : tightG.cap = 1024 := rfl
    unfold terminalCost
    rw [k]
    by_cases h : 8 ≤ a.n i
    · have b : (1:ℚ) ≤ (a.n i).choose 8 := by exact_mod_cast Nat.choose_pos h
      split
      · linarith only [b,nn i]
      next l =>
        have lim : (a.n i:ℚ) ≤ 1024 := by exact_mod_cast Nat.le_of_not_lt l
        linarith only [b,nn i,mul_le_mul lim (unit i) (nn i) (by norm_num : (0:ℚ) ≤ 1024)]
    · rw [if_neg (by omega)]
      have b : (a.n i:ℚ) ≤ 8 := by exact_mod_cast (by omega : a.n i ≤ 8)
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by linarith) (nn i)) (by positivity)
  apply (mono μ pt).trans
  rw [add,mul,mul]
  have t : (380688:ℚ) ≤ q := by exact_mod_cast lo
  have delta : 0 ≤ firstFee-16*16*(1/2/scale)/(2^40+1024) := by decide +kernel
  have lim : 16*((380688+1024)*16*(1/2/scale)/(2^40+1024))+2048*(1/2^344) ≤
      380688*firstFee := by decide +kernel
  linarith only [avg,eight a hi,lim,mul_le_mul_of_nonneg_right t delta]
#print axioms short
end
end Short2755.Primary.RootGame.PrefixMean
