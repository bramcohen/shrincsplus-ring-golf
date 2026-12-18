import Uniform2754DrawPrice
import Alias29Fund
namespace Short2755.Primary.RootGame.Alias29.Draw2754
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000

def cutoff : ℚ := ratio * Moment.width
def meanCap (r : ℚ) := max (base - cutoff) (r*40000/10^6)
def cap : ℚ := 22451
def pooled (r : ℚ) := (cap*r + 3200*(r*r-r))/10^6
def normalizer : ℚ := acceptance * 2^127

def available (w : Row) (r : ℚ) := pooled r + shift cutoff (meanCap r) + Cap.F w * 2^127

theorem windowSchedule (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    1 ≤ r ∧ r ≤ 3114/1000 ∧
    (r*40000/10^6 + pooled r)/2^127 + Cap.F w ≤ (acceptance/2)*(1/2/normalizer) ∧
    r*40000 + r*r*3200 + 1 ≤ 160000 := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem poolCost {r a b : ℚ} (hr : 1 ≤ r) (sum : a + b ≤ cap) (high : b ≤ 3200) :
    (r*a + r*r*b)/10^6 ≤ pooled r := by
  unfold pooled
  have pos := mul_nonneg (zero_le_one.trans hr) (sub_nonneg.mpr hr)
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left sum (zero_le_one.trans hr),
    mul_le_mul_of_nonneg_left high pos]

theorem window {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (μ : Law I) (x : J → I → ℚ) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ 3200)
    (nn : ∀ j i, 0 ≤ x j i) (mean : μ.ev (sumAt x) ≤ r*40000/10^6)
    (joint : pairs μ (lit cutoff x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit cutoff x)))^2)
    (mx other : I → ℚ) (z : ℚ)
    (point : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i)
    (regular : μ.ev (bill cutoff x) + z ≤ r*a/10^6)
    (heavy : μ.ev other ≤ r*r*d/10^6/2^127 + Cap.F w) :
    μ.ev mx ≤ Alt131.c + available w r/2^127 := by
  obtain ⟨lo,_,_,_⟩ := windowSchedule w r h
  have limit := poolCost lo total hd
  have bound : μ.ev (sumAt x) ≤ meanCap r := mean.trans (le_max_right _ _)
  apply (measured μ cutoff x (by decide +kernel) nn (meanCap r) bound joint mx other z point).trans
  unfold available
  linarith only [regular,heavy,limit]
#print axioms windowSchedule
#print axioms window
end
end Short2755.Primary.RootGame.Alias29.Draw2754
