import MomentFundHeadroom

namespace Short2755.Primary.RootGame.Alias29
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000

/-- Upper limit for the joint bill. The fire term remains outside the pooled ledger. -/
def ceiling (r : ℚ) := (22400*r + 3200*(r*r-r))/10^6
def center : ℚ := base - width
theorem schedule (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    1 ≤ r ∧ r ≤ 3114/1000 ∧
    ceiling r + shift width center + Cap.F w * 2^127 ≤ Headroom.room w r := by
  rw [Headroom.exactRoom]
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem poolCost {r a b : ℚ} (hr : 1 ≤ r) (sum : a + b ≤ 22400) (high : b ≤ 3200) :
    (r*a + r*r*b)/10^6 ≤ ceiling r := by
  unfold ceiling
  have pos := mul_nonneg (zero_le_one.trans hr) (sub_nonneg.mpr hr)
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left sum (zero_le_one.trans hr),
    mul_le_mul_of_nonneg_left high pos]

theorem centerOK : (3114/1000:ℚ)*40000/10^6 ≤ center := by decide +kernel
#print axioms schedule
#print axioms poolCost
end
end Short2755.Primary.RootGame.Alias29
