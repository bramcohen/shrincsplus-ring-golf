import RootFundCore
import MomentHeadroom
namespace Short2755.Primary.RootGame.Alias29
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000
def ceiling (r : ℚ) := (22400*r + 3200*(r*r-r))/10^6
def center : ℚ := base - width
theorem schedule (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
  1 ≤ r ∧ r ≤ 3114/1000 ∧
  ceiling r + shift width center + Cap.F w * 2^127 ≤ Headroom.room w r := by
 rw [Headroom.exactRoom]
 simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
 rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
#print axioms schedule
end
end Short2755.Primary.RootGame.Alias29
