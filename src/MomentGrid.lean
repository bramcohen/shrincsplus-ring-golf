import PrefixCap
import MomentBound
import NetCap
namespace Short2755.Primary.RootGame.Moment
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open _root_.Short2755.Primary.Grid.Join.Measure
open PrefixMean (start)
def width : ℚ := 78/100
def firstCap : ℚ := 195/1000
def flexCap : ℚ := 210/1000
def pool : ℚ := 1965/100000
def firstOK : Prop :=
  RootInactive.both tightG id ≤ flexCap ∧
  ∀ w ∈ tightTable, RootInactive.both w id ≤ RootInactive.room w
def avg (r : ℚ) := max (base-width) (r*flexCap)
def limit (w : Row) (r : ℚ) :=
  r*pool + shift width (avg r) + (acc*Cap.U w + Cap.F w)*2^127
def risk (w : Row) (r : ℚ) := Alt131.c + limit w r/2^127 - floorQ
def x (w : Row) (r : ℚ) := ((start w).lo:ℚ)*risk w r*(1+2*risk w r)
def v (w : Row) (r : ℚ) := floorQ+(1-l6 (x w r))/(start w).lo
def costAt (w : Row) (r : ℚ) := biasFactor *
  (tier*(v w r+PrefixMean.fee w)+half131+Windows.residual/(start w).lo)+floorQ/(start w).lo

theorem valid (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    0 < (start w).lo ∧ (start w).lo ≤ w.lo ∧ 0 ≤ risk w r ∧ risk w r ≤ 1/2 ∧
    x w r ≤ 1 ∧ 3*Alt131.c ≤ 5*v w r ∧
    Primary.allowance*costAt w r ≤ 1/2^127 := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
#print axioms valid
end
end Short2755.Primary.RootGame.Moment
