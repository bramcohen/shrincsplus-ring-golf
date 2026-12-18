import ReserveCap
import TerminalBridge
namespace Short2755.Primary.RootGame.Small
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open Gain
noncomputable section
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def first : Row := {tightG with lo:=380688, hi:=761375}
def budget : ℚ := 16300/10^6
def risk := Gain.hazard tightG budget
def x := (first.lo:ℚ)*risk*(1+2*risk)
def v := floorQ+(1-l6 x)/first.lo
def costAt := biasFactor *
  (tier*(v+early131 first)+half131+Windows.residual/first.lo)+floorQ/first.lo

theorem windowOK : 0 < first.lo ∧ 0 < first.theta ∧ first.hi ≤ tightG.hi := by decide +kernel
theorem smallNumbers :
    budget ≤ Flex.budget tightG ∧ 0 ≤ risk ∧ risk ≤ 1/2 ∧ x ≤ 1 ∧
    3*Alt131.c ≤ 5*v ∧ Primary.allowance*costAt ≤ 1/2^127 := by decide +kernel
#print axioms windowOK
#print axioms smallNumbers
end
end Short2755.Primary.RootGame.Small
