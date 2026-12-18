import ReserveCap
namespace Short2755.Primary.RootGame.Seventeen
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure AllRows Gain
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def pool : ℚ := 17/1000
def late : ℚ := 86/10000
def rest : ℚ := 2/1000
def cap (w : Row) := if w.cap = 1024 then pool else Flex.budget w

def first : Row := {tightG with lo:=380688, second:=tightG.second*(64/100), theta:=tightG.theta*(8/10)}
def risk := Gain.hazard tightG pool
def x := (first.lo:ℚ)*risk*(1+2*risk)
def v := floorQ+(1-l6 x)/first.lo
def costAt := biasFactor *
  (tier*(v+early131 first)+half131+Windows.residual/first.lo)+floorQ/first.lo

theorem firstNumbers :
    0 < first.lo ∧ 0 < first.theta ∧ pool ≤ Flex.budget tightG ∧
    0 ≤ risk ∧ risk ≤ 1/2 ∧ x ≤ 1 ∧ 3*Alt131.c ≤ 5*v ∧
    Primary.allowance*costAt ≤ 1/2^127 := by decide +kernel

theorem earlyRoom : (cutoff+2)*pool + 335/1000*(tightG.second*scale^2) ≤
    first.second*scale^2 := by decide +kernel

theorem valid (w : Row) (hw : w ∈ tightTable) (ne : w ≠ tightG) :
    cap w ≤ Flex.budget w ∧ 0 ≤ hazard w (cap w) ∧ hazard w (cap w) ≤ 1/2 ∧
    arg w (cap w) ≤ 1 ∧ 3*Alt131.c ≤ 5*rate w (cap w) ∧
    Primary.allowance*bill w (rate w (cap w)) ≤ Reserve.targetRate/2^127 := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (ne rfl)
  all_goals decide +kernel

theorem capacity (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    Reserve.center w r * pool + (Reserve.core w r-Reserve.center w r)*late +
      (r-Reserve.core w r)*rest ≤ cap w := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
#print axioms firstNumbers
#print axioms earlyRoom
#print axioms valid
#print axioms capacity
end
end Short2755.Primary.RootGame.Seventeen
