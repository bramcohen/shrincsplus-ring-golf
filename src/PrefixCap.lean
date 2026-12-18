import PrefixLimit
namespace Short2755.Primary.RootGame.PrefixMean
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def pool : ℚ := 197/10000
def late : ℚ := 11/1000
def rest : ℚ := 3/1000
def limit (w : Row) (r : ℚ) :=
  Reserve.center w r * pool + (Reserve.core w r-Reserve.center w r)*late +
    (r-Reserve.core w r)*rest
def start (w : Row) := if w.cap = 1024 then Seventeen.first else w
def risk (w : Row) (r : ℚ) := Gain.hazard w (limit w r)
def x (w : Row) (r : ℚ) := ((start w).lo:ℚ)*risk w r*(1+2*risk w r)
def v (w : Row) (r : ℚ) := floorQ+(1-l6 (x w r))/(start w).lo
def costAt (w : Row) (r : ℚ) := biasFactor *
  (tier*(v w r+fee w)+half131+Windows.residual/(start w).lo)+floorQ/(start w).lo

theorem valid (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    0 < (start w).lo ∧ (start w).lo ≤ w.lo ∧ 0 ≤ risk w r ∧ risk w r ≤ 1/2 ∧
    x w r ≤ 1 ∧ 3*Alt131.c ≤ 5*v w r ∧
    Primary.allowance*costAt w r ≤ 1/2^127 := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
#print axioms valid
end
end Short2755.Primary.RootGame.PrefixMean
