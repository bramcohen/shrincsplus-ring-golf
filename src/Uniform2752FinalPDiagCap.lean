import Uniform2752FinalPFunded

/-! Statement and proofs; built by the lead before landing.

Evaluation checks only; no declaration here is used by any other module. Follows pdiag: conjunct 7 (`Primary.allowance*cost <= 1/2^127`) of `Funded.valid` is false at K = 5713, cap = 22451. Here: row `tightK` conjunct 7 and its negation at cap = 22451, and conjunct 7 for each of the nine rows (one example per row) at cap = 15000, 15500, 16000 with heavy = 3200, lin = 40000. The chain is the literal one of Uniform2752FinalPBisect with `rho`, `cap`, `heavy`, `lin` as parameters. A failing example reports its numbers and is a finding, not an error in a statement.

Hypotheses: none. Joint satisfiability: all statements are closed. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.DiagCap
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def availR (ρ cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ :=
  (cap*r + heavy*(r*r-r))/10^6 + shift (ρ * Moment.width : ℚ)
    (max (base - ρ * Moment.width) (r*lin/10^6)) + Cap.F w * 2^127
def riskR (ρ cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ := Alt131.c + availR ρ cap heavy lin w r/2^127 - floorQ
def xR (ρ cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ := ((PrefixMean.start w).lo:ℚ)*riskR ρ cap heavy lin w r*(1+2*riskR ρ cap heavy lin w r)
def vR (ρ cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ := floorQ+(1-l6 (xR ρ cap heavy lin w r))/(PrefixMean.start w).lo
def costR (ρ cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ := biasFactor *
  (tier*(vR ρ cap heavy lin w r+PrefixMean.fee w)+half131+Windows.residual/(PrefixMean.start w).lo)+floorQ/(PrefixMean.start w).lo

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.DiagD1
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def availR (ρ cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ :=
  (cap*r + heavy*(r*r-r))/10^6 + shift (ρ * Moment.width : ℚ)
    (max (base - ρ * Moment.width) (r*lin/10^6)) + Cap.F w * 2^127
def riskR (ρ cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ := Alt131.c + availR ρ cap heavy lin w r/2^127 - floorQ
def xR (ρ cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ := ((PrefixMean.start w).lo:ℚ)*riskR ρ cap heavy lin w r*(1+2*riskR ρ cap heavy lin w r)
def vR (ρ cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ := floorQ+(1-l6 (xR ρ cap heavy lin w r))/(PrefixMean.start w).lo
def costR (ρ cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ := biasFactor *
  (tier*(vR ρ cap heavy lin w r+PrefixMean.fee w)+half131+Windows.residual/(PrefixMean.start w).lo)+floorQ/(PrefixMean.start w).lo

-- ROW tightK conjunct 7, cap 22451
example : Primary.allowance*costR (5713/4002:ℚ) 22451 3200 40000 tightK (1222/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- ROW tightK negation of conjunct 7, cap 22451
example : ¬ (Primary.allowance*costR (5713/4002:ℚ) 22451 3200 40000 tightK (1222/1000:ℚ) ≤ 1/2^127) := by decide +kernel

-- cap 15000 row tightG conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15000 3200 40000 tightG (1:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15000 row tightH conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15000 3200 40000 tightH (1011/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15000 row tightI conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15000 3200 40000 tightI (1035/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15000 row tightJ conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15000 3200 40000 tightJ (1093/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15000 row tightK conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15000 3200 40000 tightK (1222/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15000 row tightL conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15000 3200 40000 tightL (1464/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15000 row tightM conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15000 3200 40000 tightM (1884/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15000 row tightN conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15000 3200 40000 tightN (2425/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15000 row tightO conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15000 3200 40000 tightO (3114/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15500 row tightG conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15500 3200 40000 tightG (1:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15500 row tightH conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15500 3200 40000 tightH (1011/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15500 row tightI conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15500 3200 40000 tightI (1035/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15500 row tightJ conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15500 3200 40000 tightJ (1093/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15500 row tightK conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15500 3200 40000 tightK (1222/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15500 row tightL conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15500 3200 40000 tightL (1464/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15500 row tightM conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15500 3200 40000 tightM (1884/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15500 row tightN conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15500 3200 40000 tightN (2425/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 15500 row tightO conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 15500 3200 40000 tightO (3114/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 16000 row tightG conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 16000 3200 40000 tightG (1:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 16000 row tightH conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 16000 3200 40000 tightH (1011/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 16000 row tightI conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 16000 3200 40000 tightI (1035/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 16000 row tightJ conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 16000 3200 40000 tightJ (1093/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 16000 row tightK conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 16000 3200 40000 tightK (1222/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 16000 row tightL conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 16000 3200 40000 tightL (1464/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 16000 row tightM conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 16000 3200 40000 tightM (1884/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 16000 row tightN conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 16000 3200 40000 tightN (2425/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- cap 16000 row tightO conjunct 7
example : Primary.allowance*costR (5713/4002:ℚ) 16000 3200 40000 tightO (3114/1000:ℚ) ≤ 1/2^127 := by decide +kernel

end
end Short2755.Primary.RootGame.Alias29.Draw2754P.DiagCap
