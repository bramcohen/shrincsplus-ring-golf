import Uniform2752FinalPFunded

/-! Statement and proofs; built by the lead before landing.

Diagnostic evaluation (not for landing): conjunct 7 of `ValidAtOff` (`Primary.allowance * cost <= 1/2^127`) at the 2,752 point
(ratio `5713/4002`, `cutoff = ratio * Moment.width`), `cap = 22451`, `heavy = 3200`, `lin = 40000`, `L = 19573`, with the offset
`D` and share `F` per row as below. Adapted from Uniform2752FinalPDiagC1 (the literal chain of Uniform2752FinalPBisect, so that
`decide +kernel` does not unfold `P`-dependent noncomputable definitions): `availOff` is `availableOff` with
`cutoff P = rho*Moment.width` and `meanCap P lin r = max (base - cutoff) (r*lin/10^6)` written out, plus the term
`F*(cutoff/D - 1)*(r*L)/10^6`. A failing example reports its numbers and is a finding, not an error in a statement.
Rows: K to O with D = cutoff (ratio*78/100 = 5713/4002*78/100) and F = 0 (the offset term vanishes).

Hypotheses: none. Joint satisfiability: all statements are closed. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.DiagOff2
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def availOff (ρ D F L cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ :=
  (cap*r + heavy*(r*r-r))/10^6 + shift D
    (max (base - ρ * Moment.width) (r*lin/10^6)) + Cap.F w * 2^127
    + F*((ρ * Moment.width)/D - 1)*(r*L)/10^6
def riskO (ρ D F L cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ :=
  Alt131.c + availOff ρ D F L cap heavy lin w r/2^127 - floorQ
def xO (ρ D F L cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ :=
  ((PrefixMean.start w).lo:ℚ)*riskO ρ D F L cap heavy lin w r*(1+2*riskO ρ D F L cap heavy lin w r)
def vO (ρ D F L cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ :=
  floorQ+(1-l6 (xO ρ D F L cap heavy lin w r))/(PrefixMean.start w).lo
def costO (ρ D F L cap heavy lin : ℚ) (w : Row) (r : ℚ) : ℚ := biasFactor *
  (tier*(vO ρ D F L cap heavy lin w r+PrefixMean.fee w)+half131+Windows.residual/(PrefixMean.start w).lo)+floorQ/(PrefixMean.start w).lo

-- rows K-O tightK: conjunct 7 at ratio 5713/4002, cap 22451, heavy 3200, lin 40000, L 19573, D 5713/4002*78/100, F 0
example : Primary.allowance*costO (5713/4002:ℚ) (5713/4002*78/100:ℚ) (0:ℚ) 19573 22451 3200 40000 tightK (1222/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- rows K-O tightL: conjunct 7 at ratio 5713/4002, cap 22451, heavy 3200, lin 40000, L 19573, D 5713/4002*78/100, F 0
example : Primary.allowance*costO (5713/4002:ℚ) (5713/4002*78/100:ℚ) (0:ℚ) 19573 22451 3200 40000 tightL (1464/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- rows K-O tightM: conjunct 7 at ratio 5713/4002, cap 22451, heavy 3200, lin 40000, L 19573, D 5713/4002*78/100, F 0
example : Primary.allowance*costO (5713/4002:ℚ) (5713/4002*78/100:ℚ) (0:ℚ) 19573 22451 3200 40000 tightM (1884/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- rows K-O tightN: conjunct 7 at ratio 5713/4002, cap 22451, heavy 3200, lin 40000, L 19573, D 5713/4002*78/100, F 0
example : Primary.allowance*costO (5713/4002:ℚ) (5713/4002*78/100:ℚ) (0:ℚ) 19573 22451 3200 40000 tightN (2425/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- rows K-O tightO: conjunct 7 at ratio 5713/4002, cap 22451, heavy 3200, lin 40000, L 19573, D 5713/4002*78/100, F 0
example : Primary.allowance*costO (5713/4002:ℚ) (5713/4002*78/100:ℚ) (0:ℚ) 19573 22451 3200 40000 tightO (3114/1000:ℚ) ≤ 1/2^127 := by decide +kernel

end
end Short2755.Primary.RootGame.Alias29.Draw2754P.DiagOff2
