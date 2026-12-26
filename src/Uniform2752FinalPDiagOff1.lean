import Uniform2752FinalPFunded

/-! Statement and proofs; built by the lead before landing.

Diagnostic evaluation (not for landing): conjunct 7 of `ValidAtOff` (`Primary.allowance * cost <= 1/2^127`) at the 2,752 point
(ratio `5713/4002`, `cutoff = ratio * Moment.width`), `cap = 22451`, `heavy = 3200`, `lin = 40000`, `L = 19573`, with the offset
`D` and share `F` per row as below. Adapted from Uniform2752FinalPDiagC1 (the literal chain of Uniform2752FinalPBisect, so that
`decide +kernel` does not unfold `P`-dependent noncomputable definitions): `availOff` is `availableOff` with
`cutoff P = rho*Moment.width` and `meanCap P lin r = max (base - cutoff) (r*lin/10^6)` written out, plus the term
`F*(cutoff/D - 1)*(r*L)/10^6`. A failing example reports its numbers and is a finding, not an error in a statement.
Rows: G, H, I, J at the offsets 953/1000, 95/100, 956/1000, 973/1000 and F = 28/100.

Hypotheses: none. Joint satisfiability: all statements are closed. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.DiagOff1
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

-- rows G-J tightG: conjunct 7 at ratio 5713/4002, cap 22451, heavy 3200, lin 40000, L 19573, D 953/1000, F 28/100
example : Primary.allowance*costO (5713/4002:ℚ) (953/1000:ℚ) (28/100:ℚ) 19573 22451 3200 40000 tightG (1:ℚ) ≤ 1/2^127 := by decide +kernel

-- rows G-J tightH: conjunct 7 at ratio 5713/4002, cap 22451, heavy 3200, lin 40000, L 19573, D 95/100, F 28/100
example : Primary.allowance*costO (5713/4002:ℚ) (95/100:ℚ) (28/100:ℚ) 19573 22451 3200 40000 tightH (1011/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- rows G-J tightI: conjunct 7 at ratio 5713/4002, cap 22451, heavy 3200, lin 40000, L 19573, D 956/1000, F 28/100
example : Primary.allowance*costO (5713/4002:ℚ) (956/1000:ℚ) (28/100:ℚ) 19573 22451 3200 40000 tightI (1035/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- rows G-J tightJ: conjunct 7 at ratio 5713/4002, cap 22451, heavy 3200, lin 40000, L 19573, D 973/1000, F 28/100
example : Primary.allowance*costO (5713/4002:ℚ) (973/1000:ℚ) (28/100:ℚ) 19573 22451 3200 40000 tightJ (1093/1000:ℚ) ≤ 1/2^127 := by decide +kernel

end
end Short2755.Primary.RootGame.Alias29.Draw2754P.DiagOff1
