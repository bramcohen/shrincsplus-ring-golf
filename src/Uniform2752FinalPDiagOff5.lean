import Uniform2752FinalPFunded

/-! Statement and proofs; built by the lead before landing.

Diagnostic evaluation (not for landing; rerun at the candidate ledger, `a + d = 21,422`, `d = 1850`, as primary asked; bracketing pairs `allowance*cost <= t/2^127` and `t/2^127 <= allowance*cost` give the value): conjunct 7 of `ValidAtOff` (`Primary.allowance * cost <= 1/2^127`) at the 2,752 point
(ratio `5713/4002`, `cutoff = ratio * Moment.width`), `cap = 21423`, `heavy = 1850`, `lin = 40000`, `L = 19573`, with the offset
`D` and share `F` per row as below. Adapted from Uniform2752FinalPDiagC1 (the literal chain of Uniform2752FinalPBisect, so that
`decide +kernel` does not unfold `P`-dependent noncomputable definitions): `availOff` is `availableOff` with
`cutoff P = rho*Moment.width` and `meanCap P lin r = max (base - cutoff) (r*lin/10^6)` written out, plus the term
`F*(cutoff/D - 1)*(r*L)/10^6`. A failing example reports its numbers and is a finding, not an error in a statement.
Rows: K at F = 28/100 with D = 944/1000, 93/100, 96/100 (with bracketing pairs).

Hypotheses: none. Joint satisfiability: all statements are closed. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.DiagOff5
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

-- tightK D 944/1000 F 28/100: allowance*cost <= 1/2/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (944/1000:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (1/2:ℚ)/2^127 := by decide +kernel

-- tightK D 944/1000 F 28/100: allowance*cost <= 3/4/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (944/1000:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (3/4:ℚ)/2^127 := by decide +kernel

-- tightK D 944/1000 F 28/100: allowance*cost <= 1/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (944/1000:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (1:ℚ)/2^127 := by decide +kernel

-- tightK D 944/1000 F 28/100: allowance*cost <= 5/4/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (944/1000:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (5/4:ℚ)/2^127 := by decide +kernel

-- tightK D 944/1000 F 28/100: allowance*cost <= 3/2/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (944/1000:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (3/2:ℚ)/2^127 := by decide +kernel

-- tightK D 944/1000 F 28/100: allowance*cost <= 2/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (944/1000:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (2:ℚ)/2^127 := by decide +kernel

-- tightK D 944/1000 F 28/100: allowance*cost <= 4/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (944/1000:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (4:ℚ)/2^127 := by decide +kernel

-- tightK D 944/1000 F 28/100: allowance*cost >= 1/2/2^127
example : (1/2:ℚ)/2^127 ≤ Primary.allowance*costO (5713/4002:ℚ) (944/1000:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) := by decide +kernel

-- tightK D 944/1000 F 28/100: allowance*cost >= 1/2^127
example : (1:ℚ)/2^127 ≤ Primary.allowance*costO (5713/4002:ℚ) (944/1000:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) := by decide +kernel

-- tightK D 944/1000 F 28/100: allowance*cost >= 2/2^127
example : (2:ℚ)/2^127 ≤ Primary.allowance*costO (5713/4002:ℚ) (944/1000:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) := by decide +kernel

-- tightK D 93/100 F 28/100: allowance*cost <= 1/2/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (93/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (1/2:ℚ)/2^127 := by decide +kernel

-- tightK D 93/100 F 28/100: allowance*cost <= 3/4/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (93/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (3/4:ℚ)/2^127 := by decide +kernel

-- tightK D 93/100 F 28/100: allowance*cost <= 1/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (93/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (1:ℚ)/2^127 := by decide +kernel

-- tightK D 93/100 F 28/100: allowance*cost <= 5/4/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (93/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (5/4:ℚ)/2^127 := by decide +kernel

-- tightK D 93/100 F 28/100: allowance*cost <= 3/2/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (93/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (3/2:ℚ)/2^127 := by decide +kernel

-- tightK D 93/100 F 28/100: allowance*cost <= 2/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (93/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (2:ℚ)/2^127 := by decide +kernel

-- tightK D 93/100 F 28/100: allowance*cost <= 4/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (93/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (4:ℚ)/2^127 := by decide +kernel

-- tightK D 93/100 F 28/100: allowance*cost >= 1/2/2^127
example : (1/2:ℚ)/2^127 ≤ Primary.allowance*costO (5713/4002:ℚ) (93/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) := by decide +kernel

-- tightK D 93/100 F 28/100: allowance*cost >= 1/2^127
example : (1:ℚ)/2^127 ≤ Primary.allowance*costO (5713/4002:ℚ) (93/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) := by decide +kernel

-- tightK D 93/100 F 28/100: allowance*cost >= 2/2^127
example : (2:ℚ)/2^127 ≤ Primary.allowance*costO (5713/4002:ℚ) (93/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) := by decide +kernel

-- tightK D 96/100 F 28/100: allowance*cost <= 1/2/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (96/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (1/2:ℚ)/2^127 := by decide +kernel

-- tightK D 96/100 F 28/100: allowance*cost <= 3/4/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (96/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (3/4:ℚ)/2^127 := by decide +kernel

-- tightK D 96/100 F 28/100: allowance*cost <= 1/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (96/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (1:ℚ)/2^127 := by decide +kernel

-- tightK D 96/100 F 28/100: allowance*cost <= 5/4/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (96/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (5/4:ℚ)/2^127 := by decide +kernel

-- tightK D 96/100 F 28/100: allowance*cost <= 3/2/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (96/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (3/2:ℚ)/2^127 := by decide +kernel

-- tightK D 96/100 F 28/100: allowance*cost <= 2/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (96/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (2:ℚ)/2^127 := by decide +kernel

-- tightK D 96/100 F 28/100: allowance*cost <= 4/2^127
example : Primary.allowance*costO (5713/4002:ℚ) (96/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) ≤ (4:ℚ)/2^127 := by decide +kernel

-- tightK D 96/100 F 28/100: allowance*cost >= 1/2/2^127
example : (1/2:ℚ)/2^127 ≤ Primary.allowance*costO (5713/4002:ℚ) (96/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) := by decide +kernel

-- tightK D 96/100 F 28/100: allowance*cost >= 1/2^127
example : (1:ℚ)/2^127 ≤ Primary.allowance*costO (5713/4002:ℚ) (96/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) := by decide +kernel

-- tightK D 96/100 F 28/100: allowance*cost >= 2/2^127
example : (2:ℚ)/2^127 ≤ Primary.allowance*costO (5713/4002:ℚ) (96/100:ℚ) (28/100:ℚ) 19573 21423 1850 40000 tightK (1222/1000:ℚ) := by decide +kernel

end
end Short2755.Primary.RootGame.Alias29.Draw2754P.DiagOff5
