import Uniform2752FinalPFunded

/-! Statement and proofs; built by the lead before landing.

Evaluation checks only; no declaration here is used by any other module. For each of the nine rows `(w, r)` of
`AllRows.rows` and each of the seven conjuncts of `Funded.valid` (Uniform2754HeaderValid.lean:17), one `example` by
`decide +kernel` on the literal 2,752 chain (K = 5713, ratio `5713/4002`, `cap = 22451`, `heavy = 3200`, `lin = 40000`;
the chain `availB`, `riskB`, `xB`, `vB`, `costB` is copied from Uniform2752FinalPBisect, which evaluates). Then, for the
four numeric conjuncts, the negated statement (a failure of the plain example together with success of the negation
confirms the conjunct is FALSE), and ladders of one-sided bounds (`riskB <= 2^-k`, `xB <= 2^-k` and `xB <= 2^k`,
`5 * vB <= 3 * Alt131.c * j / 8`, `Primary.allowance * costB <= 2^j / 2^127`) whose pass/fail pattern brackets each value
to a factor of two (the ladder steps are the bracket). Control: the same seven conjuncts for the nine rows at the
2,754 reference chain `Funded.risk`, `Funded.x`, `Funded.v`, `Funded.costAt` (K = 4379), which `Funded.valid` proves.

Hypotheses: none. Joint satisfiability: all statements are closed. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedDiag
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000


def availB (w : Row) (r : ℚ) : ℚ :=
  ((22451:ℚ)*r + 3200*(r*r-r))/10^6 + shift (5713/4002 * Moment.width : ℚ)
    (max (base - 5713/4002 * Moment.width) (r*40000/10^6)) + Cap.F w * 2^127
def riskB (w : Row) (r : ℚ) : ℚ := Alt131.c + availB w r/2^127 - floorQ
def xB (w : Row) (r : ℚ) : ℚ := ((PrefixMean.start w).lo:ℚ)*riskB w r*(1+2*riskB w r)
def vB (w : Row) (r : ℚ) : ℚ := floorQ+(1-l6 (xB w r))/(PrefixMean.start w).lo
def costB (w : Row) (r : ℚ) : ℚ := biasFactor *
  (tier*(vB w r+PrefixMean.fee w)+half131+Windows.residual/(PrefixMean.start w).lo)+floorQ/(PrefixMean.start w).lo


-- ROW tightG r = 1

-- conjunct 1
example : 0 < (PrefixMean.start tightG).lo := by decide +kernel

-- conjunct 2
example : (PrefixMean.start tightG).lo ≤ tightG.lo := by decide +kernel

-- conjunct 3
example : 0 ≤ riskB tightG (1:ℚ) := by decide +kernel

-- conjunct 4
example : riskB tightG (1:ℚ) ≤ 1/2 := by decide +kernel

-- conjunct 5
example : xB tightG (1:ℚ) ≤ 1 := by decide +kernel

-- conjunct 6
example : 3*Alt131.c ≤ 5*vB tightG (1:ℚ) := by decide +kernel

-- conjunct 7
example : Primary.allowance*costB tightG (1:ℚ) ≤ 1/2^127 := by decide +kernel

-- negation of conjunct 3
example : ¬ (0 ≤ riskB tightG (1:ℚ)) := by decide +kernel

-- negation of conjunct 4
example : ¬ (riskB tightG (1:ℚ) ≤ 1/2) := by decide +kernel

-- negation of conjunct 5
example : ¬ (xB tightG (1:ℚ) ≤ 1) := by decide +kernel

-- negation of conjunct 6
example : ¬ (3*Alt131.c ≤ 5*vB tightG (1:ℚ)) := by decide +kernel

-- negation of conjunct 7
example : ¬ (Primary.allowance*costB tightG (1:ℚ) ≤ 1/2^127) := by decide +kernel

-- ladder risk <= 2^-1
example : riskB tightG (1:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder risk <= 2^-2
example : riskB tightG (1:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder risk <= 2^-3
example : riskB tightG (1:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder risk <= 2^-4
example : riskB tightG (1:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder risk <= 2^-5
example : riskB tightG (1:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder risk <= 2^-6
example : riskB tightG (1:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder risk <= 2^-7
example : riskB tightG (1:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder risk <= 2^-8
example : riskB tightG (1:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder risk <= 2^-9
example : riskB tightG (1:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder risk <= 2^-10
example : riskB tightG (1:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder risk <= 2^-11
example : riskB tightG (1:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder risk <= 2^-12
example : riskB tightG (1:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^-0
example : xB tightG (1:ℚ) ≤ 1/2^0 := by decide +kernel

-- ladder x <= 2^-1
example : xB tightG (1:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder x <= 2^-2
example : xB tightG (1:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder x <= 2^-3
example : xB tightG (1:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder x <= 2^-4
example : xB tightG (1:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder x <= 2^-5
example : xB tightG (1:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder x <= 2^-6
example : xB tightG (1:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder x <= 2^-7
example : xB tightG (1:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder x <= 2^-8
example : xB tightG (1:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder x <= 2^-9
example : xB tightG (1:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder x <= 2^-10
example : xB tightG (1:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder x <= 2^-11
example : xB tightG (1:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder x <= 2^-12
example : xB tightG (1:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^1
example : xB tightG (1:ℚ) ≤ 2^1 := by decide +kernel

-- ladder x <= 2^2
example : xB tightG (1:ℚ) ≤ 2^2 := by decide +kernel

-- ladder x <= 2^3
example : xB tightG (1:ℚ) ≤ 2^3 := by decide +kernel

-- ladder x <= 2^4
example : xB tightG (1:ℚ) ≤ 2^4 := by decide +kernel

-- ladder x <= 2^5
example : xB tightG (1:ℚ) ≤ 2^5 := by decide +kernel

-- ladder x <= 2^6
example : xB tightG (1:ℚ) ≤ 2^6 := by decide +kernel

-- ladder x <= 2^7
example : xB tightG (1:ℚ) ≤ 2^7 := by decide +kernel

-- ladder x <= 2^8
example : xB tightG (1:ℚ) ≤ 2^8 := by decide +kernel

-- ladder 5*v <= 3*c*1/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*1/8 := by decide +kernel

-- ladder 5*v <= 3*c*2/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*2/8 := by decide +kernel

-- ladder 5*v <= 3*c*3/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*3/8 := by decide +kernel

-- ladder 5*v <= 3*c*4/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*4/8 := by decide +kernel

-- ladder 5*v <= 3*c*5/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*5/8 := by decide +kernel

-- ladder 5*v <= 3*c*6/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*6/8 := by decide +kernel

-- ladder 5*v <= 3*c*7/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*7/8 := by decide +kernel

-- ladder 5*v <= 3*c*8/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*8/8 := by decide +kernel

-- ladder 5*v <= 3*c*9/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*9/8 := by decide +kernel

-- ladder 5*v <= 3*c*10/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*10/8 := by decide +kernel

-- ladder 5*v <= 3*c*11/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*11/8 := by decide +kernel

-- ladder 5*v <= 3*c*12/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*12/8 := by decide +kernel

-- ladder 5*v <= 3*c*13/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*13/8 := by decide +kernel

-- ladder 5*v <= 3*c*14/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*14/8 := by decide +kernel

-- ladder 5*v <= 3*c*15/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*15/8 := by decide +kernel

-- ladder 5*v <= 3*c*16/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*16/8 := by decide +kernel

-- ladder 5*v <= 3*c*17/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*17/8 := by decide +kernel

-- ladder 5*v <= 3*c*18/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*18/8 := by decide +kernel

-- ladder 5*v <= 3*c*19/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*19/8 := by decide +kernel

-- ladder 5*v <= 3*c*20/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*20/8 := by decide +kernel

-- ladder 5*v <= 3*c*21/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*21/8 := by decide +kernel

-- ladder 5*v <= 3*c*22/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*22/8 := by decide +kernel

-- ladder 5*v <= 3*c*23/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*23/8 := by decide +kernel

-- ladder 5*v <= 3*c*24/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*24/8 := by decide +kernel

-- ladder 5*v <= 3*c*25/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*25/8 := by decide +kernel

-- ladder 5*v <= 3*c*26/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*26/8 := by decide +kernel

-- ladder 5*v <= 3*c*27/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*27/8 := by decide +kernel

-- ladder 5*v <= 3*c*28/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*28/8 := by decide +kernel

-- ladder 5*v <= 3*c*29/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*29/8 := by decide +kernel

-- ladder 5*v <= 3*c*30/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*30/8 := by decide +kernel

-- ladder 5*v <= 3*c*31/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*31/8 := by decide +kernel

-- ladder 5*v <= 3*c*32/8
example : 5*vB tightG (1:ℚ) ≤ 3*Alt131.c*32/8 := by decide +kernel

-- ladder allowance*cost <= 2^-6/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ (1/2^6)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-5/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ (1/2^5)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-4/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ (1/2^4)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-3/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ (1/2^3)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-2/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ (1/2^2)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-1/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ (1/2^1)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^0/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^0/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^1/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^1/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^2/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^2/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^3/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^3/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^4/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^4/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^5/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^5/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^6/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^6/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^7/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^7/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^8/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^8/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^9/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^9/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^10/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^10/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^11/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^11/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^12/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^12/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^13/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^13/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^14/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^14/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^15/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^15/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^16/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^16/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^17/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^17/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^18/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^18/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^19/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^19/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^20/2^127
example : Primary.allowance*costB tightG (1:ℚ) ≤ 2^20/2^127 := by decide +kernel

-- ROW tightH r = 1011/1000

-- conjunct 1
example : 0 < (PrefixMean.start tightH).lo := by decide +kernel

-- conjunct 2
example : (PrefixMean.start tightH).lo ≤ tightH.lo := by decide +kernel

-- conjunct 3
example : 0 ≤ riskB tightH (1011/1000:ℚ) := by decide +kernel

-- conjunct 4
example : riskB tightH (1011/1000:ℚ) ≤ 1/2 := by decide +kernel

-- conjunct 5
example : xB tightH (1011/1000:ℚ) ≤ 1 := by decide +kernel

-- conjunct 6
example : 3*Alt131.c ≤ 5*vB tightH (1011/1000:ℚ) := by decide +kernel

-- conjunct 7
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- negation of conjunct 3
example : ¬ (0 ≤ riskB tightH (1011/1000:ℚ)) := by decide +kernel

-- negation of conjunct 4
example : ¬ (riskB tightH (1011/1000:ℚ) ≤ 1/2) := by decide +kernel

-- negation of conjunct 5
example : ¬ (xB tightH (1011/1000:ℚ) ≤ 1) := by decide +kernel

-- negation of conjunct 6
example : ¬ (3*Alt131.c ≤ 5*vB tightH (1011/1000:ℚ)) := by decide +kernel

-- negation of conjunct 7
example : ¬ (Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 1/2^127) := by decide +kernel

-- ladder risk <= 2^-1
example : riskB tightH (1011/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder risk <= 2^-2
example : riskB tightH (1011/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder risk <= 2^-3
example : riskB tightH (1011/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder risk <= 2^-4
example : riskB tightH (1011/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder risk <= 2^-5
example : riskB tightH (1011/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder risk <= 2^-6
example : riskB tightH (1011/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder risk <= 2^-7
example : riskB tightH (1011/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder risk <= 2^-8
example : riskB tightH (1011/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder risk <= 2^-9
example : riskB tightH (1011/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder risk <= 2^-10
example : riskB tightH (1011/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder risk <= 2^-11
example : riskB tightH (1011/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder risk <= 2^-12
example : riskB tightH (1011/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^-0
example : xB tightH (1011/1000:ℚ) ≤ 1/2^0 := by decide +kernel

-- ladder x <= 2^-1
example : xB tightH (1011/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder x <= 2^-2
example : xB tightH (1011/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder x <= 2^-3
example : xB tightH (1011/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder x <= 2^-4
example : xB tightH (1011/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder x <= 2^-5
example : xB tightH (1011/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder x <= 2^-6
example : xB tightH (1011/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder x <= 2^-7
example : xB tightH (1011/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder x <= 2^-8
example : xB tightH (1011/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder x <= 2^-9
example : xB tightH (1011/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder x <= 2^-10
example : xB tightH (1011/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder x <= 2^-11
example : xB tightH (1011/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder x <= 2^-12
example : xB tightH (1011/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^1
example : xB tightH (1011/1000:ℚ) ≤ 2^1 := by decide +kernel

-- ladder x <= 2^2
example : xB tightH (1011/1000:ℚ) ≤ 2^2 := by decide +kernel

-- ladder x <= 2^3
example : xB tightH (1011/1000:ℚ) ≤ 2^3 := by decide +kernel

-- ladder x <= 2^4
example : xB tightH (1011/1000:ℚ) ≤ 2^4 := by decide +kernel

-- ladder x <= 2^5
example : xB tightH (1011/1000:ℚ) ≤ 2^5 := by decide +kernel

-- ladder x <= 2^6
example : xB tightH (1011/1000:ℚ) ≤ 2^6 := by decide +kernel

-- ladder x <= 2^7
example : xB tightH (1011/1000:ℚ) ≤ 2^7 := by decide +kernel

-- ladder x <= 2^8
example : xB tightH (1011/1000:ℚ) ≤ 2^8 := by decide +kernel

-- ladder 5*v <= 3*c*1/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*1/8 := by decide +kernel

-- ladder 5*v <= 3*c*2/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*2/8 := by decide +kernel

-- ladder 5*v <= 3*c*3/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*3/8 := by decide +kernel

-- ladder 5*v <= 3*c*4/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*4/8 := by decide +kernel

-- ladder 5*v <= 3*c*5/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*5/8 := by decide +kernel

-- ladder 5*v <= 3*c*6/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*6/8 := by decide +kernel

-- ladder 5*v <= 3*c*7/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*7/8 := by decide +kernel

-- ladder 5*v <= 3*c*8/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*8/8 := by decide +kernel

-- ladder 5*v <= 3*c*9/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*9/8 := by decide +kernel

-- ladder 5*v <= 3*c*10/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*10/8 := by decide +kernel

-- ladder 5*v <= 3*c*11/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*11/8 := by decide +kernel

-- ladder 5*v <= 3*c*12/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*12/8 := by decide +kernel

-- ladder 5*v <= 3*c*13/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*13/8 := by decide +kernel

-- ladder 5*v <= 3*c*14/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*14/8 := by decide +kernel

-- ladder 5*v <= 3*c*15/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*15/8 := by decide +kernel

-- ladder 5*v <= 3*c*16/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*16/8 := by decide +kernel

-- ladder 5*v <= 3*c*17/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*17/8 := by decide +kernel

-- ladder 5*v <= 3*c*18/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*18/8 := by decide +kernel

-- ladder 5*v <= 3*c*19/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*19/8 := by decide +kernel

-- ladder 5*v <= 3*c*20/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*20/8 := by decide +kernel

-- ladder 5*v <= 3*c*21/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*21/8 := by decide +kernel

-- ladder 5*v <= 3*c*22/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*22/8 := by decide +kernel

-- ladder 5*v <= 3*c*23/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*23/8 := by decide +kernel

-- ladder 5*v <= 3*c*24/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*24/8 := by decide +kernel

-- ladder 5*v <= 3*c*25/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*25/8 := by decide +kernel

-- ladder 5*v <= 3*c*26/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*26/8 := by decide +kernel

-- ladder 5*v <= 3*c*27/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*27/8 := by decide +kernel

-- ladder 5*v <= 3*c*28/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*28/8 := by decide +kernel

-- ladder 5*v <= 3*c*29/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*29/8 := by decide +kernel

-- ladder 5*v <= 3*c*30/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*30/8 := by decide +kernel

-- ladder 5*v <= 3*c*31/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*31/8 := by decide +kernel

-- ladder 5*v <= 3*c*32/8
example : 5*vB tightH (1011/1000:ℚ) ≤ 3*Alt131.c*32/8 := by decide +kernel

-- ladder allowance*cost <= 2^-6/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ (1/2^6)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-5/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ (1/2^5)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-4/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ (1/2^4)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-3/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ (1/2^3)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-2/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ (1/2^2)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-1/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ (1/2^1)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^0/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^0/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^1/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^1/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^2/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^2/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^3/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^3/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^4/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^4/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^5/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^5/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^6/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^6/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^7/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^7/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^8/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^8/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^9/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^9/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^10/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^10/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^11/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^11/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^12/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^12/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^13/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^13/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^14/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^14/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^15/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^15/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^16/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^16/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^17/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^17/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^18/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^18/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^19/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^19/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^20/2^127
example : Primary.allowance*costB tightH (1011/1000:ℚ) ≤ 2^20/2^127 := by decide +kernel

-- ROW tightI r = 1035/1000

-- conjunct 1
example : 0 < (PrefixMean.start tightI).lo := by decide +kernel

-- conjunct 2
example : (PrefixMean.start tightI).lo ≤ tightI.lo := by decide +kernel

-- conjunct 3
example : 0 ≤ riskB tightI (1035/1000:ℚ) := by decide +kernel

-- conjunct 4
example : riskB tightI (1035/1000:ℚ) ≤ 1/2 := by decide +kernel

-- conjunct 5
example : xB tightI (1035/1000:ℚ) ≤ 1 := by decide +kernel

-- conjunct 6
example : 3*Alt131.c ≤ 5*vB tightI (1035/1000:ℚ) := by decide +kernel

-- conjunct 7
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- negation of conjunct 3
example : ¬ (0 ≤ riskB tightI (1035/1000:ℚ)) := by decide +kernel

-- negation of conjunct 4
example : ¬ (riskB tightI (1035/1000:ℚ) ≤ 1/2) := by decide +kernel

-- negation of conjunct 5
example : ¬ (xB tightI (1035/1000:ℚ) ≤ 1) := by decide +kernel

-- negation of conjunct 6
example : ¬ (3*Alt131.c ≤ 5*vB tightI (1035/1000:ℚ)) := by decide +kernel

-- negation of conjunct 7
example : ¬ (Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 1/2^127) := by decide +kernel

-- ladder risk <= 2^-1
example : riskB tightI (1035/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder risk <= 2^-2
example : riskB tightI (1035/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder risk <= 2^-3
example : riskB tightI (1035/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder risk <= 2^-4
example : riskB tightI (1035/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder risk <= 2^-5
example : riskB tightI (1035/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder risk <= 2^-6
example : riskB tightI (1035/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder risk <= 2^-7
example : riskB tightI (1035/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder risk <= 2^-8
example : riskB tightI (1035/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder risk <= 2^-9
example : riskB tightI (1035/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder risk <= 2^-10
example : riskB tightI (1035/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder risk <= 2^-11
example : riskB tightI (1035/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder risk <= 2^-12
example : riskB tightI (1035/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^-0
example : xB tightI (1035/1000:ℚ) ≤ 1/2^0 := by decide +kernel

-- ladder x <= 2^-1
example : xB tightI (1035/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder x <= 2^-2
example : xB tightI (1035/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder x <= 2^-3
example : xB tightI (1035/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder x <= 2^-4
example : xB tightI (1035/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder x <= 2^-5
example : xB tightI (1035/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder x <= 2^-6
example : xB tightI (1035/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder x <= 2^-7
example : xB tightI (1035/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder x <= 2^-8
example : xB tightI (1035/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder x <= 2^-9
example : xB tightI (1035/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder x <= 2^-10
example : xB tightI (1035/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder x <= 2^-11
example : xB tightI (1035/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder x <= 2^-12
example : xB tightI (1035/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^1
example : xB tightI (1035/1000:ℚ) ≤ 2^1 := by decide +kernel

-- ladder x <= 2^2
example : xB tightI (1035/1000:ℚ) ≤ 2^2 := by decide +kernel

-- ladder x <= 2^3
example : xB tightI (1035/1000:ℚ) ≤ 2^3 := by decide +kernel

-- ladder x <= 2^4
example : xB tightI (1035/1000:ℚ) ≤ 2^4 := by decide +kernel

-- ladder x <= 2^5
example : xB tightI (1035/1000:ℚ) ≤ 2^5 := by decide +kernel

-- ladder x <= 2^6
example : xB tightI (1035/1000:ℚ) ≤ 2^6 := by decide +kernel

-- ladder x <= 2^7
example : xB tightI (1035/1000:ℚ) ≤ 2^7 := by decide +kernel

-- ladder x <= 2^8
example : xB tightI (1035/1000:ℚ) ≤ 2^8 := by decide +kernel

-- ladder 5*v <= 3*c*1/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*1/8 := by decide +kernel

-- ladder 5*v <= 3*c*2/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*2/8 := by decide +kernel

-- ladder 5*v <= 3*c*3/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*3/8 := by decide +kernel

-- ladder 5*v <= 3*c*4/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*4/8 := by decide +kernel

-- ladder 5*v <= 3*c*5/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*5/8 := by decide +kernel

-- ladder 5*v <= 3*c*6/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*6/8 := by decide +kernel

-- ladder 5*v <= 3*c*7/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*7/8 := by decide +kernel

-- ladder 5*v <= 3*c*8/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*8/8 := by decide +kernel

-- ladder 5*v <= 3*c*9/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*9/8 := by decide +kernel

-- ladder 5*v <= 3*c*10/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*10/8 := by decide +kernel

-- ladder 5*v <= 3*c*11/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*11/8 := by decide +kernel

-- ladder 5*v <= 3*c*12/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*12/8 := by decide +kernel

-- ladder 5*v <= 3*c*13/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*13/8 := by decide +kernel

-- ladder 5*v <= 3*c*14/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*14/8 := by decide +kernel

-- ladder 5*v <= 3*c*15/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*15/8 := by decide +kernel

-- ladder 5*v <= 3*c*16/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*16/8 := by decide +kernel

-- ladder 5*v <= 3*c*17/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*17/8 := by decide +kernel

-- ladder 5*v <= 3*c*18/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*18/8 := by decide +kernel

-- ladder 5*v <= 3*c*19/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*19/8 := by decide +kernel

-- ladder 5*v <= 3*c*20/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*20/8 := by decide +kernel

-- ladder 5*v <= 3*c*21/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*21/8 := by decide +kernel

-- ladder 5*v <= 3*c*22/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*22/8 := by decide +kernel

-- ladder 5*v <= 3*c*23/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*23/8 := by decide +kernel

-- ladder 5*v <= 3*c*24/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*24/8 := by decide +kernel

-- ladder 5*v <= 3*c*25/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*25/8 := by decide +kernel

-- ladder 5*v <= 3*c*26/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*26/8 := by decide +kernel

-- ladder 5*v <= 3*c*27/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*27/8 := by decide +kernel

-- ladder 5*v <= 3*c*28/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*28/8 := by decide +kernel

-- ladder 5*v <= 3*c*29/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*29/8 := by decide +kernel

-- ladder 5*v <= 3*c*30/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*30/8 := by decide +kernel

-- ladder 5*v <= 3*c*31/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*31/8 := by decide +kernel

-- ladder 5*v <= 3*c*32/8
example : 5*vB tightI (1035/1000:ℚ) ≤ 3*Alt131.c*32/8 := by decide +kernel

-- ladder allowance*cost <= 2^-6/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ (1/2^6)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-5/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ (1/2^5)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-4/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ (1/2^4)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-3/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ (1/2^3)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-2/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ (1/2^2)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-1/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ (1/2^1)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^0/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^0/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^1/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^1/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^2/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^2/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^3/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^3/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^4/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^4/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^5/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^5/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^6/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^6/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^7/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^7/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^8/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^8/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^9/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^9/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^10/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^10/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^11/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^11/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^12/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^12/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^13/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^13/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^14/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^14/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^15/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^15/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^16/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^16/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^17/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^17/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^18/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^18/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^19/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^19/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^20/2^127
example : Primary.allowance*costB tightI (1035/1000:ℚ) ≤ 2^20/2^127 := by decide +kernel

-- ROW tightJ r = 1093/1000

-- conjunct 1
example : 0 < (PrefixMean.start tightJ).lo := by decide +kernel

-- conjunct 2
example : (PrefixMean.start tightJ).lo ≤ tightJ.lo := by decide +kernel

-- conjunct 3
example : 0 ≤ riskB tightJ (1093/1000:ℚ) := by decide +kernel

-- conjunct 4
example : riskB tightJ (1093/1000:ℚ) ≤ 1/2 := by decide +kernel

-- conjunct 5
example : xB tightJ (1093/1000:ℚ) ≤ 1 := by decide +kernel

-- conjunct 6
example : 3*Alt131.c ≤ 5*vB tightJ (1093/1000:ℚ) := by decide +kernel

-- conjunct 7
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- negation of conjunct 3
example : ¬ (0 ≤ riskB tightJ (1093/1000:ℚ)) := by decide +kernel

-- negation of conjunct 4
example : ¬ (riskB tightJ (1093/1000:ℚ) ≤ 1/2) := by decide +kernel

-- negation of conjunct 5
example : ¬ (xB tightJ (1093/1000:ℚ) ≤ 1) := by decide +kernel

-- negation of conjunct 6
example : ¬ (3*Alt131.c ≤ 5*vB tightJ (1093/1000:ℚ)) := by decide +kernel

-- negation of conjunct 7
example : ¬ (Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 1/2^127) := by decide +kernel

-- ladder risk <= 2^-1
example : riskB tightJ (1093/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder risk <= 2^-2
example : riskB tightJ (1093/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder risk <= 2^-3
example : riskB tightJ (1093/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder risk <= 2^-4
example : riskB tightJ (1093/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder risk <= 2^-5
example : riskB tightJ (1093/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder risk <= 2^-6
example : riskB tightJ (1093/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder risk <= 2^-7
example : riskB tightJ (1093/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder risk <= 2^-8
example : riskB tightJ (1093/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder risk <= 2^-9
example : riskB tightJ (1093/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder risk <= 2^-10
example : riskB tightJ (1093/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder risk <= 2^-11
example : riskB tightJ (1093/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder risk <= 2^-12
example : riskB tightJ (1093/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^-0
example : xB tightJ (1093/1000:ℚ) ≤ 1/2^0 := by decide +kernel

-- ladder x <= 2^-1
example : xB tightJ (1093/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder x <= 2^-2
example : xB tightJ (1093/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder x <= 2^-3
example : xB tightJ (1093/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder x <= 2^-4
example : xB tightJ (1093/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder x <= 2^-5
example : xB tightJ (1093/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder x <= 2^-6
example : xB tightJ (1093/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder x <= 2^-7
example : xB tightJ (1093/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder x <= 2^-8
example : xB tightJ (1093/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder x <= 2^-9
example : xB tightJ (1093/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder x <= 2^-10
example : xB tightJ (1093/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder x <= 2^-11
example : xB tightJ (1093/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder x <= 2^-12
example : xB tightJ (1093/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^1
example : xB tightJ (1093/1000:ℚ) ≤ 2^1 := by decide +kernel

-- ladder x <= 2^2
example : xB tightJ (1093/1000:ℚ) ≤ 2^2 := by decide +kernel

-- ladder x <= 2^3
example : xB tightJ (1093/1000:ℚ) ≤ 2^3 := by decide +kernel

-- ladder x <= 2^4
example : xB tightJ (1093/1000:ℚ) ≤ 2^4 := by decide +kernel

-- ladder x <= 2^5
example : xB tightJ (1093/1000:ℚ) ≤ 2^5 := by decide +kernel

-- ladder x <= 2^6
example : xB tightJ (1093/1000:ℚ) ≤ 2^6 := by decide +kernel

-- ladder x <= 2^7
example : xB tightJ (1093/1000:ℚ) ≤ 2^7 := by decide +kernel

-- ladder x <= 2^8
example : xB tightJ (1093/1000:ℚ) ≤ 2^8 := by decide +kernel

-- ladder 5*v <= 3*c*1/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*1/8 := by decide +kernel

-- ladder 5*v <= 3*c*2/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*2/8 := by decide +kernel

-- ladder 5*v <= 3*c*3/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*3/8 := by decide +kernel

-- ladder 5*v <= 3*c*4/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*4/8 := by decide +kernel

-- ladder 5*v <= 3*c*5/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*5/8 := by decide +kernel

-- ladder 5*v <= 3*c*6/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*6/8 := by decide +kernel

-- ladder 5*v <= 3*c*7/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*7/8 := by decide +kernel

-- ladder 5*v <= 3*c*8/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*8/8 := by decide +kernel

-- ladder 5*v <= 3*c*9/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*9/8 := by decide +kernel

-- ladder 5*v <= 3*c*10/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*10/8 := by decide +kernel

-- ladder 5*v <= 3*c*11/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*11/8 := by decide +kernel

-- ladder 5*v <= 3*c*12/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*12/8 := by decide +kernel

-- ladder 5*v <= 3*c*13/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*13/8 := by decide +kernel

-- ladder 5*v <= 3*c*14/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*14/8 := by decide +kernel

-- ladder 5*v <= 3*c*15/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*15/8 := by decide +kernel

-- ladder 5*v <= 3*c*16/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*16/8 := by decide +kernel

-- ladder 5*v <= 3*c*17/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*17/8 := by decide +kernel

-- ladder 5*v <= 3*c*18/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*18/8 := by decide +kernel

-- ladder 5*v <= 3*c*19/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*19/8 := by decide +kernel

-- ladder 5*v <= 3*c*20/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*20/8 := by decide +kernel

-- ladder 5*v <= 3*c*21/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*21/8 := by decide +kernel

-- ladder 5*v <= 3*c*22/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*22/8 := by decide +kernel

-- ladder 5*v <= 3*c*23/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*23/8 := by decide +kernel

-- ladder 5*v <= 3*c*24/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*24/8 := by decide +kernel

-- ladder 5*v <= 3*c*25/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*25/8 := by decide +kernel

-- ladder 5*v <= 3*c*26/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*26/8 := by decide +kernel

-- ladder 5*v <= 3*c*27/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*27/8 := by decide +kernel

-- ladder 5*v <= 3*c*28/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*28/8 := by decide +kernel

-- ladder 5*v <= 3*c*29/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*29/8 := by decide +kernel

-- ladder 5*v <= 3*c*30/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*30/8 := by decide +kernel

-- ladder 5*v <= 3*c*31/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*31/8 := by decide +kernel

-- ladder 5*v <= 3*c*32/8
example : 5*vB tightJ (1093/1000:ℚ) ≤ 3*Alt131.c*32/8 := by decide +kernel

-- ladder allowance*cost <= 2^-6/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ (1/2^6)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-5/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ (1/2^5)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-4/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ (1/2^4)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-3/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ (1/2^3)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-2/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ (1/2^2)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-1/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ (1/2^1)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^0/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^0/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^1/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^1/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^2/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^2/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^3/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^3/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^4/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^4/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^5/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^5/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^6/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^6/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^7/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^7/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^8/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^8/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^9/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^9/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^10/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^10/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^11/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^11/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^12/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^12/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^13/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^13/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^14/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^14/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^15/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^15/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^16/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^16/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^17/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^17/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^18/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^18/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^19/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^19/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^20/2^127
example : Primary.allowance*costB tightJ (1093/1000:ℚ) ≤ 2^20/2^127 := by decide +kernel

-- ROW tightK r = 1222/1000

-- conjunct 1
example : 0 < (PrefixMean.start tightK).lo := by decide +kernel

-- conjunct 2
example : (PrefixMean.start tightK).lo ≤ tightK.lo := by decide +kernel

-- conjunct 3
example : 0 ≤ riskB tightK (1222/1000:ℚ) := by decide +kernel

-- conjunct 4
example : riskB tightK (1222/1000:ℚ) ≤ 1/2 := by decide +kernel

-- conjunct 5
example : xB tightK (1222/1000:ℚ) ≤ 1 := by decide +kernel

-- conjunct 6
example : 3*Alt131.c ≤ 5*vB tightK (1222/1000:ℚ) := by decide +kernel

-- conjunct 7
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- negation of conjunct 3
example : ¬ (0 ≤ riskB tightK (1222/1000:ℚ)) := by decide +kernel

-- negation of conjunct 4
example : ¬ (riskB tightK (1222/1000:ℚ) ≤ 1/2) := by decide +kernel

-- negation of conjunct 5
example : ¬ (xB tightK (1222/1000:ℚ) ≤ 1) := by decide +kernel

-- negation of conjunct 6
example : ¬ (3*Alt131.c ≤ 5*vB tightK (1222/1000:ℚ)) := by decide +kernel

-- negation of conjunct 7
example : ¬ (Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 1/2^127) := by decide +kernel

-- ladder risk <= 2^-1
example : riskB tightK (1222/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder risk <= 2^-2
example : riskB tightK (1222/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder risk <= 2^-3
example : riskB tightK (1222/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder risk <= 2^-4
example : riskB tightK (1222/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder risk <= 2^-5
example : riskB tightK (1222/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder risk <= 2^-6
example : riskB tightK (1222/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder risk <= 2^-7
example : riskB tightK (1222/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder risk <= 2^-8
example : riskB tightK (1222/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder risk <= 2^-9
example : riskB tightK (1222/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder risk <= 2^-10
example : riskB tightK (1222/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder risk <= 2^-11
example : riskB tightK (1222/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder risk <= 2^-12
example : riskB tightK (1222/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^-0
example : xB tightK (1222/1000:ℚ) ≤ 1/2^0 := by decide +kernel

-- ladder x <= 2^-1
example : xB tightK (1222/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder x <= 2^-2
example : xB tightK (1222/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder x <= 2^-3
example : xB tightK (1222/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder x <= 2^-4
example : xB tightK (1222/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder x <= 2^-5
example : xB tightK (1222/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder x <= 2^-6
example : xB tightK (1222/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder x <= 2^-7
example : xB tightK (1222/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder x <= 2^-8
example : xB tightK (1222/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder x <= 2^-9
example : xB tightK (1222/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder x <= 2^-10
example : xB tightK (1222/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder x <= 2^-11
example : xB tightK (1222/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder x <= 2^-12
example : xB tightK (1222/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^1
example : xB tightK (1222/1000:ℚ) ≤ 2^1 := by decide +kernel

-- ladder x <= 2^2
example : xB tightK (1222/1000:ℚ) ≤ 2^2 := by decide +kernel

-- ladder x <= 2^3
example : xB tightK (1222/1000:ℚ) ≤ 2^3 := by decide +kernel

-- ladder x <= 2^4
example : xB tightK (1222/1000:ℚ) ≤ 2^4 := by decide +kernel

-- ladder x <= 2^5
example : xB tightK (1222/1000:ℚ) ≤ 2^5 := by decide +kernel

-- ladder x <= 2^6
example : xB tightK (1222/1000:ℚ) ≤ 2^6 := by decide +kernel

-- ladder x <= 2^7
example : xB tightK (1222/1000:ℚ) ≤ 2^7 := by decide +kernel

-- ladder x <= 2^8
example : xB tightK (1222/1000:ℚ) ≤ 2^8 := by decide +kernel

-- ladder 5*v <= 3*c*1/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*1/8 := by decide +kernel

-- ladder 5*v <= 3*c*2/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*2/8 := by decide +kernel

-- ladder 5*v <= 3*c*3/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*3/8 := by decide +kernel

-- ladder 5*v <= 3*c*4/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*4/8 := by decide +kernel

-- ladder 5*v <= 3*c*5/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*5/8 := by decide +kernel

-- ladder 5*v <= 3*c*6/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*6/8 := by decide +kernel

-- ladder 5*v <= 3*c*7/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*7/8 := by decide +kernel

-- ladder 5*v <= 3*c*8/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*8/8 := by decide +kernel

-- ladder 5*v <= 3*c*9/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*9/8 := by decide +kernel

-- ladder 5*v <= 3*c*10/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*10/8 := by decide +kernel

-- ladder 5*v <= 3*c*11/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*11/8 := by decide +kernel

-- ladder 5*v <= 3*c*12/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*12/8 := by decide +kernel

-- ladder 5*v <= 3*c*13/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*13/8 := by decide +kernel

-- ladder 5*v <= 3*c*14/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*14/8 := by decide +kernel

-- ladder 5*v <= 3*c*15/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*15/8 := by decide +kernel

-- ladder 5*v <= 3*c*16/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*16/8 := by decide +kernel

-- ladder 5*v <= 3*c*17/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*17/8 := by decide +kernel

-- ladder 5*v <= 3*c*18/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*18/8 := by decide +kernel

-- ladder 5*v <= 3*c*19/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*19/8 := by decide +kernel

-- ladder 5*v <= 3*c*20/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*20/8 := by decide +kernel

-- ladder 5*v <= 3*c*21/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*21/8 := by decide +kernel

-- ladder 5*v <= 3*c*22/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*22/8 := by decide +kernel

-- ladder 5*v <= 3*c*23/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*23/8 := by decide +kernel

-- ladder 5*v <= 3*c*24/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*24/8 := by decide +kernel

-- ladder 5*v <= 3*c*25/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*25/8 := by decide +kernel

-- ladder 5*v <= 3*c*26/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*26/8 := by decide +kernel

-- ladder 5*v <= 3*c*27/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*27/8 := by decide +kernel

-- ladder 5*v <= 3*c*28/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*28/8 := by decide +kernel

-- ladder 5*v <= 3*c*29/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*29/8 := by decide +kernel

-- ladder 5*v <= 3*c*30/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*30/8 := by decide +kernel

-- ladder 5*v <= 3*c*31/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*31/8 := by decide +kernel

-- ladder 5*v <= 3*c*32/8
example : 5*vB tightK (1222/1000:ℚ) ≤ 3*Alt131.c*32/8 := by decide +kernel

-- ladder allowance*cost <= 2^-6/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ (1/2^6)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-5/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ (1/2^5)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-4/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ (1/2^4)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-3/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ (1/2^3)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-2/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ (1/2^2)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-1/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ (1/2^1)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^0/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^0/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^1/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^1/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^2/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^2/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^3/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^3/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^4/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^4/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^5/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^5/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^6/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^6/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^7/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^7/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^8/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^8/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^9/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^9/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^10/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^10/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^11/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^11/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^12/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^12/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^13/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^13/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^14/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^14/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^15/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^15/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^16/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^16/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^17/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^17/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^18/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^18/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^19/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^19/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^20/2^127
example : Primary.allowance*costB tightK (1222/1000:ℚ) ≤ 2^20/2^127 := by decide +kernel

-- ROW tightL r = 1464/1000

-- conjunct 1
example : 0 < (PrefixMean.start tightL).lo := by decide +kernel

-- conjunct 2
example : (PrefixMean.start tightL).lo ≤ tightL.lo := by decide +kernel

-- conjunct 3
example : 0 ≤ riskB tightL (1464/1000:ℚ) := by decide +kernel

-- conjunct 4
example : riskB tightL (1464/1000:ℚ) ≤ 1/2 := by decide +kernel

-- conjunct 5
example : xB tightL (1464/1000:ℚ) ≤ 1 := by decide +kernel

-- conjunct 6
example : 3*Alt131.c ≤ 5*vB tightL (1464/1000:ℚ) := by decide +kernel

-- conjunct 7
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- negation of conjunct 3
example : ¬ (0 ≤ riskB tightL (1464/1000:ℚ)) := by decide +kernel

-- negation of conjunct 4
example : ¬ (riskB tightL (1464/1000:ℚ) ≤ 1/2) := by decide +kernel

-- negation of conjunct 5
example : ¬ (xB tightL (1464/1000:ℚ) ≤ 1) := by decide +kernel

-- negation of conjunct 6
example : ¬ (3*Alt131.c ≤ 5*vB tightL (1464/1000:ℚ)) := by decide +kernel

-- negation of conjunct 7
example : ¬ (Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 1/2^127) := by decide +kernel

-- ladder risk <= 2^-1
example : riskB tightL (1464/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder risk <= 2^-2
example : riskB tightL (1464/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder risk <= 2^-3
example : riskB tightL (1464/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder risk <= 2^-4
example : riskB tightL (1464/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder risk <= 2^-5
example : riskB tightL (1464/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder risk <= 2^-6
example : riskB tightL (1464/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder risk <= 2^-7
example : riskB tightL (1464/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder risk <= 2^-8
example : riskB tightL (1464/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder risk <= 2^-9
example : riskB tightL (1464/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder risk <= 2^-10
example : riskB tightL (1464/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder risk <= 2^-11
example : riskB tightL (1464/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder risk <= 2^-12
example : riskB tightL (1464/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^-0
example : xB tightL (1464/1000:ℚ) ≤ 1/2^0 := by decide +kernel

-- ladder x <= 2^-1
example : xB tightL (1464/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder x <= 2^-2
example : xB tightL (1464/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder x <= 2^-3
example : xB tightL (1464/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder x <= 2^-4
example : xB tightL (1464/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder x <= 2^-5
example : xB tightL (1464/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder x <= 2^-6
example : xB tightL (1464/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder x <= 2^-7
example : xB tightL (1464/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder x <= 2^-8
example : xB tightL (1464/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder x <= 2^-9
example : xB tightL (1464/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder x <= 2^-10
example : xB tightL (1464/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder x <= 2^-11
example : xB tightL (1464/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder x <= 2^-12
example : xB tightL (1464/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^1
example : xB tightL (1464/1000:ℚ) ≤ 2^1 := by decide +kernel

-- ladder x <= 2^2
example : xB tightL (1464/1000:ℚ) ≤ 2^2 := by decide +kernel

-- ladder x <= 2^3
example : xB tightL (1464/1000:ℚ) ≤ 2^3 := by decide +kernel

-- ladder x <= 2^4
example : xB tightL (1464/1000:ℚ) ≤ 2^4 := by decide +kernel

-- ladder x <= 2^5
example : xB tightL (1464/1000:ℚ) ≤ 2^5 := by decide +kernel

-- ladder x <= 2^6
example : xB tightL (1464/1000:ℚ) ≤ 2^6 := by decide +kernel

-- ladder x <= 2^7
example : xB tightL (1464/1000:ℚ) ≤ 2^7 := by decide +kernel

-- ladder x <= 2^8
example : xB tightL (1464/1000:ℚ) ≤ 2^8 := by decide +kernel

-- ladder 5*v <= 3*c*1/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*1/8 := by decide +kernel

-- ladder 5*v <= 3*c*2/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*2/8 := by decide +kernel

-- ladder 5*v <= 3*c*3/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*3/8 := by decide +kernel

-- ladder 5*v <= 3*c*4/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*4/8 := by decide +kernel

-- ladder 5*v <= 3*c*5/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*5/8 := by decide +kernel

-- ladder 5*v <= 3*c*6/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*6/8 := by decide +kernel

-- ladder 5*v <= 3*c*7/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*7/8 := by decide +kernel

-- ladder 5*v <= 3*c*8/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*8/8 := by decide +kernel

-- ladder 5*v <= 3*c*9/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*9/8 := by decide +kernel

-- ladder 5*v <= 3*c*10/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*10/8 := by decide +kernel

-- ladder 5*v <= 3*c*11/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*11/8 := by decide +kernel

-- ladder 5*v <= 3*c*12/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*12/8 := by decide +kernel

-- ladder 5*v <= 3*c*13/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*13/8 := by decide +kernel

-- ladder 5*v <= 3*c*14/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*14/8 := by decide +kernel

-- ladder 5*v <= 3*c*15/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*15/8 := by decide +kernel

-- ladder 5*v <= 3*c*16/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*16/8 := by decide +kernel

-- ladder 5*v <= 3*c*17/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*17/8 := by decide +kernel

-- ladder 5*v <= 3*c*18/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*18/8 := by decide +kernel

-- ladder 5*v <= 3*c*19/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*19/8 := by decide +kernel

-- ladder 5*v <= 3*c*20/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*20/8 := by decide +kernel

-- ladder 5*v <= 3*c*21/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*21/8 := by decide +kernel

-- ladder 5*v <= 3*c*22/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*22/8 := by decide +kernel

-- ladder 5*v <= 3*c*23/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*23/8 := by decide +kernel

-- ladder 5*v <= 3*c*24/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*24/8 := by decide +kernel

-- ladder 5*v <= 3*c*25/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*25/8 := by decide +kernel

-- ladder 5*v <= 3*c*26/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*26/8 := by decide +kernel

-- ladder 5*v <= 3*c*27/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*27/8 := by decide +kernel

-- ladder 5*v <= 3*c*28/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*28/8 := by decide +kernel

-- ladder 5*v <= 3*c*29/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*29/8 := by decide +kernel

-- ladder 5*v <= 3*c*30/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*30/8 := by decide +kernel

-- ladder 5*v <= 3*c*31/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*31/8 := by decide +kernel

-- ladder 5*v <= 3*c*32/8
example : 5*vB tightL (1464/1000:ℚ) ≤ 3*Alt131.c*32/8 := by decide +kernel

-- ladder allowance*cost <= 2^-6/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ (1/2^6)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-5/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ (1/2^5)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-4/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ (1/2^4)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-3/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ (1/2^3)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-2/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ (1/2^2)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-1/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ (1/2^1)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^0/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^0/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^1/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^1/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^2/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^2/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^3/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^3/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^4/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^4/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^5/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^5/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^6/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^6/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^7/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^7/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^8/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^8/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^9/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^9/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^10/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^10/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^11/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^11/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^12/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^12/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^13/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^13/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^14/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^14/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^15/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^15/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^16/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^16/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^17/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^17/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^18/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^18/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^19/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^19/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^20/2^127
example : Primary.allowance*costB tightL (1464/1000:ℚ) ≤ 2^20/2^127 := by decide +kernel

-- ROW tightM r = 1884/1000

-- conjunct 1
example : 0 < (PrefixMean.start tightM).lo := by decide +kernel

-- conjunct 2
example : (PrefixMean.start tightM).lo ≤ tightM.lo := by decide +kernel

-- conjunct 3
example : 0 ≤ riskB tightM (1884/1000:ℚ) := by decide +kernel

-- conjunct 4
example : riskB tightM (1884/1000:ℚ) ≤ 1/2 := by decide +kernel

-- conjunct 5
example : xB tightM (1884/1000:ℚ) ≤ 1 := by decide +kernel

-- conjunct 6
example : 3*Alt131.c ≤ 5*vB tightM (1884/1000:ℚ) := by decide +kernel

-- conjunct 7
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- negation of conjunct 3
example : ¬ (0 ≤ riskB tightM (1884/1000:ℚ)) := by decide +kernel

-- negation of conjunct 4
example : ¬ (riskB tightM (1884/1000:ℚ) ≤ 1/2) := by decide +kernel

-- negation of conjunct 5
example : ¬ (xB tightM (1884/1000:ℚ) ≤ 1) := by decide +kernel

-- negation of conjunct 6
example : ¬ (3*Alt131.c ≤ 5*vB tightM (1884/1000:ℚ)) := by decide +kernel

-- negation of conjunct 7
example : ¬ (Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 1/2^127) := by decide +kernel

-- ladder risk <= 2^-1
example : riskB tightM (1884/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder risk <= 2^-2
example : riskB tightM (1884/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder risk <= 2^-3
example : riskB tightM (1884/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder risk <= 2^-4
example : riskB tightM (1884/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder risk <= 2^-5
example : riskB tightM (1884/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder risk <= 2^-6
example : riskB tightM (1884/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder risk <= 2^-7
example : riskB tightM (1884/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder risk <= 2^-8
example : riskB tightM (1884/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder risk <= 2^-9
example : riskB tightM (1884/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder risk <= 2^-10
example : riskB tightM (1884/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder risk <= 2^-11
example : riskB tightM (1884/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder risk <= 2^-12
example : riskB tightM (1884/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^-0
example : xB tightM (1884/1000:ℚ) ≤ 1/2^0 := by decide +kernel

-- ladder x <= 2^-1
example : xB tightM (1884/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder x <= 2^-2
example : xB tightM (1884/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder x <= 2^-3
example : xB tightM (1884/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder x <= 2^-4
example : xB tightM (1884/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder x <= 2^-5
example : xB tightM (1884/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder x <= 2^-6
example : xB tightM (1884/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder x <= 2^-7
example : xB tightM (1884/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder x <= 2^-8
example : xB tightM (1884/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder x <= 2^-9
example : xB tightM (1884/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder x <= 2^-10
example : xB tightM (1884/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder x <= 2^-11
example : xB tightM (1884/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder x <= 2^-12
example : xB tightM (1884/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^1
example : xB tightM (1884/1000:ℚ) ≤ 2^1 := by decide +kernel

-- ladder x <= 2^2
example : xB tightM (1884/1000:ℚ) ≤ 2^2 := by decide +kernel

-- ladder x <= 2^3
example : xB tightM (1884/1000:ℚ) ≤ 2^3 := by decide +kernel

-- ladder x <= 2^4
example : xB tightM (1884/1000:ℚ) ≤ 2^4 := by decide +kernel

-- ladder x <= 2^5
example : xB tightM (1884/1000:ℚ) ≤ 2^5 := by decide +kernel

-- ladder x <= 2^6
example : xB tightM (1884/1000:ℚ) ≤ 2^6 := by decide +kernel

-- ladder x <= 2^7
example : xB tightM (1884/1000:ℚ) ≤ 2^7 := by decide +kernel

-- ladder x <= 2^8
example : xB tightM (1884/1000:ℚ) ≤ 2^8 := by decide +kernel

-- ladder 5*v <= 3*c*1/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*1/8 := by decide +kernel

-- ladder 5*v <= 3*c*2/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*2/8 := by decide +kernel

-- ladder 5*v <= 3*c*3/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*3/8 := by decide +kernel

-- ladder 5*v <= 3*c*4/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*4/8 := by decide +kernel

-- ladder 5*v <= 3*c*5/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*5/8 := by decide +kernel

-- ladder 5*v <= 3*c*6/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*6/8 := by decide +kernel

-- ladder 5*v <= 3*c*7/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*7/8 := by decide +kernel

-- ladder 5*v <= 3*c*8/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*8/8 := by decide +kernel

-- ladder 5*v <= 3*c*9/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*9/8 := by decide +kernel

-- ladder 5*v <= 3*c*10/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*10/8 := by decide +kernel

-- ladder 5*v <= 3*c*11/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*11/8 := by decide +kernel

-- ladder 5*v <= 3*c*12/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*12/8 := by decide +kernel

-- ladder 5*v <= 3*c*13/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*13/8 := by decide +kernel

-- ladder 5*v <= 3*c*14/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*14/8 := by decide +kernel

-- ladder 5*v <= 3*c*15/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*15/8 := by decide +kernel

-- ladder 5*v <= 3*c*16/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*16/8 := by decide +kernel

-- ladder 5*v <= 3*c*17/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*17/8 := by decide +kernel

-- ladder 5*v <= 3*c*18/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*18/8 := by decide +kernel

-- ladder 5*v <= 3*c*19/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*19/8 := by decide +kernel

-- ladder 5*v <= 3*c*20/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*20/8 := by decide +kernel

-- ladder 5*v <= 3*c*21/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*21/8 := by decide +kernel

-- ladder 5*v <= 3*c*22/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*22/8 := by decide +kernel

-- ladder 5*v <= 3*c*23/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*23/8 := by decide +kernel

-- ladder 5*v <= 3*c*24/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*24/8 := by decide +kernel

-- ladder 5*v <= 3*c*25/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*25/8 := by decide +kernel

-- ladder 5*v <= 3*c*26/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*26/8 := by decide +kernel

-- ladder 5*v <= 3*c*27/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*27/8 := by decide +kernel

-- ladder 5*v <= 3*c*28/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*28/8 := by decide +kernel

-- ladder 5*v <= 3*c*29/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*29/8 := by decide +kernel

-- ladder 5*v <= 3*c*30/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*30/8 := by decide +kernel

-- ladder 5*v <= 3*c*31/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*31/8 := by decide +kernel

-- ladder 5*v <= 3*c*32/8
example : 5*vB tightM (1884/1000:ℚ) ≤ 3*Alt131.c*32/8 := by decide +kernel

-- ladder allowance*cost <= 2^-6/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ (1/2^6)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-5/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ (1/2^5)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-4/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ (1/2^4)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-3/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ (1/2^3)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-2/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ (1/2^2)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-1/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ (1/2^1)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^0/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^0/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^1/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^1/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^2/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^2/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^3/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^3/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^4/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^4/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^5/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^5/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^6/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^6/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^7/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^7/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^8/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^8/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^9/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^9/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^10/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^10/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^11/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^11/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^12/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^12/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^13/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^13/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^14/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^14/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^15/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^15/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^16/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^16/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^17/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^17/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^18/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^18/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^19/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^19/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^20/2^127
example : Primary.allowance*costB tightM (1884/1000:ℚ) ≤ 2^20/2^127 := by decide +kernel

-- ROW tightN r = 2425/1000

-- conjunct 1
example : 0 < (PrefixMean.start tightN).lo := by decide +kernel

-- conjunct 2
example : (PrefixMean.start tightN).lo ≤ tightN.lo := by decide +kernel

-- conjunct 3
example : 0 ≤ riskB tightN (2425/1000:ℚ) := by decide +kernel

-- conjunct 4
example : riskB tightN (2425/1000:ℚ) ≤ 1/2 := by decide +kernel

-- conjunct 5
example : xB tightN (2425/1000:ℚ) ≤ 1 := by decide +kernel

-- conjunct 6
example : 3*Alt131.c ≤ 5*vB tightN (2425/1000:ℚ) := by decide +kernel

-- conjunct 7
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- negation of conjunct 3
example : ¬ (0 ≤ riskB tightN (2425/1000:ℚ)) := by decide +kernel

-- negation of conjunct 4
example : ¬ (riskB tightN (2425/1000:ℚ) ≤ 1/2) := by decide +kernel

-- negation of conjunct 5
example : ¬ (xB tightN (2425/1000:ℚ) ≤ 1) := by decide +kernel

-- negation of conjunct 6
example : ¬ (3*Alt131.c ≤ 5*vB tightN (2425/1000:ℚ)) := by decide +kernel

-- negation of conjunct 7
example : ¬ (Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 1/2^127) := by decide +kernel

-- ladder risk <= 2^-1
example : riskB tightN (2425/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder risk <= 2^-2
example : riskB tightN (2425/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder risk <= 2^-3
example : riskB tightN (2425/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder risk <= 2^-4
example : riskB tightN (2425/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder risk <= 2^-5
example : riskB tightN (2425/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder risk <= 2^-6
example : riskB tightN (2425/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder risk <= 2^-7
example : riskB tightN (2425/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder risk <= 2^-8
example : riskB tightN (2425/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder risk <= 2^-9
example : riskB tightN (2425/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder risk <= 2^-10
example : riskB tightN (2425/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder risk <= 2^-11
example : riskB tightN (2425/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder risk <= 2^-12
example : riskB tightN (2425/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^-0
example : xB tightN (2425/1000:ℚ) ≤ 1/2^0 := by decide +kernel

-- ladder x <= 2^-1
example : xB tightN (2425/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder x <= 2^-2
example : xB tightN (2425/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder x <= 2^-3
example : xB tightN (2425/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder x <= 2^-4
example : xB tightN (2425/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder x <= 2^-5
example : xB tightN (2425/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder x <= 2^-6
example : xB tightN (2425/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder x <= 2^-7
example : xB tightN (2425/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder x <= 2^-8
example : xB tightN (2425/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder x <= 2^-9
example : xB tightN (2425/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder x <= 2^-10
example : xB tightN (2425/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder x <= 2^-11
example : xB tightN (2425/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder x <= 2^-12
example : xB tightN (2425/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^1
example : xB tightN (2425/1000:ℚ) ≤ 2^1 := by decide +kernel

-- ladder x <= 2^2
example : xB tightN (2425/1000:ℚ) ≤ 2^2 := by decide +kernel

-- ladder x <= 2^3
example : xB tightN (2425/1000:ℚ) ≤ 2^3 := by decide +kernel

-- ladder x <= 2^4
example : xB tightN (2425/1000:ℚ) ≤ 2^4 := by decide +kernel

-- ladder x <= 2^5
example : xB tightN (2425/1000:ℚ) ≤ 2^5 := by decide +kernel

-- ladder x <= 2^6
example : xB tightN (2425/1000:ℚ) ≤ 2^6 := by decide +kernel

-- ladder x <= 2^7
example : xB tightN (2425/1000:ℚ) ≤ 2^7 := by decide +kernel

-- ladder x <= 2^8
example : xB tightN (2425/1000:ℚ) ≤ 2^8 := by decide +kernel

-- ladder 5*v <= 3*c*1/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*1/8 := by decide +kernel

-- ladder 5*v <= 3*c*2/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*2/8 := by decide +kernel

-- ladder 5*v <= 3*c*3/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*3/8 := by decide +kernel

-- ladder 5*v <= 3*c*4/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*4/8 := by decide +kernel

-- ladder 5*v <= 3*c*5/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*5/8 := by decide +kernel

-- ladder 5*v <= 3*c*6/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*6/8 := by decide +kernel

-- ladder 5*v <= 3*c*7/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*7/8 := by decide +kernel

-- ladder 5*v <= 3*c*8/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*8/8 := by decide +kernel

-- ladder 5*v <= 3*c*9/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*9/8 := by decide +kernel

-- ladder 5*v <= 3*c*10/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*10/8 := by decide +kernel

-- ladder 5*v <= 3*c*11/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*11/8 := by decide +kernel

-- ladder 5*v <= 3*c*12/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*12/8 := by decide +kernel

-- ladder 5*v <= 3*c*13/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*13/8 := by decide +kernel

-- ladder 5*v <= 3*c*14/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*14/8 := by decide +kernel

-- ladder 5*v <= 3*c*15/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*15/8 := by decide +kernel

-- ladder 5*v <= 3*c*16/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*16/8 := by decide +kernel

-- ladder 5*v <= 3*c*17/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*17/8 := by decide +kernel

-- ladder 5*v <= 3*c*18/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*18/8 := by decide +kernel

-- ladder 5*v <= 3*c*19/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*19/8 := by decide +kernel

-- ladder 5*v <= 3*c*20/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*20/8 := by decide +kernel

-- ladder 5*v <= 3*c*21/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*21/8 := by decide +kernel

-- ladder 5*v <= 3*c*22/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*22/8 := by decide +kernel

-- ladder 5*v <= 3*c*23/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*23/8 := by decide +kernel

-- ladder 5*v <= 3*c*24/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*24/8 := by decide +kernel

-- ladder 5*v <= 3*c*25/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*25/8 := by decide +kernel

-- ladder 5*v <= 3*c*26/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*26/8 := by decide +kernel

-- ladder 5*v <= 3*c*27/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*27/8 := by decide +kernel

-- ladder 5*v <= 3*c*28/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*28/8 := by decide +kernel

-- ladder 5*v <= 3*c*29/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*29/8 := by decide +kernel

-- ladder 5*v <= 3*c*30/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*30/8 := by decide +kernel

-- ladder 5*v <= 3*c*31/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*31/8 := by decide +kernel

-- ladder 5*v <= 3*c*32/8
example : 5*vB tightN (2425/1000:ℚ) ≤ 3*Alt131.c*32/8 := by decide +kernel

-- ladder allowance*cost <= 2^-6/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ (1/2^6)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-5/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ (1/2^5)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-4/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ (1/2^4)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-3/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ (1/2^3)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-2/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ (1/2^2)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-1/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ (1/2^1)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^0/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^0/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^1/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^1/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^2/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^2/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^3/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^3/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^4/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^4/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^5/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^5/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^6/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^6/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^7/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^7/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^8/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^8/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^9/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^9/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^10/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^10/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^11/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^11/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^12/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^12/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^13/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^13/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^14/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^14/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^15/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^15/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^16/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^16/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^17/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^17/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^18/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^18/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^19/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^19/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^20/2^127
example : Primary.allowance*costB tightN (2425/1000:ℚ) ≤ 2^20/2^127 := by decide +kernel

-- ROW tightO r = 3114/1000

-- conjunct 1
example : 0 < (PrefixMean.start tightO).lo := by decide +kernel

-- conjunct 2
example : (PrefixMean.start tightO).lo ≤ tightO.lo := by decide +kernel

-- conjunct 3
example : 0 ≤ riskB tightO (3114/1000:ℚ) := by decide +kernel

-- conjunct 4
example : riskB tightO (3114/1000:ℚ) ≤ 1/2 := by decide +kernel

-- conjunct 5
example : xB tightO (3114/1000:ℚ) ≤ 1 := by decide +kernel

-- conjunct 6
example : 3*Alt131.c ≤ 5*vB tightO (3114/1000:ℚ) := by decide +kernel

-- conjunct 7
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- negation of conjunct 3
example : ¬ (0 ≤ riskB tightO (3114/1000:ℚ)) := by decide +kernel

-- negation of conjunct 4
example : ¬ (riskB tightO (3114/1000:ℚ) ≤ 1/2) := by decide +kernel

-- negation of conjunct 5
example : ¬ (xB tightO (3114/1000:ℚ) ≤ 1) := by decide +kernel

-- negation of conjunct 6
example : ¬ (3*Alt131.c ≤ 5*vB tightO (3114/1000:ℚ)) := by decide +kernel

-- negation of conjunct 7
example : ¬ (Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 1/2^127) := by decide +kernel

-- ladder risk <= 2^-1
example : riskB tightO (3114/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder risk <= 2^-2
example : riskB tightO (3114/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder risk <= 2^-3
example : riskB tightO (3114/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder risk <= 2^-4
example : riskB tightO (3114/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder risk <= 2^-5
example : riskB tightO (3114/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder risk <= 2^-6
example : riskB tightO (3114/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder risk <= 2^-7
example : riskB tightO (3114/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder risk <= 2^-8
example : riskB tightO (3114/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder risk <= 2^-9
example : riskB tightO (3114/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder risk <= 2^-10
example : riskB tightO (3114/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder risk <= 2^-11
example : riskB tightO (3114/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder risk <= 2^-12
example : riskB tightO (3114/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^-0
example : xB tightO (3114/1000:ℚ) ≤ 1/2^0 := by decide +kernel

-- ladder x <= 2^-1
example : xB tightO (3114/1000:ℚ) ≤ 1/2^1 := by decide +kernel

-- ladder x <= 2^-2
example : xB tightO (3114/1000:ℚ) ≤ 1/2^2 := by decide +kernel

-- ladder x <= 2^-3
example : xB tightO (3114/1000:ℚ) ≤ 1/2^3 := by decide +kernel

-- ladder x <= 2^-4
example : xB tightO (3114/1000:ℚ) ≤ 1/2^4 := by decide +kernel

-- ladder x <= 2^-5
example : xB tightO (3114/1000:ℚ) ≤ 1/2^5 := by decide +kernel

-- ladder x <= 2^-6
example : xB tightO (3114/1000:ℚ) ≤ 1/2^6 := by decide +kernel

-- ladder x <= 2^-7
example : xB tightO (3114/1000:ℚ) ≤ 1/2^7 := by decide +kernel

-- ladder x <= 2^-8
example : xB tightO (3114/1000:ℚ) ≤ 1/2^8 := by decide +kernel

-- ladder x <= 2^-9
example : xB tightO (3114/1000:ℚ) ≤ 1/2^9 := by decide +kernel

-- ladder x <= 2^-10
example : xB tightO (3114/1000:ℚ) ≤ 1/2^10 := by decide +kernel

-- ladder x <= 2^-11
example : xB tightO (3114/1000:ℚ) ≤ 1/2^11 := by decide +kernel

-- ladder x <= 2^-12
example : xB tightO (3114/1000:ℚ) ≤ 1/2^12 := by decide +kernel

-- ladder x <= 2^1
example : xB tightO (3114/1000:ℚ) ≤ 2^1 := by decide +kernel

-- ladder x <= 2^2
example : xB tightO (3114/1000:ℚ) ≤ 2^2 := by decide +kernel

-- ladder x <= 2^3
example : xB tightO (3114/1000:ℚ) ≤ 2^3 := by decide +kernel

-- ladder x <= 2^4
example : xB tightO (3114/1000:ℚ) ≤ 2^4 := by decide +kernel

-- ladder x <= 2^5
example : xB tightO (3114/1000:ℚ) ≤ 2^5 := by decide +kernel

-- ladder x <= 2^6
example : xB tightO (3114/1000:ℚ) ≤ 2^6 := by decide +kernel

-- ladder x <= 2^7
example : xB tightO (3114/1000:ℚ) ≤ 2^7 := by decide +kernel

-- ladder x <= 2^8
example : xB tightO (3114/1000:ℚ) ≤ 2^8 := by decide +kernel

-- ladder 5*v <= 3*c*1/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*1/8 := by decide +kernel

-- ladder 5*v <= 3*c*2/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*2/8 := by decide +kernel

-- ladder 5*v <= 3*c*3/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*3/8 := by decide +kernel

-- ladder 5*v <= 3*c*4/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*4/8 := by decide +kernel

-- ladder 5*v <= 3*c*5/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*5/8 := by decide +kernel

-- ladder 5*v <= 3*c*6/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*6/8 := by decide +kernel

-- ladder 5*v <= 3*c*7/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*7/8 := by decide +kernel

-- ladder 5*v <= 3*c*8/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*8/8 := by decide +kernel

-- ladder 5*v <= 3*c*9/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*9/8 := by decide +kernel

-- ladder 5*v <= 3*c*10/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*10/8 := by decide +kernel

-- ladder 5*v <= 3*c*11/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*11/8 := by decide +kernel

-- ladder 5*v <= 3*c*12/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*12/8 := by decide +kernel

-- ladder 5*v <= 3*c*13/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*13/8 := by decide +kernel

-- ladder 5*v <= 3*c*14/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*14/8 := by decide +kernel

-- ladder 5*v <= 3*c*15/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*15/8 := by decide +kernel

-- ladder 5*v <= 3*c*16/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*16/8 := by decide +kernel

-- ladder 5*v <= 3*c*17/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*17/8 := by decide +kernel

-- ladder 5*v <= 3*c*18/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*18/8 := by decide +kernel

-- ladder 5*v <= 3*c*19/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*19/8 := by decide +kernel

-- ladder 5*v <= 3*c*20/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*20/8 := by decide +kernel

-- ladder 5*v <= 3*c*21/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*21/8 := by decide +kernel

-- ladder 5*v <= 3*c*22/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*22/8 := by decide +kernel

-- ladder 5*v <= 3*c*23/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*23/8 := by decide +kernel

-- ladder 5*v <= 3*c*24/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*24/8 := by decide +kernel

-- ladder 5*v <= 3*c*25/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*25/8 := by decide +kernel

-- ladder 5*v <= 3*c*26/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*26/8 := by decide +kernel

-- ladder 5*v <= 3*c*27/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*27/8 := by decide +kernel

-- ladder 5*v <= 3*c*28/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*28/8 := by decide +kernel

-- ladder 5*v <= 3*c*29/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*29/8 := by decide +kernel

-- ladder 5*v <= 3*c*30/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*30/8 := by decide +kernel

-- ladder 5*v <= 3*c*31/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*31/8 := by decide +kernel

-- ladder 5*v <= 3*c*32/8
example : 5*vB tightO (3114/1000:ℚ) ≤ 3*Alt131.c*32/8 := by decide +kernel

-- ladder allowance*cost <= 2^-6/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ (1/2^6)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-5/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ (1/2^5)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-4/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ (1/2^4)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-3/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ (1/2^3)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-2/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ (1/2^2)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^-1/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ (1/2^1)/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^0/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^0/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^1/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^1/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^2/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^2/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^3/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^3/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^4/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^4/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^5/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^5/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^6/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^6/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^7/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^7/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^8/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^8/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^9/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^9/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^10/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^10/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^11/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^11/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^12/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^12/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^13/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^13/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^14/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^14/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^15/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^15/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^16/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^16/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^17/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^17/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^18/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^18/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^19/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^19/2^127 := by decide +kernel

-- ladder allowance*cost <= 2^20/2^127
example : Primary.allowance*costB tightO (3114/1000:ℚ) ≤ 2^20/2^127 := by decide +kernel

-- CONTROL: the 2,754 reference chain (K = 4379) for the nine rows

-- control tightG
example : 0 ≤ Draw2754.Funded.risk tightG (1:ℚ) ∧ Draw2754.Funded.risk tightG (1:ℚ) ≤ 1/2 ∧ Draw2754.Funded.x tightG (1:ℚ) ≤ 1 ∧ 3*Alt131.c ≤ 5*Draw2754.Funded.v tightG (1:ℚ) ∧ Primary.allowance*Draw2754.Funded.costAt tightG (1:ℚ) ≤ 1/2^127 := by decide +kernel

-- control tightH
example : 0 ≤ Draw2754.Funded.risk tightH (1011/1000:ℚ) ∧ Draw2754.Funded.risk tightH (1011/1000:ℚ) ≤ 1/2 ∧ Draw2754.Funded.x tightH (1011/1000:ℚ) ≤ 1 ∧ 3*Alt131.c ≤ 5*Draw2754.Funded.v tightH (1011/1000:ℚ) ∧ Primary.allowance*Draw2754.Funded.costAt tightH (1011/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- control tightI
example : 0 ≤ Draw2754.Funded.risk tightI (1035/1000:ℚ) ∧ Draw2754.Funded.risk tightI (1035/1000:ℚ) ≤ 1/2 ∧ Draw2754.Funded.x tightI (1035/1000:ℚ) ≤ 1 ∧ 3*Alt131.c ≤ 5*Draw2754.Funded.v tightI (1035/1000:ℚ) ∧ Primary.allowance*Draw2754.Funded.costAt tightI (1035/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- control tightJ
example : 0 ≤ Draw2754.Funded.risk tightJ (1093/1000:ℚ) ∧ Draw2754.Funded.risk tightJ (1093/1000:ℚ) ≤ 1/2 ∧ Draw2754.Funded.x tightJ (1093/1000:ℚ) ≤ 1 ∧ 3*Alt131.c ≤ 5*Draw2754.Funded.v tightJ (1093/1000:ℚ) ∧ Primary.allowance*Draw2754.Funded.costAt tightJ (1093/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- control tightK
example : 0 ≤ Draw2754.Funded.risk tightK (1222/1000:ℚ) ∧ Draw2754.Funded.risk tightK (1222/1000:ℚ) ≤ 1/2 ∧ Draw2754.Funded.x tightK (1222/1000:ℚ) ≤ 1 ∧ 3*Alt131.c ≤ 5*Draw2754.Funded.v tightK (1222/1000:ℚ) ∧ Primary.allowance*Draw2754.Funded.costAt tightK (1222/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- control tightL
example : 0 ≤ Draw2754.Funded.risk tightL (1464/1000:ℚ) ∧ Draw2754.Funded.risk tightL (1464/1000:ℚ) ≤ 1/2 ∧ Draw2754.Funded.x tightL (1464/1000:ℚ) ≤ 1 ∧ 3*Alt131.c ≤ 5*Draw2754.Funded.v tightL (1464/1000:ℚ) ∧ Primary.allowance*Draw2754.Funded.costAt tightL (1464/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- control tightM
example : 0 ≤ Draw2754.Funded.risk tightM (1884/1000:ℚ) ∧ Draw2754.Funded.risk tightM (1884/1000:ℚ) ≤ 1/2 ∧ Draw2754.Funded.x tightM (1884/1000:ℚ) ≤ 1 ∧ 3*Alt131.c ≤ 5*Draw2754.Funded.v tightM (1884/1000:ℚ) ∧ Primary.allowance*Draw2754.Funded.costAt tightM (1884/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- control tightN
example : 0 ≤ Draw2754.Funded.risk tightN (2425/1000:ℚ) ∧ Draw2754.Funded.risk tightN (2425/1000:ℚ) ≤ 1/2 ∧ Draw2754.Funded.x tightN (2425/1000:ℚ) ≤ 1 ∧ 3*Alt131.c ≤ 5*Draw2754.Funded.v tightN (2425/1000:ℚ) ∧ Primary.allowance*Draw2754.Funded.costAt tightN (2425/1000:ℚ) ≤ 1/2^127 := by decide +kernel

-- control tightO
example : 0 ≤ Draw2754.Funded.risk tightO (3114/1000:ℚ) ∧ Draw2754.Funded.risk tightO (3114/1000:ℚ) ≤ 1/2 ∧ Draw2754.Funded.x tightO (3114/1000:ℚ) ≤ 1 ∧ 3*Alt131.c ≤ 5*Draw2754.Funded.v tightO (3114/1000:ℚ) ∧ Primary.allowance*Draw2754.Funded.costAt tightO (3114/1000:ℚ) ≤ 1/2^127 := by decide +kernel

end
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedDiag
