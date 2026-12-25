import Uniform2752FinalPFunded

/-! Statement and proofs; built by the lead before landing.

Evaluation checks only. No declaration here is used by any other module. For the row `tightG`, `r = 1` of the nine-row
table, each `example` makes `decide +kernel` evaluate ONE subterm of the literal 2,752 chain (K = 5713, ratio `5713/4002`,
`cap = 22451`, `heavy = 3200`, `lin = 40000`), copied from Uniform2754HeaderWindows.lean:10-18 and
Uniform2754HeaderValid.lean:11-16 (see Uniform2752FinalPFundedPoint3). Each check has the form `t ≤ t`, so that it is true
whatever the value of `t` and a failure shows that the kernel cannot evaluate `t` (the first example, the bound
`Cap.F tightG * 2^127 ≤ 10^9`, is stated as a genuine bound and may be false numerically). The chain is: `Cap.F`,
`Moment.width`, cutoff, `base`, meanCap, pooled, `shift`, available, `Alt131.c`, `floorQ`, risk, `(start w).lo`, x, `l6`, v,
`PrefixMean.fee`, `tier`, `biasFactor`, `half131`, `Windows.residual`, costAt, `Primary.allowance`.

Hypotheses: none. Joint satisfiability: all statements are closed. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedBisect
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

example : (Cap.F tightG * 2^127 : ℚ) ≤ 10^9 := by decide +kernel

/-- Cap.F tightG * 2^127 (rational) -/
example : ((Cap.F tightG * 2^127 : ℚ)) ≤ ((Cap.F tightG * 2^127 : ℚ)) := by decide +kernel

/-- Moment.width -/
example : ((Moment.width : ℚ)) ≤ ((Moment.width : ℚ)) := by decide +kernel

/-- cutoff -/
example : ((5713/4002 * Moment.width : ℚ)) ≤ ((5713/4002 * Moment.width : ℚ)) := by decide +kernel

/-- base -/
example : ((base : ℚ)) ≤ ((base : ℚ)) := by decide +kernel

/-- base - cutoff -/
example : ((base - 5713/4002 * Moment.width : ℚ)) ≤ ((base - 5713/4002 * Moment.width : ℚ)) := by decide +kernel

/-- r*40000/10^6 at r=1 -/
example : (((1:ℚ)*40000/10^6)) ≤ (((1:ℚ)*40000/10^6)) := by decide +kernel

/-- meanCap at r=1 -/
example : ((max (base - 5713/4002 * Moment.width) ((1:ℚ)*40000/10^6) : ℚ)) ≤ ((max (base - 5713/4002 * Moment.width) ((1:ℚ)*40000/10^6) : ℚ)) := by decide +kernel

/-- pooled at r=1 -/
example : ((((22451:ℚ)*1 + 3200*(1*1-1))/10^6)) ≤ ((((22451:ℚ)*1 + 3200*(1*1-1))/10^6)) := by decide +kernel

/-- shift cutoff meanCap -/
example : ((shift (5713/4002 * Moment.width : ℚ) (max (base - 5713/4002 * Moment.width) ((1:ℚ)*40000/10^6)) : ℚ)) ≤ ((shift (5713/4002 * Moment.width : ℚ) (max (base - 5713/4002 * Moment.width) ((1:ℚ)*40000/10^6)) : ℚ)) := by decide +kernel

/-- available tightG 1 -/
example : ((availB tightG 1)) ≤ ((availB tightG 1)) := by decide +kernel

/-- Alt131.c -/
example : ((Alt131.c : ℚ)) ≤ ((Alt131.c : ℚ)) := by decide +kernel

/-- floorQ -/
example : ((floorQ : ℚ)) ≤ ((floorQ : ℚ)) := by decide +kernel

/-- risk tightG 1 -/
example : ((riskB tightG 1)) ≤ ((riskB tightG 1)) := by decide +kernel

/-- (start tightG).lo, cast -/
example : ((((PrefixMean.start tightG).lo : ℕ) : ℚ)) ≤ ((((PrefixMean.start tightG).lo : ℕ) : ℚ)) := by decide +kernel

/-- x tightG 1 -/
example : ((xB tightG 1)) ≤ ((xB tightG 1)) := by decide +kernel

/-- l6 (x tightG 1) -/
example : ((l6 (xB tightG 1) : ℚ)) ≤ ((l6 (xB tightG 1) : ℚ)) := by decide +kernel

/-- v tightG 1 -/
example : ((vB tightG 1)) ≤ ((vB tightG 1)) := by decide +kernel

/-- PrefixMean.fee tightG -/
example : ((PrefixMean.fee tightG : ℚ)) ≤ ((PrefixMean.fee tightG : ℚ)) := by decide +kernel

/-- tier -/
example : ((tier : ℚ)) ≤ ((tier : ℚ)) := by decide +kernel

/-- biasFactor -/
example : ((biasFactor : ℚ)) ≤ ((biasFactor : ℚ)) := by decide +kernel

/-- half131 -/
example : ((half131 : ℚ)) ≤ ((half131 : ℚ)) := by decide +kernel

/-- Windows.residual -/
example : ((Windows.residual : ℚ)) ≤ ((Windows.residual : ℚ)) := by decide +kernel

/-- Windows.residual/(start tightG).lo -/
example : ((Windows.residual/(PrefixMean.start tightG).lo : ℚ)) ≤ ((Windows.residual/(PrefixMean.start tightG).lo : ℚ)) := by decide +kernel

/-- floorQ/(start tightG).lo -/
example : ((floorQ/(PrefixMean.start tightG).lo : ℚ)) ≤ ((floorQ/(PrefixMean.start tightG).lo : ℚ)) := by decide +kernel

/-- costAt tightG 1 -/
example : ((costB tightG 1)) ≤ ((costB tightG 1)) := by decide +kernel

/-- Primary.allowance -/
example : ((Primary.allowance : ℚ)) ≤ ((Primary.allowance : ℚ)) := by decide +kernel

/-- Primary.allowance*costAt -/
example : ((Primary.allowance*costB tightG 1 : ℚ)) ≤ ((Primary.allowance*costB tightG 1 : ℚ)) := by decide +kernel

end
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedBisect
