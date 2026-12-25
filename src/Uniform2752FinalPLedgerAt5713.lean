import Uniform2754Ledger

/-! Statement and proofs; built by the lead before landing.

Evaluation of the named hypotheses `mean`, `regular`, `high`, `total`, `hd` of Uniform2752FinalPWindow (`Window.bound`) at
K = 5713 as closed examples: ratio `5713/4002`, `cap = 22451`, `heavy = 3200`, `lin = 40000`, and `R` the forecast bound at 5713,
`30980811/151000000000000` (`forecast_5713`, Uniform2752FinalPForecast; `= 5713/4379 * 157263/10^12`). The quantities are the terms of the
hypotheses with `a`, `d` at their smallest admissible values: `meanQ = ratio*actualGrid.sumFee Load.linearFee`,
`directQ = ratio*actualGrid.sumFee Load.directFee`, `poolQ = ratio*(actualHeavy.pooledCost + 2/10^16)`,
`aMin = 10^6*(directQ + R)` (from `regular`, as `R` enters `adjustedRegular` in Uniform2754HeaderLedger.lean:13) and
`dMin = 10^6*poolQ` (from `high`). The examples are: `meanQ <= lin/10^6`, `aMin + dMin <= cap` (`total` with the smallest `a`, `d`),
`dMin <= heavy`, and for each of `10^6*meanQ`, `aMin`, `dMin`, `aMin + dMin` a ladder `quantity <= t` over a grid of thresholds
(`t` = 500, 1000, ..., 20000, 21000, 22000, 22400, 22451, 23000, 24000, 26000, 30000, 40000; for `10^6*meanQ`: 10000, 12500, ..., 50000)
whose pass/fail pattern brackets each value. The CONTROL repeats everything at K = 4379 (ratio `4379/4002`, `R = 157263/10^12`),
where `Draw2754.reprice` (Uniform2754HeaderLedger.lean:16) gives the same inequalities from `Ledger2754.Fits room`; no `Fits`
instance is built here (`Ledger2754.forecast` needs a `Prices` hypothesis, so it is not cheap).

These are the 2,754 tables (`actualGrid`, `actualHeavy`) scaled by `5713/4379`, NOT the candidate's own tables. A failing example
reports its numbers and is a finding about the scaled 2,754 tables, not an error in the statements. All sums are evaluated by
`decide +kernel`; if the kernel cannot evaluate `actualGrid.sumFee` or `actualHeavy.pooledCost` (Finset sums over classical-decidable
data) every example fails, which is visible in the build log.

Literals that stay: `4002`, `22451`, `3200`, `40000`, `2/10^16`, `157263/10^12` (control), the tree/price data of the 2,754 line.
Constants that are functions of K: the ratio `K/4002` and `R` (both parameters of the defs).

Hypotheses: none. Joint satisfiability: all statements are closed examples. No declaration here is used by another module. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.LedgerAt5713
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def meanQ (ρ : ℚ) : ℚ := ρ * Reentry.actualGrid.sumFee Load.linearFee
def directQ (ρ : ℚ) : ℚ := ρ * Reentry.actualGrid.sumFee Load.directFee
def poolQ (ρ : ℚ) : ℚ := ρ * (Reentry.actualHeavy.pooledCost + 2/10^16)
def aMin (ρ R : ℚ) : ℚ := 10^6 * (directQ ρ + R)
def dMin (ρ : ℚ) : ℚ := 10^6 * poolQ ρ

section K5713

example : meanQ (5713/4002:ℚ) ≤ 40000/10^6 := by decide +kernel
example : aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) ≤ 22451 := by decide +kernel
example : dMin (5713/4002:ℚ) ≤ 3200 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 10000 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 12500 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 15000 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 17500 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 20000 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 22500 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 25000 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 27500 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 30000 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 32500 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 35000 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 37500 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 40000 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 42500 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 45000 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 47500 := by decide +kernel
example : (10^6 * meanQ (5713/4002:ℚ) : ℚ) ≤ 50000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 1000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 1500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 2000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 2500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 3000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 3500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 4000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 4500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 5000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 5500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 6000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 6500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 7000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 7500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 8000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 8500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 9000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 9500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 10000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 10500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 11000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 11500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 12000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 12500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 13000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 13500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 14000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 14500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 15000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 15500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 16000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 16500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 17000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 17500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 18000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 18500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 19000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 19500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 20000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 21000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 22000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 22400 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 22451 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 23000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 24000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 26000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 30000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) : ℚ) ≤ 40000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 1000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 1500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 2000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 2500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 3000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 3500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 4000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 4500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 5000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 5500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 6000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 6500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 7000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 7500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 8000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 8500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 9000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 9500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 10000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 10500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 11000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 11500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 12000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 12500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 13000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 13500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 14000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 14500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 15000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 15500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 16000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 16500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 17000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 17500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 18000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 18500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 19000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 19500 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 20000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 21000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 22000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 22400 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 22451 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 23000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 24000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 26000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 30000 := by decide +kernel
example : (dMin (5713/4002:ℚ) : ℚ) ≤ 40000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 1000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 1500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 2000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 2500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 3000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 3500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 4000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 4500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 5000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 5500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 6000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 6500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 7000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 7500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 8000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 8500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 9000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 9500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 10000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 10500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 11000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 11500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 12000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 12500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 13000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 13500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 14000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 14500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 15000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 15500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 16000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 16500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 17000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 17500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 18000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 18500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 19000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 19500 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 20000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 21000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 22000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 22400 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 22451 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 23000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 24000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 26000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 30000 := by decide +kernel
example : (aMin (5713/4002:ℚ) (30980811/151000000000000:ℚ) + dMin (5713/4002:ℚ) : ℚ) ≤ 40000 := by decide +kernel

end K5713

section K4379

example : meanQ (4379/4002:ℚ) ≤ 40000/10^6 := by decide +kernel
example : aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) ≤ 22451 := by decide +kernel
example : dMin (4379/4002:ℚ) ≤ 3200 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 10000 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 12500 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 15000 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 17500 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 20000 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 22500 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 25000 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 27500 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 30000 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 32500 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 35000 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 37500 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 40000 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 42500 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 45000 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 47500 := by decide +kernel
example : (10^6 * meanQ (4379/4002:ℚ) : ℚ) ≤ 50000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 1000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 1500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 2000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 2500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 3000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 3500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 4000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 4500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 5000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 5500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 6000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 6500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 7000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 7500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 8000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 8500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 9000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 9500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 10000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 10500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 11000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 11500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 12000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 12500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 13000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 13500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 14000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 14500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 15000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 15500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 16000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 16500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 17000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 17500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 18000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 18500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 19000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 19500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 20000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 21000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 22000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 22400 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 22451 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 23000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 24000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 26000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 30000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) : ℚ) ≤ 40000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 1000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 1500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 2000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 2500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 3000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 3500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 4000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 4500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 5000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 5500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 6000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 6500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 7000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 7500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 8000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 8500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 9000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 9500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 10000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 10500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 11000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 11500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 12000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 12500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 13000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 13500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 14000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 14500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 15000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 15500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 16000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 16500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 17000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 17500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 18000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 18500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 19000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 19500 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 20000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 21000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 22000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 22400 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 22451 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 23000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 24000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 26000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 30000 := by decide +kernel
example : (dMin (4379/4002:ℚ) : ℚ) ≤ 40000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 1000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 1500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 2000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 2500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 3000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 3500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 4000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 4500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 5000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 5500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 6000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 6500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 7000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 7500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 8000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 8500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 9000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 9500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 10000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 10500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 11000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 11500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 12000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 12500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 13000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 13500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 14000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 14500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 15000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 15500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 16000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 16500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 17000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 17500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 18000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 18500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 19000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 19500 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 20000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 21000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 22000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 22400 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 22451 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 23000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 24000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 26000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 30000 := by decide +kernel
example : (aMin (4379/4002:ℚ) (157263/10^12:ℚ) + dMin (4379/4002:ℚ) : ℚ) ≤ 40000 := by decide +kernel

end K4379

end
end Short2755.Primary.RootGame.Alias29.Draw2754P.LedgerAt5713
