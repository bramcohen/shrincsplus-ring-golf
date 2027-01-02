import Uniform2754RimArithmeticEndIntervalBridge
import Uniform2754RimArithmeticScaleAdaptiveAll
import Mathlib.Tactic.Eval

/-!
Statement and proofs; built by the lead before landing.

Statement first. `B6-5d` parallel-DAG memoized `eval%` materialization of `Early34.grid`
(`350` rows across `10` triangular `(a, b)` blocks) directly from `Adaptive.lateRoutes` and
`shelf 34 1024 (trim 34)`, eliminating `1.20 MB` of stored hex literals with zero `TrimBlock`
dependencies.
Namespace `Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34`.
Status of pieces: pure computable definitions only (status (a), zero open inputs).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34

set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def n := 34
def w := 1568

namespace FastLit
private def intToExpr : ℤ → Lean.Expr
  | .ofNat k => Lean.mkApp (.const ``Int.ofNat []) (Lean.mkRawNatLit k)
  | .negSucc k => Lean.mkApp (.const ``Int.negSucc []) (Lean.mkRawNatLit k)

scoped instance : Lean.ToExpr ℤ where
  toExpr := intToExpr
  toTypeExpr := .const ``Int []
end FastLit

private def buildEarly34Grid : Cap.Grid :=
  let baseShelf := shelf 34 1024 (trim 34)
  let pArr : Array (Array Data) := Array.ofFn (n := 16) fun idxFin =>
    let a := idxFin.val / 4
    let b := idxFin.val % 4
    Array.ofFn (n := 35) fun jFin => baseShelf (a, b) jFin.val
  let pLate : Shelf := fun v j =>
    if v.1 < 4 ∧ v.2 < 4 ∧ j < 35 then
      (pArr.getD (v.1 * 4 + v.2) #[]).getD j (0, 0)
    else baseShelf v j
  let buildBlock (a b : ℕ) : List (List ℤ) :=
    if a == b && a ≥ 2 then
      List.replicate 35 []
    else
      let cached := (Adaptive.lateRoutes (a, b)).map fun z =>
        (compressed 1024 z.1, columns 56 pLate z)
      (List.range 35).map fun c =>
        (List.range (35 - c)).map fun h =>
          cached.foldl (fun acc p => acc + split 34 1024 p.1 p.2 c h) 0
  let blocks : List (ℕ × ℕ) :=
    [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 3), (1, 3), (2, 3), (3, 3)]
  blocks.flatMap fun p => buildBlock p.1 p.2

open FastLit in
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def grid : Cap.Grid := eval% buildEarly34Grid

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34
