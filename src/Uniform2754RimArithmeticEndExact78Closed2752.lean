import Uniform2754RimArithmeticEndCross
import Uniform2754RimArithmeticColumn
import Uniform2754RimArithmeticScaleCenter
import Uniform2754RimArithmeticEndCenter
import Uniform2754RimArithmeticOne
import Uniform2754RimArithmeticDouble
import Uniform2754RimArithmeticSide
import Uniform2754RimArithmeticFusionEarly34DataClosed2752
import Mathlib.Tactic.Eval

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
set_option maxHeartbeats 13000000
set_option maxRecDepth 29000

private def buildCandidate78 : Ledger :=
  let g0 : ℕ → ℤ := fun i => centerValues[i]?.getD 0
  let s1Arr : Array ℤ := Array.ofFn (n := 79) fun i => columnStep centerPacked g0 i.val
  let s1 : ℕ → ℤ := fun i => s1Arr.getD i 0
  let col0 : Array ℕ := Array.ofFn (n := 79) fun c => (columnStep centerPacked s1 c.val).toNat
  let col1 : Array ℕ := Array.ofFn (n := 78) fun c =>
    (Linear.fast Linear.massOne 179 Linear.u Linear.v c.val).toNat
  let col2 : Array ℕ := Array.ofFn (n := 77) fun c =>
    (Linear.second 179 Linear.u Linear.v Linear.w Linear.side c.val).toNat
  let eShelf := Fusion.shelf 34 1568 (Cap.lookup 3 34 Fusion.ClosedEarly34.grid)
  let eArr : Array (Array Fusion.Data) := Array.ofFn (n := 16) fun idxFin =>
    let a := idxFin.val / 4
    let b := idxFin.val % 4
    Array.ofFn (n := 35) fun jFin => eShelf (a, b) jFin.val
  let pEarly : Fusion.Shelf := fun v j =>
    if v.1 < 4 ∧ v.2 < 4 ∧ j < 35 then
      (eArr.getD (v.1 * 4 + v.2) #[]).getD j (0, 0)
    else eShelf v j
  let cached := Adaptive.earlyRoutes.map fun z =>
    (Fusion.compressed 1568 z.1, Fusion.columns 179 pEarly z)
  let scale44 : ℕ := 1070755200000 ^ 44
  (List.range 79).map fun c =>
    (List.range (79 - c)).map fun h =>
      if h == 0 then col0.getD c 0
      else if h == 1 then col1.getD c 0
      else if h == 2 then col2.getD c 0
      else if c < 6 && c + h ≤ 34 then
        scale44 * (cached.foldl (fun acc p => acc + Fusion.split 34 1568 p.1 p.2 c h) 0).toNat
      else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def candidate78 : Ledger := eval% buildCandidate78

theorem candidate78Checked : crossTest 78 candidate78 = true := by decide +kernel

theorem candidate78_le (c h : ℕ) (hc : c+h ≤ 78) :
    (get (lookup candidate78 c) h : ℚ) / paddedDen 78 h ≤ limit sparseReceipt c h :=
  crossReceipt candidate78Checked c h hc (by decide)

#print axioms candidate78Checked
#print axioms candidate78_le
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
