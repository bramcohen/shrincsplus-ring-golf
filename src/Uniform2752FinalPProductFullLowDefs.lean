import Uniform2752FinalPProductFullLowBuild
import Mathlib.Tactic.Eval

/-!
Statement and proofs; built by the lead before landing.

Statement first. `B6-3` constructive `eval%` materialization of the six balanced 72-bit
factor-quad trees `kt0..kt5 : KeyTree` directly from `Uniform2754.Small.Packed.Dense.S0..S5.data`,
eliminating `1.10 MB` of stored AST literals while producing bit-for-bit identical `kt0..kt5`,
`lowBank0..lowBank5`, and `fullLow`.
Namespace `Uniform2754.ChainDetailed.Product`.
Status of pieces: definitions only (status (a); kernel verification against `Spill.plane0..5`
lives in `Uniform2752FinalPProductFullLowShape0..5` and `Uniform2752FinalPProductFullLowV2`).
-/
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false

private def keyTreeToExpr : KeyTree → Lean.Expr
  | .leaf a b c d =>
    Lean.mkAppN (.const ``KeyTree.leaf [])
      #[Lean.mkRawNatLit a, Lean.mkRawNatLit b, Lean.mkRawNatLit c, Lean.mkRawNatLit d]
  | .node s l r =>
    Lean.mkAppN (.const ``KeyTree.node []) #[Lean.mkRawNatLit s, keyTreeToExpr l, keyTreeToExpr r]

local instance : Lean.ToExpr KeyTree where
  toExpr := keyTreeToExpr
  toTypeExpr := .const ``KeyTree []

private def dedupSorted : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x == y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

private def buildKeyTreeRec (keys : Array ℕ) : ℕ → ℕ → KeyTree
  | 0, lo =>
    let k := keys.getD lo 0
    if k < 2 ^ 72 then
      .leaf
        (Uniform2754.Small.Packed.Profile.part k 0)
        (Uniform2754.Small.Packed.Profile.part k 1)
        (Uniform2754.Small.Packed.Profile.part k 2)
        (Uniform2754.Small.Packed.Profile.part k 3)
    else .leaf k 0 0 0
  | d + 1, lo =>
    let half := 2 ^ d
    let split := keys.getD (lo + half) 0
    .node split (buildKeyTreeRec keys d lo) (buildKeyTreeRec keys d (lo + half))

private def buildKeyTreeFromPlane (depth s : ℕ) (p : Uniform2754.Small.Packed.Dense.Plane) : KeyTree :=
  let L := planeSide s
  let raw := foldRange (fun acc1 x =>
    foldRange (fun acc2 y =>
      foldRange (fun acc3 z =>
        foldRange (fun acc4 w =>
          let code := Uniform2754.Small.Packed.Dense.slot (p x y) (z * L + w)
          if code == 0 then acc4 else (code % 2 ^ 72) :: acc4)
          acc3 L)
        acc2 L)
      acc1 L)
    [] L
  let uniq := dedupSorted (raw.mergeSort (· ≤ ·))
  let target := 2 ^ depth
  let padCount := target - uniq.length
  let pads := (List.range padCount).map fun idx => 2 ^ 72 + idx
  let arr := (uniq ++ pads).toArray
  buildKeyTreeRec arr depth 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def kt0 : KeyTree := eval% buildKeyTreeFromPlane 9 0 Uniform2754.Small.Packed.Dense.S0.data

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def lowBank0 : CellCommon.NatBank := eval%
  buildShapeLowBank 10 9 kt0 0 Uniform2754.Small.Packed.Dense.S0.data

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def kt1 : KeyTree := eval% buildKeyTreeFromPlane 9 1 Uniform2754.Small.Packed.Dense.S1.data

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def lowBank1 : CellCommon.NatBank := eval%
  buildShapeLowBank 14 9 kt1 1 Uniform2754.Small.Packed.Dense.S1.data

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def kt2 : KeyTree := eval% buildKeyTreeFromPlane 10 2 Uniform2754.Small.Packed.Dense.S2.data

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def lowBank2 : CellCommon.NatBank := eval%
  buildShapeLowBank 14 10 kt2 2 Uniform2754.Small.Packed.Dense.S2.data

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def kt3 : KeyTree := eval% buildKeyTreeFromPlane 11 3 Uniform2754.Small.Packed.Dense.S3.data

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def lowBank3 : CellCommon.NatBank := eval%
  buildShapeLowBank 14 11 kt3 3 Uniform2754.Small.Packed.Dense.S3.data

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def kt4 : KeyTree := eval% buildKeyTreeFromPlane 12 4 Uniform2754.Small.Packed.Dense.S4.data

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def lowBank4 : CellCommon.NatBank := eval%
  buildShapeLowBank 14 12 kt4 4 Uniform2754.Small.Packed.Dense.S4.data

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def kt5 : KeyTree := eval% buildKeyTreeFromPlane 11 5 Uniform2754.Small.Packed.Dense.S5.data

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def lowBank5 : CellCommon.NatBank := eval%
  buildShapeLowBank 14 11 kt5 5 Uniform2754.Small.Packed.Dense.S5.data

/-- Full-rank linear survivor coefficient lookup `fullLow s k m i` (`s < 6`, `k + m ≤ 28`, `i ≤ k + m`). -/
def fullLow (s k m i : ℕ) : ℕ :=
  if natLeBool (k + m) 28 && natLeBool i (k + m) then
    match s with
    | 0 => if m == 0 then lowBank0.get (k * 29 + i) else 0
    | 1 => lowBank1.get (triRank28 k m * 29 + i)
    | 2 => lowBank2.get (triRank28 k m * 29 + i)
    | 3 => lowBank3.get (triRank28 k m * 29 + i)
    | 4 => lowBank4.get (triRank28 k m * 29 + i)
    | 5 => lowBank5.get (triRank28 k m * 29 + i)
    | _ => 0
  else 0

end Uniform2754.ChainDetailed.Product
