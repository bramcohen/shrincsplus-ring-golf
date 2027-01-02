import Lean.ToExpr
import Mathlib.Tactic.Eval
import Std.Data.HashMap
import Uniform2752SweepTransfer

/-!
# Universal deduplicated transfer DAG (`guard = false` and `guard = true`)

Computes `plainLayers`, `guardInit`, and `guardLayers` directly from
`SweepTransfer.columnsAt` and `SweepTransfer.rollRows` via `eval%` (matching
`Uniform2754WorkerThreeEarlyRates.graph(guard)` bit-for-bit).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransferGraph
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransfer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 200000

namespace FastLit
open Lean
scoped instance (priority := high) natToExpr : ToExpr Nat where
  toTypeExpr := .const ``Nat []
  toExpr n := mkRawNatLit n
end FastLit

private def vecLt (a b : Array ℕ) : Bool := Id.run do
  for i in [:min a.size b.size] do
    if a[i]! != b[i]! then return a[i]! < b[i]!
  return a.size < b.size

private def pairLt (p q : Array ℕ × Array ℕ) : Bool :=
  vecLt p.1 q.1 || (p.1 == q.1 && vecLt p.2 q.2)

private def dedupSort {α : Type} [BEq α] [Inhabited α] (lt : α → α → Bool) (xs : Array α) :
    Array α := Id.run do
  let sorted := xs.qsort lt
  let mut out : Array α := #[]
  for x in sorted do
    if out.isEmpty || !(out[out.size - 1]! == x) then
      out := out.push x
  return out

private def buildGraph (guard : Bool) :
    Array (Array ℕ × Array ℕ) × Array (ℕ × Array (Array ℕ) × Array (ℕ × ℕ)) := Id.run do
  let low := if guard then 512 else 1024
  let radix := 2049
  let mut initial : Array (Array ℕ × Array ℕ) := #[]
  let mut rows : Array (Array ℕ) := #[]
  if guard then
    let f9 := columnsAt 9
    let pairs := Array.ofFn (n := 1537) fun j =>
      let z := 512 + j.val
      (f9.getD z #[], f9.getD ((z + 2049 - 384) % 2049) #[])
    initial := dedupSort pairLt pairs
    rows := #[pairs.map fun p => ((initial.findIdx? (· == p)).getD 0) * radix]
  else
    rows := #[Array.replicate 513 0]
  let mut layers : Array (ℕ × Array (Array ℕ) × Array (ℕ × ℕ)) := #[]
  for idx in [:10] do
    let n := 10 + idx
    let f := columnsAt n
    let forms := dedupSort vecLt f
    let fIds := f.map fun v => (forms.findIdx? (· == v)).getD 0
    let joined := rollRows rows fIds n low
    let mut states : Std.HashMap ℕ ℕ := {}
    let mut edges : Array (ℕ × ℕ) := #[]
    let mut nextRows : Array (Array ℕ) := Array.mkEmpty joined.size
    for row in joined do
      let mut nextRow : Array ℕ := Array.mkEmpty row.size
      for x in row do
        let idx := states.getD x states.size
        if idx == states.size then
          states := states.insert x idx
          edges := edges.push (x / radix, x % radix)
        nextRow := nextRow.push (idx * radix)
      nextRows := nextRows.push nextRow
    rows := nextRows
    layers := layers.push (n, forms, edges)
  return (initial, layers)

open scoped FastLit in
def plainLayers : Array (ℕ × Array (Array ℕ) × Array (ℕ × ℕ)) :=
  eval% (buildGraph false).2

open scoped FastLit in
def guardInit : Array (Array ℕ × Array ℕ) :=
  eval% (buildGraph true).1

open scoped FastLit in
def guardLayers : Array (ℕ × Array (Array ℕ) × Array (ℕ × ℕ)) :=
  eval% (buildGraph true).2

/-- Fast DAG evaluation of `transfer(choices, s, guard)`. -/
def evalTransferDAG (choices : Array (Array ℕ)) (s : ℕ) (guard : Bool) : ℕ :=
  let initVals : Array ℕ :=
    if guard then
      let A := choices.getD (s - 9) #[]
      guardInit.map fun (x, y) => max (dot8 A x) (dot8 A y)
    else #[0]
  let layers := if guard then guardLayers else plainLayers
  let finalVals := layers.foldl (fun (vals : Array ℕ) (layer : ℕ × Array (Array ℕ) × Array (ℕ × ℕ)) =>
    let (n, forms, edges) := layer
    if n > s then vals
    else
      let A := choices.getD (s - n) #[]
      let new := forms.map (dot8 A)
      edges.map fun (i, j) => vals.getD i 0 + new.getD j 0) initVals
  finalVals.foldl max 0

/-- Fast triple transfer checker using the deduplicated DAG. -/
def checkTripleTransferDAG (tr : SweepSelectionCert.TripleCertData)
    (sp : SweepDirected.SweepParams) : Bool :=
  let u := 16 * 2 ^ tr.k
  let choices : Array (Array ℕ) :=
    Array.ofFn (n := 36) fun t => ((tr.early.getD t.val ⟨0, 0, []⟩).A).toArray
  let okTurns := (List.range 46).all fun s =>
    let x := if u * 2^s ≤ 1024 then 0 else evalTransferDAG choices s false
    checkTurnPrice u tr.q tr.e s x (tr.P.getD s 0) choices
  let xg := evalTransferDAG choices 44 true
  let okGuard := checkGuardPrice u tr.q tr.e xg tr.g choices
  let okBlockP := (List.range 11).all fun b =>
    let mx := max (max (tr.P.getD (4*b) 0) (tr.P.getD (4*b+1) 0))
                  (max (tr.P.getD (4*b+2) 0) (tr.P.getD (4*b+3) 0))
    decide (mx ≤ sp.P.getD b 0)
  let okRho := (List.range 44).all fun s =>
    decide (tr.rho88.getD s 0 ≤ sp.rho.getD s 0)
  let okG := decide (tr.g ≤ sp.guard)
  okTurns && okGuard && okBlockP && okRho && okG

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransferGraph
