import Uniform2752ChildRepairTree
import Mathlib.Tactic.Eval

namespace Uniform2752.ChildRepair.LowReplay
open Uniform2752.Reuse

/-- Emit consecutive endpoints using the least integral amount for each bill.
The certificate still checks every row, including changes of line. -/
def rows (m h : Nat) : List Line → List Nat → Nat → Nat → List Row
  | l :: ls, u :: us, p, k =>
    let S := 2^64
    let D := l.scale * S
    let run := (List.range' (p+1) u).map fun T =>
      let N := l.intercept * S + l.slope * m * (T * S + h)
      Row.mk T ((N + D - 1) / D) k
    run ++ rows m h ls us (p+u) (k+1)
  | _, _, _, _ => []

def readLines (len data : Nat) : List (Line × Nat) :=
  (List.range len).map fun i =>
    let v := data >>> (116*i)
    (⟨2^64 + v % 2^61, (v >>> 61) % 2^44, 1⟩, (v >>> 105) % 2048)

def expand (m h : Nat) (l : List (Line × Nat)) :=
  rows m h (l.map Prod.fst) (l.map Prod.snd) 0 0

scoped instance rowToExpr : Lean.ToExpr Row where
  toTypeExpr := Lean.mkConst ``Row
  toExpr r := Lean.mkApp3 (Lean.mkConst ``Row.mk) (Lean.mkRawNatLit r.last)
    (Lean.mkRawNatLit r.amount) (Lean.mkRawNatLit r.ix)

end Uniform2752.ChildRepair.LowReplay
