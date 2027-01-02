import Uniform2754LateWeightedCache
import Mathlib.Tactic.Eval
import Lean.ToExpr

/-! Hyphen-free Base-90 `eval%` codec for `LateWeightedCosts*` and `LateWeightedMoments*`. Generated. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted.Rank.TreeCodec
open Lean

private def b90 (c : UInt8) : Nat :=
  let n := c.toNat - 35
  if c.toNat > 92 then n - 2 else if c.toNat > 45 then n - 1 else n

private def unkey (k : Nat) : List Nat := Id.run do
  let mut n := k
  let mut acc : List Nat := []
  while n > 1 do
    acc := (n % 16) :: acc
    n := n / 16
  return acc

private def buildTree (arr : Array (Nat × List Nat × Nat)) (lo hi : Nat) : Tree :=
  if hi ≤ lo + 1 then
    let (_, ms, v) := arr.getD lo (1, [], 0)
    .leaf ms v
  else
    let mid := (lo + hi) / 2
    let cut := (arr.getD mid (1, [], 0)).1
    .fork cut (buildTree arr lo mid) (buildTree arr mid hi)
termination_by hi - lo

def decTree (s : String) : Tree := Id.run do
  let bs := s.toUTF8
  let mut arr : Array (Nat × List Nat × Nat) := #[]
  let mut i := 0
  let mut prevK := 0
  while i < bs.size do
    let h := b90 (bs.get! i)
    i := i + 1
    let lk := h / 15 + 1
    let lv := h % 15
    let mut dk := 0
    for _ in [:lk] do
      dk := dk * 90 + b90 (bs.get! i)
      i := i + 1
    let mut v := 0
    for _ in [:lv] do
      v := v * 90 + b90 (bs.get! i)
      i := i + 1
    prevK := prevK + dk
    arr := arr.push (prevK, unkey prevK, v)
  return buildTree arr 0 arr.size

private def eNat : Expr := .const ``Nat []
private def eNilNat : Expr := mkApp (.const ``List.nil [0]) eNat

private def listNatToExpr (xs : List Nat) : Expr :=
  xs.foldr (fun n acc => mkApp3 (.const ``List.cons [0]) eNat (mkRawNatLit n) acc) eNilNat

private def treeToExprAux : Tree → Expr
  | .leaf ms v => mkApp2 (.const ``Tree.leaf []) (listNatToExpr ms) (mkRawNatLit v)
  | .fork cut l r => mkApp3 (.const ``Tree.fork []) (mkRawNatLit cut) (treeToExprAux l) (treeToExprAux r)

scoped instance (priority := high) treeToExprInst : ToExpr Tree where
  toTypeExpr := .const ``Tree []
  toExpr := treeToExprAux

theorem fk {p : List Nat → Nat → Bool} {k : Nat} {l r : Tree}
    (hl : l.check p = true) (hr : r.check p = true) :
    (Tree.fork k l r).check p = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem lf {p : List Nat → Nat → Bool} {t : Tree}
    (h : t.check p = true := by decide +kernel) : t.check p = true := h

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted.Rank.TreeCodec
