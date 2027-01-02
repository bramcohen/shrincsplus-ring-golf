import Uniform2752InteriorFoldTickDefs
import Mathlib.Tactic.Eval
import Lean.ToExpr

/-! Hyphen-free Base-90 `eval%` codec for `Uniform2752InteriorBandTicks_q*`. Generated. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.TickCodec
open Lean

private def b90 (c : UInt8) : Nat :=
  let n := c.toNat - 35
  if c.toNat > 92 then n - 2 else if c.toNat > 45 then n - 1 else n

def decTickRows2 (wn den baseL3 : Nat) (s : String) : List TickRow := Id.run do
  let bs := s.toUTF8
  let mut acc : List TickRow := []
  let mut i := 0
  while i < bs.size do
    let hdr := b90 (bs.get! i) * 90 + b90 (bs.get! (i + 1))
    i := i + 2
    let dl3 := hdr % 5
    let l3 := if dl3 == 4 then
      let v := b90 (bs.get! i); v
    else baseL3 + dl3
    if dl3 == 4 then i := i + 1
    let r1 := hdr / 5
    let f2 := r1 % 27 + 1
    let r2 := r1 / 27
    let f1 := r2 % 28 + 1
    let b := r2 / 28 != 0
    let mut f3 := 0
    for _ in [:l3] do
      f3 := f3 * 90 + b90 (bs.get! i)
      i := i + 1
    let f4 := (wn * f3 + den - 1) / den
    acc := (b, f1, f2, f3, f4) :: acc
  return acc.reverse

private def eBool : Expr := .const ``Bool []
private def eNat : Expr := .const ``Nat []
private def eTickRow : Expr := .const ``TickRow []
private def eNilTickRow : Expr := mkApp (.const ``List.nil [0]) eTickRow
private def eTrue : Expr := .const ``Bool.true []
private def eFalse : Expr := .const ``Bool.false []

private def prod2 (t1 t2 a b : Expr) : Expr :=
  mkApp4 (.const ``Prod.mk [0, 0]) t1 t2 a b

private def eP3 : Expr := mkApp2 (.const ``Prod [0, 0]) eNat eNat
private def eP2 : Expr := mkApp2 (.const ``Prod [0, 0]) eNat eP3
private def eP1 : Expr := mkApp2 (.const ``Prod [0, 0]) eNat eP2

private def tickRowToExpr (r : TickRow) : Expr :=
  let (b, f1, f2, f3, f4) := r
  prod2 eBool eP1 (if b then eTrue else eFalse)
    (prod2 eNat eP2 (mkRawNatLit f1)
      (prod2 eNat eP3 (mkRawNatLit f2)
        (prod2 eNat eNat (mkRawNatLit f3) (mkRawNatLit f4))))

private def listTickRowToExprAux (xs : List TickRow) : Expr :=
  xs.foldr (fun x acc => mkApp3 (.const ``List.cons [0]) eTickRow (tickRowToExpr x) acc) eNilTickRow

scoped instance (priority := high) listTickRowToExprInst : ToExpr (List TickRow) where
  toTypeExpr := mkApp (.const ``List [0]) eTickRow
  toExpr := listTickRowToExprAux

end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.TickCodec
