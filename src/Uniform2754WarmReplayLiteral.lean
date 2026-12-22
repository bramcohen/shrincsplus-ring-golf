import Lean
namespace Uniform2754.WarmLiterals
open Lean Elab Term

/-- Propose a straight-line function of the two exponents. Each generated
specialization is checked by reflexivity against the projected profile. -/
elab "warmScore% " width:num len:num table:num : term => do
  let op (n : Name) := mkApp2 (Lean.mkConst n)
  let nat := Lean.mkConst ``Nat
  let w := table.getNat
  let mut s := mkRawNatLit 0
  for i in (List.range len.getNat).reverse do
    let z := w >>> (100*i)
    let field (j : Nat) := (z >>> (20*j)) % 2^20
    let a := mkRawNatLit (field 0 + (field 1 <<< width.getNat))
    let x := mkRawNatLit (field 2 + (field 3 <<< width.getNat))
    let q := op ``Nat.mul (op ``Nat.pow a (.bvar 1)) (op ``Nat.pow x (.bvar 0))
    s := op ``Nat.add (op ``Nat.mul (mkRawNatLit (field 4)) q) s
  return .lam `c nat (.lam `f nat s .default) .default

private def pairT (a b : Expr) := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) a b
private def pairV (a b x y : Expr) := mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) a b x y

elab "warmProfiles% " len:num table:num : term => do
  let nat := Lean.mkConst ``Nat
  let nn := pairT nat nat
  let triple := pairT nat nn
  let feats := mkApp (Lean.mkConst ``List [.zero]) triple
  let profile := pairT nat (pairT nat feats)
  let w := table.getNat
  let rows ← (List.range len.getNat).mapM fun i => do
    let z := w >>> (300*i)
    let field (j : Nat) := mkRawNatLit ((z >>> (20*j)) % 2^20)
    let parts := (List.range 4).map fun j =>
      pairV nat nn (field (2+3*j)) (pairV nat nat (field (3+3*j)) (field (4+3*j)))
    let ps ← Meta.mkListLit triple parts
    let p := pairV nat (pairT nat feats) (field 0) (pairV nat feats (field 1) ps)
    pure (pairV profile nat p (field 14))
  Meta.mkListLit (pairT profile nat) rows

elab "warmHex%[" ns:num,* "]" : term => do
  let mut x := 0
  for n in ns.getElems do
    x := (x <<< 2048) + n.getNat
  return mkApp (Lean.mkConst ``Int.ofNat) (mkRawNatLit x)
end Uniform2754.WarmLiterals
