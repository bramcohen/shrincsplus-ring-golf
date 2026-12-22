import Lean
namespace Uniform2754.WarmRoutes
open Lean Elab Term
private def pair (α β x y : Expr) : Expr :=
  mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) α β x y

/-- Decode signed endpoint proposals. The route proof checks their complete
polynomial identity and the admissible range of each endpoint. -/
elab "warmEdges% " count:num word:num : term => do
  let nat := Lean.mkConst ``Nat
  let int := Lean.mkConst ``Int
  let cut := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) nat nat
  let edge := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) cut nat
  let entry := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) edge int
  let n := word.getNat
  let entries := (List.range count.getNat).map fun j =>
    let t := (n >>> (32*j)) % 2^32
    let v := pair nat nat (mkRawNatLit (t / 2^30)) (mkRawNatLit (t / 2^28 % 4))
    let e := pair cut nat v (mkRawNatLit (t / 2^21 % 128))
    let z := t % 2^20
    let signed := if t.testBit 20 then mkApp (Lean.mkConst ``Int.negSucc) (mkRawNatLit (z-1))
      else mkApp (Lean.mkConst ``Int.ofNat) (mkRawNatLit z)
    pair edge int e signed
  Meta.mkListLit entry entries
end Uniform2754.WarmRoutes
