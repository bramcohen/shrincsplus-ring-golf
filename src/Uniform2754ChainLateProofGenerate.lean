import Uniform2754ChainLateProofCheck
import Lean.Elab.Term
import Std.Data.HashMap

/-! Rebuild the late-count graph from its height. The elaborator supplies data,
not a proof: the row modules still run `check` with `decide +kernel`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Generate
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Lean Elab Term

private structure Graph where
  index : Std.HashMap (Int × Int) Nat := {}
  nodes : Array Node := #[]

/-- A legal edge strictly increases the right endpoint, up to `size h`.
Number nodes in postorder, so every packed child index points backwards. -/
private def visit (h : Nat) : Nat → Int → Int → StateT Graph (Except String) Nat
  | 0, _, _ => throw "path exceeded the interval width"
  | fuel+1, l, r => do
    if let some j := (← get).index[(l,r)]? then return j
    let mut keys := 0
    let mut price := if r = size h then 1 else 0
    for i in [:h] do
      if Cover.legal h l r i then
        let j ← visit h fuel r (Cover.R h i (Cover.tile h r i).2)
        let some a := (← get).nodes[j]? | throw "missing child"
        keys := keys + (j <<< (13*i))
        price := price + radix * (a.price % radix^30)
    let j := (← get).nodes.size
    if j ≥ 8192 then throw "node index does not fit the 13-bit key"
    modify fun g => ⟨g.index.insert (l,r) j, g.nodes.push ⟨l,r,keys,price⟩⟩
    return j

private def leaf (a : Node) (_ : Nat) := a
private def branch (split : Nat) (left right : Nat → Node) (j : Nat) :=
  if j < split then left j else right j

/-- Emit a balanced lookup function. Kernel reduction follows only the selected
branch; it never has to traverse the prefix of a list of thousands of nodes. -/
private def lookupExpr (nodes : Array Node) : Nat → Nat → Nat → TermElabM Expr
  | 0, _, _ => throwError "table exceeds the 13-bit key space"
  | fuel+1, lo, hi => do
    if hi = lo + 1 then
      let some a := nodes[lo]? | throwError "missing row {lo}"
      return mkApp (mkConst ``leaf) (mkApp4 (mkConst ``Node.mk)
        (toExpr a.l) (toExpr a.r) (mkRawNatLit a.keys) (mkRawNatLit a.price))
    let mid := (lo+hi)/2
    return mkApp3 (mkConst ``branch) (mkRawNatLit mid)
      (← lookupExpr nodes fuel lo mid) (← lookupExpr nodes fuel mid hi)

elab "lateTable% " h:num count:num : term => do
  let height := h.getNat
  unless 2 ≤ height && height ≤ 11 do throwError "expected a height from 2 through 11"
  match (visit height ((size height).toNat + 1) (-1) 0).run {} with
  | .error msg => throwError "{msg}"
  | .ok (root, g) =>
    unless root + 1 = g.nodes.size && g.nodes.size = count.getNat do
      throwError "expected {count.getNat} rows, got {g.nodes.size} with root {root}"
    let tree ← lookupExpr g.nodes 14 0 g.nodes.size
    let zero := mkApp (mkConst ``leaf) (mkApp4 (mkConst ``Node.mk)
      (toExpr (0 : Int)) (toExpr (0 : Int)) (mkRawNatLit 0) (mkRawNatLit 0))
    return mkApp3 (mkConst ``branch) (mkRawNatLit g.nodes.size) tree zero

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Generate
