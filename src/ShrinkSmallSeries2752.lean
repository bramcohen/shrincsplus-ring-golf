import Uniform2754SmallSeed
import Mathlib.Tactic.Eval
import Lean.ToExpr
namespace Uniform2754.Small.Packed.Series

def deriveWord (n u b nextWord : Nat) : Nat :=
  let p := num u b
  let q := den u b
  let f := raw (hist low u b) (denominator u b) (get nextWord)
  (List.range (n+1)).foldr (fun k rest =>
    let N := n-k
    let x := word N (f k)
    let t := (List.range (N+1)).foldl (fun acc w =>
      let v := limb R0 ((1+4*R0)^w*((q+p*R0)^(N-w)*x)) N
      max acc (ceilDiv (v*100^w) (q^(N-w)*111^w))) 0
    t + (rest <<< 256)) 0

def buildSmallWords (n t11 : Nat) : List Nat :=
  let t10 := deriveWord n 16 10 t11
  let t9 := deriveWord n 16 9 t10
  let t8 := deriveWord n 16 8 t9
  let t7 := deriveWord n 16 7 t8
  let t6 := deriveWord n 16 6 t7
  let t5 := deriveWord n 16 5 t6
  let t16_4 := deriveWord n 16 4 t5
  let t32_4 := deriveWord n 32 4 t5
  let t64_4 := deriveWord n 64 4 t5
  let t16_3 := deriveWord n 16 3 t16_4
  let t32_3 := deriveWord n 32 3 t32_4
  let t64_3 := deriveWord n 64 3 t64_4
  let t16_2 := deriveWord n 16 2 t16_3
  let t32_2 := deriveWord n 32 2 t32_3
  let t64_2 := deriveWord n 64 2 t64_3
  let t16_1 := deriveWord n 16 1 t16_2
  let t32_1 := deriveWord n 32 1 t32_2
  let t64_1 := deriveWord n 64 1 t64_2
  let t16_0 := deriveWord n 16 0 t16_1
  let t32_0 := deriveWord n 32 0 t32_1
  let t64_0 := deriveWord n 64 0 t64_1
  [t16_0, t16_1, t16_2, t16_3, t16_4, t5, t6, t7, t8, t9, t10, t11,
   t32_0, t32_1, t32_2, t32_3, t32_4,
   t64_0, t64_1, t64_2, t64_3, t64_4]

def valOfList (ws : List Nat) : ℕ → ℕ → ℕ
  | 16, b => if b < 12 then ws.getD b 0 else 0
  | 32, b => if b < 5 then ws.getD (12 + b) 0 else 0
  | 64, b => if b < 5 then ws.getD (17 + b) 0 else 0
  | _, _ => 0

theorem verifiedOf (n : ℕ) (z : ℕ → ℕ → ℕ) {u b : ℕ}
    (hu : u=16 ∨ u=32 ∨ u=64) (hb : b<11)
    (p0 : checks n (lookup z) 16 0 5 = true := by decide +kernel)
    (p1 : checks n (lookup z) 32 0 5 = true := by decide +kernel)
    (p2 : checks n (lookup z) 64 0 5 = true := by decide +kernel)
    (p3 : checks n (lookup z) 16 5 6 = true := by decide +kernel) :
    test low n (lookup z) u b = true :=
  Series.split (z:=z) hu hb p0 p1 p2 p3

namespace FastList
open Lean
private def eNat : Expr := .const ``Nat []
private def eNilNat : Expr := mkApp (.const ``List.nil [0]) eNat
scoped instance (priority := high) listNatToExpr : ToExpr (List Nat) where
  toTypeExpr := mkApp (.const ``List [0]) eNat
  toExpr xs := xs.foldr (fun k acc => mkApp3 (.const ``List.cons [0]) eNat (mkRawNatLit k) acc) eNilNat
end FastList

end Uniform2754.Small.Packed.Series
