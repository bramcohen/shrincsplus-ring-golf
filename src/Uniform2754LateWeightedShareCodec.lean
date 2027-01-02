import Uniform2754LateWeightedShare
import Mathlib.Tactic.Eval
import Lean.ToExpr

/-! Hyphen-free Base-90 `eval%` codec and `Stage` helper for `Uniform2754LateWeightedShareR*`. Generated. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted.Fast.ShareCodec
open Lean

private def b90 (c : UInt8) : Nat :=
  let n := c.toNat - 35
  if c.toNat > 92 then n - 2 else if c.toNat > 45 then n - 1 else n

def decRecipes (s : String) : List Recipe := Id.run do
  let bs := s.toUTF8
  let mut acc : List Recipe := []
  let mut i := 0
  while i < bs.size do
    let ex := b90 (bs.get! i) * 90 + b90 (bs.get! (i + 1))
    let tl := 65537 + b90 (bs.get! (i + 2)) * 8100 + b90 (bs.get! (i + 3)) * 90 + b90 (bs.get! (i + 4))
    let ld := b90 (bs.get! (i + 5)) * 90 + b90 (bs.get! (i + 6))
    i := i + 7
    let mut dat := 0
    for _ in [:ld] do
      dat := dat * 90 + b90 (bs.get! i)
      i := i + 1
    acc := ⟨ex, tl, dat⟩ :: acc
  return acc.reverse

private def eRecipe : Expr := .const ``Recipe []
private def eNilRecipe : Expr := mkApp (.const ``List.nil [0]) eRecipe

private def recipeToExpr (r : Recipe) : Expr :=
  mkApp3 (.const ``Recipe.mk []) (mkRawNatLit r.excess) (mkRawNatLit r.tail) (mkRawNatLit r.data)

private def listRecipeToExprAux (xs : List Recipe) : Expr :=
  xs.foldr (fun x acc => mkApp3 (.const ``List.cons [0]) eRecipe (recipeToExpr x) acc) eNilRecipe

scoped instance (priority := high) listRecipeToExprInst : ToExpr (List Recipe) where
  toTypeExpr := mkApp (.const ``List [0]) eRecipe
  toExpr := listRecipeToExprAux

structure Stage (Fct : Factors) (r : Row) (t : ℕ) where
  g : Table
  v : F
  h : Suffix Fct r t g v

def Stage.last (Fct : Factors) (r : Row) : Stage Fct r (r.last + 1) :=
  ⟨Table.last, F.ofN 1, Suffix.last Fct r⟩

def Stage.step {Fct : Factors} {r : Row} {t : ℕ} (s : Stage Fct r (t + 1)) (ps : List Recipe) (i : ℕ)
    (ht : t ≤ r.last := by decide)
    (ck : (ps.getD i ⟨0, 0, 0⟩).check Fct r t s.g s.v = true := by decide +kernel) :
    Stage Fct r t :=
  let p := ps.getD i ⟨0, 0, 0⟩
  ⟨p.grid Fct r t s.g, p.nextRatio Fct r t, Suffix.extend p ht s.h ck⟩

theorem Stage.b {Fct : Factors} {r : Row} (s : Stage Fct r 0) (n cap : ℕ)
    (hn : n ≤ r.lanes := by decide)
    (ck : (s.g.initial (atLoad r n)).le ((F.ofN cap).divN (2^256)) := by decide +kernel) :
    Shared Fct (atLoad r n) cap :=
  s.h.shared hn cap ck

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted.Fast.ShareCodec
