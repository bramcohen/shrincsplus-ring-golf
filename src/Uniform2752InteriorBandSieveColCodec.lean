import Uniform2752InteriorBandSieveColGroups
import Uniform2752InteriorBandSieveBound
import Mathlib.Tactic.Eval
import Lean.ToExpr

/-! Hyphen-free Base-90 `eval%` codec for `Uniform2752InteriorBandSieveColData*`. Generated. -/

namespace Uniform2752InteriorBandSieveColData.Codec
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
open Lean

private def agesTab : Array (List Nat) := #[[], [3], [3,3], [3,3,3], [3,3,3,3], [3,3,3,4], [3,3,3,5], [3,3,4], [3,3,4,4], [3,3,4,5], [3,3,5], [3,3,5,5], [3,4], [3,4,4], [3,4,4,4], [3,4,4,5], [3,4,5], [3,4,5,5], [3,5], [3,5,5], [3,5,5,5], [4], [4,4], [4,4,4], [4,4,4,4], [4,4,4,5], [4,4,5], [4,5], [4,5,5], [5], [5,5], [5,5,5]]
private def multTab : Array Nat := #[1, 15, 225, 3375, 50625, 418500, 850500, 20925, 1297350, 5273100, 42525, 5358150, 930, 43245, 1787460, 10897740, 175770, 22147020, 1890, 178605, 15002820, 31, 961, 29791, 923521, 7507332, 181629, 3906, 369117, 63, 3969, 250047]
private def feeTab : Array Nat := #[91, 105, 195, 217, 225, 403, 441, 465, 819, 889, 945, 961, 1905, 1953, 3937, 3969, 8001]
private def lcpKTab : Array (Nat × Nat) := #[(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,1), (1,2), (1,3), (1,4), (2,1), (2,2), (2,3), (3,1), (3,2), (4,1)]

def decLeaves (s : String) : Array KLeaf := Id.run do
  let bs := s.toUTF8
  let mut out : Array KLeaf := Array.mkEmpty (bs.size / 4)
  let mut prevR : List Nat := []
  let mut prevF : Nat := 0
  let mut i := 0
  while i < bs.size do
    let c0 := b90 (bs.get! i)
    i := i + 1
    if c0 == 78 then
      let fi := b90 (bs.get! i)
      i := i + 1
      prevF := feeTab.getD fi 0
    else if c0 ≥ 62 then
      let (lcp, k) := lcpKTab.getD (c0 - 62) (0, 0)
      let mut tail : List Nat := []
      for _ in [:k] do
        tail := b90 (bs.get! i) :: tail
        i := i + 1
      prevR := prevR.take lcp ++ tail.reverse
    else
      let c1 := b90 (bs.get! i)
      let c2 := b90 (bs.get! (i + 1))
      i := i + 2
      let v := c0 * 8100 + c1 * 90 + c2
      let g := v / 32
      let ai := v % 32
      let ages := agesTab.getD ai []
      let mult := multTab.getD ai 1
      out := out.push ((prevR, ages, mult, prevF), g, [])
  return out

private def sliceList {α : Type} [Inhabited α] (arr : Array α) (lo hi : Nat) : List α := Id.run do
  let mut res : List α := []
  let mut j := hi
  while j > lo do
    j := j - 1
    res := arr[j]! :: res
  return res

private def buildKT (col : Nat) (arr : Array KLeaf) (lo hi : Nat) : KT CKey Profile :=
  if hi ≤ lo + 8 then
    .bucket (sliceList arr lo hi)
  else
    let mid := (lo + hi) / 2
    let piv := encK (bk col (arr.getD mid default).1)
    .node piv (buildKT col arr lo mid) (buildKT col arr mid hi)
termination_by hi - lo

private def buildATRec (arr : Array (Nat × Nat)) (lo hi : Nat) : AT :=
  if hi ≤ lo + 1 then
    let (g, w) := arr.getD lo (0, 0)
    .leaf g w
  else
    let mid := (lo + hi) / 2
    let piv := (arr.getD mid (0, 0)).1
    .node piv (buildATRec arr lo mid) (buildATRec arr mid hi)
termination_by hi - lo

private def buildAT (arr : Array KLeaf) : AT := Id.run do
  let mut pairs : Array (Nat × Nat) := Array.mkEmpty arr.size
  for x in arr do
    pairs := pairs.push (x.2.1, x.1.2.2.2 * x.1.2.2.1)
  pairs := pairs.qsort (fun a b => a.1 < b.1)
  let mut merged : Array (Nat × Nat) := Array.mkEmpty pairs.size
  for (g, w) in pairs do
    if merged.size > 0 then
      let last := merged[merged.size - 1]!
      if last.1 == g then
        merged := merged.set! (merged.size - 1) (g, last.2 + w)
      else
        merged := merged.push (g, w)
    else
      merged := merged.push (g, w)
  return buildATRec merged 0 merged.size

def mkChunk (col lo hi : Nat) (s : String) : Chunk :=
  let arr := decLeaves s
  (lo, hi, buildKT col arr 0 arr.size, buildAT arr)

private def eCKey : Expr := .const ``CKey []
private def eKLeaf : Expr := .const ``KLeaf []
private def eNilKLeaf : Expr := mkApp (.const ``List.nil [0]) eKLeaf
private def eKT : Expr := mkApp2 (.const ``KT []) eCKey eProf
private def eAT : Expr := .const ``AT []

private def ckeyToExpr (k : CKey) : Expr :=
  let (r, a, m, f) := k
  let t3 := mkApp2 (.const ``Prod [0, 0]) eNat eNat
  let t2 := mkApp2 (.const ``Prod [0, 0]) eListNat t3
  prod2 eListNat t2 (listNatToExpr r)
    (prod2 eListNat t3 (listNatToExpr a)
      (prod2 eNat eNat (mkRawNatLit m) (mkRawNatLit f)))

private def kleafToExpr (x : KLeaf) : Expr :=
  let (ck, g, _) := x
  let t2 := mkApp2 (.const ``Prod [0, 0]) eNat eListProf
  prod2 eCKey t2 (ckeyToExpr ck) (prod2 eNat eListProf (mkRawNatLit g) eNilProf)

private def ktToExpr : KT CKey Profile → Expr
  | .bucket L =>
    mkApp3 (.const ``KT.bucket []) eCKey eProf (listToExpr eKLeaf eNilKLeaf kleafToExpr L)
  | .node p l r =>
    mkApp5 (.const ``KT.node []) eCKey eProf (mkRawNatLit p) (ktToExpr l) (ktToExpr r)

private def atToExpr : AT → Expr
  | .leaf g w => mkApp2 (.const ``AT.leaf []) (mkRawNatLit g) (mkRawNatLit w)
  | .node p l r => mkApp3 (.const ``AT.node []) (mkRawNatLit p) (atToExpr l) (atToExpr r)

def chunkToExpr (ch : Chunk) : Expr :=
  let (lo, hi, kt, atree) := ch
  let t3 := mkApp2 (.const ``Prod [0, 0]) eKT eAT
  let t2 := mkApp2 (.const ``Prod [0, 0]) eNat t3
  prod2 eNat t2 (mkRawNatLit lo)
    (prod2 eNat t3 (mkRawNatLit hi)
      (prod2 eKT eAT (ktToExpr kt) (atToExpr atree)))

scoped instance (priority := high) chunkToExprInst : ToExpr Chunk where
  toTypeExpr := .const ``Chunk []
  toExpr := chunkToExpr

end Uniform2752InteriorBandSieveColData.Codec
