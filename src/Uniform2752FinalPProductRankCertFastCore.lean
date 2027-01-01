import Uniform2752FinalPProductRankCertDefs

/-! Computable unpacked 45-monomial (`a + b ≤ 8`) + `(w ≤ 4, jb < 12)` rank-slice
engine (`RankCertFast2752`, Cut `C8`).
Pure structural `List` recursion (triangular `List (List Int)` of size `≤ 9 × 9`,
zero `305,472`-bit Kronecker packing, zero `eval%`, single corner pass per shape). -/
namespace Uniform2754.ChainDetailed.Product.RankCert.Fast

open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.RankCert

set_option maxRecDepth 65000
set_option maxHeartbeats 50000000

/-! ### 1. Triangular `(a, b)` polynomial arithmetic (`a + b ≤ 8`, `≤ 45` slots) -/

abbrev RowInt := List Int
abbrev TriPoly := List RowInt
abbrev TriPolyZ := List TriPoly
abbrev Bins16 := List Int
abbrev TriBins := List (List Bins16)

def addRow : RowInt → RowInt → RowInt
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addRow xs ys

def scaleRow (c : Int) : RowInt → RowInt
  | [] => []
  | x :: xs => (c * x) :: scaleRow c xs

def addTri : TriPoly → TriPoly → TriPoly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addRow x y :: addTri xs ys

def scaleTri (c : Int) (p : TriPoly) : TriPoly :=
  if c == 0 then [] else if c == 1 then p else p.map (scaleRow c)

def mulTriFast (p : TriPoly) (c10 c01 c00 : Int) : TriPoly :=
  let p00 := scaleTri c00 p
  let p01 := if c01 == 0 then [] else p.map (fun r => 0 :: scaleRow c01 r)
  let p10 := if c10 == 0 then [] else [] :: scaleTri c10 p
  addTri (addTri p00 p01) p10

def addTriZ : TriPolyZ → TriPolyZ → TriPolyZ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addTri x y :: addTriZ xs ys

def scaleTriZ (c : Int) (pz : TriPolyZ) : TriPolyZ :=
  if c == 0 then [] else if c == 1 then pz else pz.map (scaleTri c)

def mulTriZ (pz : TriPolyZ) (f0 : Int × Int × Int) (fz : Int × Int) : TriPolyZ :=
  let p0 := pz.map (fun p => mulTriFast p f0.1 f0.2.1 f0.2.2)
  let p1 := if fz.1 == 0 && fz.2 == 0 then [] else [] :: pz.map (fun p => mulTriFast p fz.1 fz.2 0)
  addTriZ p0 p1

def mulTriZConst (pz : TriPolyZ) (c : Int × Int × Int) : TriPolyZ :=
  pz.map (fun p => mulTriFast p c.1 c.2.1 c.2.2)

def truncateTriAux : Nat → TriPoly → TriPoly
  | 0, _ => []
  | _, [] => []
  | rem + 1, r :: rs => r.take (rem + 1) :: truncateTriAux rem rs

def truncateTri (km : Nat) (p : TriPoly) : TriPoly :=
  truncateTriAux km p

def addBins : Bins16 → Bins16 → Bins16
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addBins xs ys

def scaleBins (c : Int) (bs : Bins16) : Bins16 :=
  if c == 0 then [] else if c == 1 then bs else bs.map (c * ·)

def addTriBinsRow : List Bins16 → List Bins16 → List Bins16
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addBins x y :: addTriBinsRow xs ys

def addTriBins : TriBins → TriBins → TriBins
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addTriBinsRow x y :: addTriBins xs ys

def scaleTriBins (c : Int) (tb : TriBins) : TriBins :=
  if c == 0 then [] else if c == 1 then tb else tb.map (fun r => r.map (scaleBins c))

def shiftBins : Nat → Bins16 → Bins16
  | 0, bs => bs
  | n + 1, bs => 0 :: shiftBins n bs

def addRowConvolve (shift : Nat) (cf : List (Nat × Int)) : List Bins16 → RowInt → List Bins16
  | acc, [] => acc
  | [], v :: vs =>
    let cell := if v == 0 then [] else cf.foldl (fun b (jb, cv) => addBins b (shiftBins (shift + jb) [v * cv])) []
    cell :: addRowConvolve shift cf [] vs
  | b0 :: bs, v :: vs =>
    let cell := if v == 0 then b0 else cf.foldl (fun b (jb, cv) => addBins b (shiftBins (shift + jb) [v * cv])) b0
    cell :: addRowConvolve shift cf bs vs

def addTriConvolve (shift : Nat) (cf : List (Nat × Int)) : TriBins → TriPoly → TriBins
  | acc, [] => acc
  | [], r :: rs => addRowConvolve shift cf [] r :: addTriConvolve shift cf [] rs
  | br :: brs, r :: rs => addRowConvolve shift cf br r :: addTriConvolve shift cf brs rs

def convolveTriZ (km : Nat) (cf : List (Nat × Int)) (acc : TriBins) (pz : TriPolyZ) : TriBins :=
  let rec go (w : Nat) (cur : TriBins) : TriPolyZ → TriBins
    | [] => cur
    | p :: ps => go (w + 1) (addTriConvolve w cf cur (truncateTri km p)) ps
  go 0 acc pz

/-! ### 2. 4D `List` cumulative counts & 13-lane difference corners (`buildCornersFast`) -/

inductive VecTree where
  | leaf : List Int → VecTree
  | node : VecTree → VecTree → VecTree

def VecTree.build (f : Nat → List Int) : Nat → Nat → Nat → VecTree
  | 0, idx, _ => .leaf (f idx)
  | depth + 1, idx, step =>
    .node (VecTree.build f depth idx (step * 2))
          (VecTree.build f depth (idx + step) (step * 2))

def VecTree.get : VecTree → Nat → List Int
  | .leaf v, _ => v
  | .node l r, idx => if idx % 2 == 0 then l.get (idx / 2) else r.get (idx / 2)

def buildHat12Tree (N : Nat) : VecTree :=
  VecTree.build (fun f =>
    if f ≤ N then (List.range 12).map (fun jb => (Short2755.Primary.RootGame.Alias29.bin N f jb : Int))
    else List.replicate 12 0) 11 0 1

def listModify {α : Type} : List α → Nat → (α → α) → List α
  | [], _, _ => []
  | x :: xs, 0, f => f x :: xs
  | x :: xs, i + 1, f => x :: listModify xs i f

def addL1 : List Nat → List Nat → List Nat
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: addL1 xs ys
def addL2 : List (List Nat) → List (List Nat) → List (List Nat)
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => addL1 x y :: addL2 xs ys
def addL3 : List (List (List Nat)) → List (List (List Nat)) → List (List (List Nat))
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => addL2 x y :: addL3 xs ys

def prefGo {α : Type} (add : α → α → α) (acc : α) : List α → List α
  | [] => []
  | x :: xs => acc :: prefGo add (add acc x) xs

def buildCnt4 (cap : Nat) (ws : List Nat) : List (List (List (List Nat))) :=
  let L := cap + 2
  let z1 := List.replicate L 0
  let z2 := List.replicate L z1
  let z3 := List.replicate L z2
  let z4 := List.replicate L z3
  let h := ws.foldl (fun g w =>
    let d0 := w &&& 15
    let d1 := (w >>> 4) &&& 15
    let d2 := (w >>> 8) &&& 15
    let d3 := (w >>> 12) &&& 15
    listModify g d0 fun g1 => listModify g1 d1 fun g2 => listModify g2 d2 fun g3 => listModify g3 d3 (· + 1)) z4
  let c3 := h.map fun g1 => g1.map fun g2 => g2.map (prefGo (· + ·) 0)
  let c2 := c3.map fun g1 => g1.map (prefGo addL1 z1)
  let c1 := c2.map (prefGo addL2 z2)
  prefGo addL3 z3 c1

def getCnt4 (g : List (List (List (List Nat)))) (x0 x1 x2 x3 : Nat) : Nat :=
  (((g.getD x0 []).getD x1 []).getD x2 []).getD x3 0

def sub13 : List Int → List Int → List Int
  | [], ys => ys.map (- ·)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: sub13 xs ys

def sub13L1 : List (List Int) → List (List Int) → List (List Int) :=
  List.zipWith sub13
def sub13L2 : List (List (List Int)) → List (List (List Int)) → List (List (List Int)) :=
  List.zipWith sub13L1
def sub13L3 : List (List (List (List Int))) → List (List (List (List Int))) → List (List (List (List Int))) :=
  List.zipWith sub13L2

structure CornerFast where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  cs : Int
  cf12 : List (Nat × Int)
  f0 : Bool
  f1 : Bool
  f2 : Bool
  f3 : Bool
  c01 : Nat
  c02 : Nat
  c03 : Nat
  c04 : Nat
  c12 : Nat
  c13 : Nat
  c14 : Nat
  c23 : Nat
  c24 : Nat
  c34 : Nat

def nzCf12 : Nat → List Int → List (Nat × Int)
  | _, [] => []
  | jb, v :: vs => if v == 0 then nzCf12 (jb + 1) vs else (jb, v) :: nzCf12 (jb + 1) vs

def buildCornersFast (sh : Nat) : List CornerFast :=
  let N := shapeRadix sh
  let cap := shapeCap sh
  let T := cap + 1
  let L := cap + 2
  let cnt := buildCnt4 cap (peelWords (shapeWord sh) N)
  let hTree := buildHat12Tree N
  let z0 : List Int := List.replicate 13 0
  let z1 := List.replicate L z0
  let z2 := List.replicate L z1
  let z3 := List.replicate L z2
  let g0 := (List.range L).map fun x0 =>
    (List.range L).map fun x1 =>
      (List.range L).map fun x2 =>
        (List.range L).map fun x3 =>
          let f := getCnt4 cnt x0 x1 x2 x3
          ((2048 * f : Nat) : Int) :: hTree.get f
  let g1 := g0.map fun p3 => p3.map fun p2 => p2.map (diff1D sub13 z0)
  let g2 := g1.map fun p3 => p3.map (diff1D sub13L1 z1)
  let g3 := g2.map (diff1D sub13L2 z2)
  let g4 := diff1D sub13L3 z3 g3
  (List.range L).flatMap fun x0 =>
    let cube := g4.getD x0 []
    (List.range L).flatMap fun x1 =>
      let plane := cube.getD x1 []
      (List.range L).flatMap fun x2 =>
        let row := plane.getD x2 []
        (List.range L).foldr (fun x3 acc =>
          let vec := row.getD x3 z0
          let cs := vec.headD 0
          let cf := nzCf12 0 vec.tail
          if cs == 0 && cf.isEmpty then acc
          else
            { x0 := x0, x1 := x1, x2 := x2, x3 := x3,
              cs := cs, cf12 := cf,
              f0 := x0 == T, f1 := x1 == T, f2 := x2 == T, f3 := x3 == T,
              c01 := getCnt4 cnt x0 T T T,
              c02 := getCnt4 cnt x0 x1 T T,
              c03 := getCnt4 cnt x0 x1 x2 T,
              c04 := getCnt4 cnt x0 x1 x2 x3,
              c12 := getCnt4 cnt T x1 T T,
              c13 := getCnt4 cnt T x1 x2 T,
              c14 := getCnt4 cnt T x1 x2 x3,
              c23 := getCnt4 cnt T T x2 T,
              c24 := getCnt4 cnt T T x2 x3,
              c34 := getCnt4 cnt T T T x3 } :: acc) []

/-! ### 3. Split `(z = 1 vs z = uBase)` slot polynomials and single-pass shape accumulator -/

abbrev SplitSlot := (Int × Int × Int) × (Int × Int)

structure SplitPolys where
  c : Int × Int × Int
  f : SplitSlot
  s0 : SplitSlot
  s1 : SplitSlot
  s2 : SplitSlot
  s3 : SplitSlot
deriving DecidableEq

def slotPolysSplit (N start : Nat) (pt : CornerFast) (mask : Nat) (zOn : Bool) : SplitPolys :=
  let c10 : Int :=
    (if pt.f1 && ((mask &&& 2) == 0) then ((4 * pt.c01 : Nat) : Int) else 0) +
    (if pt.f2 && ((mask &&& 6) == 0) then ((2 * pt.c02 : Nat) : Int) else 0) +
    (if pt.f3 && ((mask &&& 14) == 0) then (pt.c03 : Int) else 0)
  let c01 : Int := if pt.f0 then ((8 * N : Nat) : Int) else 0
  let c00 : Int := if (mask &&& 14) == 0 then (pt.c04 : Int) else 0
  let s0 : SplitSlot :=
    if start ≤ 0 then
      (((if pt.f1 && ((mask &&& 2) == 0) then ((4 * N : Nat) : Int) else 0) +
        (if pt.f2 && ((mask &&& 6) == 0) then ((2 * pt.c12 : Nat) : Int) else 0) +
        (if pt.f3 && ((mask &&& 14) == 0) then (pt.c13 : Int) else 0),
        (if pt.f0 then ((8 * N : Nat) : Int) else 0) + (if zOn then 0 else ((8 * pt.c01 : Nat) : Int)),
        if (mask &&& 14) == 0 then (pt.c14 : Int) else 0),
       if zOn then (0, ((8 * pt.c01 : Nat) : Int)) else (0, 0))
    else ((0, 0, 0), (0, 0))
  let s1 : SplitSlot :=
    if start ≤ 1 then
      (((if pt.f1 then ((8 * N : Nat) : Int) else 0) +
        (if pt.f2 && ((mask &&& 4) == 0) then ((4 * N : Nat) : Int) else 0) +
        (if pt.f3 && ((mask &&& 12) == 0) then ((2 * pt.c23 : Nat) : Int) else 0),
        if zOn then 0 else ((8 * pt.c12 : Nat) : Int),
        if (mask &&& 12) == 0 then ((2 * pt.c24 : Nat) : Int) else 0),
       if zOn then (0, ((8 * pt.c12 : Nat) : Int)) else (0, 0))
    else ((0, 0, 0), (0, 0))
  let s2 : SplitSlot :=
    if start ≤ 2 then
      (((if pt.f2 then ((8 * N : Nat) : Int) else 0) +
        (if pt.f3 && ((mask &&& 8) == 0) then ((4 * N : Nat) : Int) else 0) +
        (if zOn then 0 else ((8 * pt.c23 : Nat) : Int)),
        0,
        if (mask &&& 8) == 0 then ((4 * pt.c34 : Nat) : Int) else 0),
       if zOn then (((8 * pt.c23 : Nat) : Int), 0) else (0, 0))
    else ((0, 0, 0), (0, 0))
  let s3 : SplitSlot :=
    if start ≤ 3 then
      (((if pt.f3 then ((8 * N : Nat) : Int) else 0) + (if zOn then 0 else ((8 * pt.c34 : Nat) : Int)),
        0,
        ((8 * N : Nat) : Int)),
       if zOn then (((8 * pt.c34 : Nat) : Int), 0) else (0, 0))
    else ((0, 0, 0), (0, 0))
  let f0 : Int × Int × Int :=
    (s0.1.1 + s1.1.1 + s2.1.1 + s3.1.1,
     s0.1.2.1 + s1.1.2.1 + s2.1.2.1 + s3.1.2.1,
     s0.1.2.2 + s1.1.2.2 + s2.1.2.2 + s3.1.2.2)
  let fz : Int × Int := (s0.2.1 + s1.2.1 + s2.2.1 + s3.2.1, s0.2.2 + s1.2.2 + s2.2.2 + s3.2.2)
  ⟨(c10, c01, c00), (f0, fz), s0, s1, s2, s3⟩

def mList (sh : Nat) : List Nat :=
  if sh == 0 then [0] else [0, 1, 2, 3, 4]

def addTotTower (cs : Int) (c : Int × Int × Int) : Nat → TriPoly → List TriPoly → List TriPoly
  | 0, _, acc => acc
  | rem + 1, p, [] => scaleTri cs p :: addTotTower cs c rem (mulTriFast p c.1 c.2.1 c.2.2) []
  | rem + 1, p, a :: as => addTri a (scaleTri cs p) :: addTotTower cs c rem (mulTriFast p c.1 c.2.1 c.2.2) as

def addShfTowerZ (w : Int) (c : Int × Int × Int) : Nat → Nat → TriPolyZ → List TriPolyZ → List TriPolyZ
  | 0, _, _, acc => acc
  | rem + 1, 0, p, [] => [] :: addShfTowerZ w c rem 1 (mulTriZConst p c) []
  | rem + 1, 0, p, a :: as => a :: addShfTowerZ w c rem 1 (mulTriZConst p c) as
  | rem + 1, k + 1, p, [] => scaleTriZ w p :: addShfTowerZ w c rem (k + 2) (mulTriZConst p c) []
  | rem + 1, k + 1, p, a :: as => addTriZ a (scaleTriZ w p) :: addShfTowerZ w c rem (k + 2) (mulTriZConst p c) as

def addShfTower0 (cf : List (Nat × Int)) (c : Int × Int × Int) :
    Nat → Nat → TriPoly → List TriBins → List TriBins
  | 0, _, _, acc => acc
  | rem + 1, 0, p, [] => [] :: addShfTower0 cf c rem 1 (mulTriFast p c.1 c.2.1 c.2.2) []
  | rem + 1, 0, p, a :: as => a :: addShfTower0 cf c rem 1 (mulTriFast p c.1 c.2.1 c.2.2) as
  | rem + 1, k + 1, p, [] =>
    addTriConvolve 0 cf [] (truncateTri (k + 1) p) :: addShfTower0 cf c rem (k + 2) (mulTriFast p c.1 c.2.1 c.2.2) []
  | rem + 1, k + 1, p, a :: as =>
    addTriConvolve 0 cf a (truncateTri (k + 1) p) :: addShfTower0 cf c rem (k + 2) (mulTriFast p c.1 c.2.1 c.2.2) as

def convolveTower (m : Nat) (cf : List (Nat × Int)) : Nat → List TriBins → List TriPolyZ → List TriBins
  | _, acc, [] => acc
  | 0, [], _ :: ls => [] :: convolveTower m cf 1 [] ls
  | 0, a :: as, _ :: ls => a :: convolveTower m cf 1 as ls
  | k + 1, [], l :: ls => convolveTriZ (k + 1 + m) cf [] l :: convolveTower m cf (k + 2) [] ls
  | k + 1, a :: as, l :: ls => convolveTriZ (k + 1 + m) cf a l :: convolveTower m cf (k + 2) as ls

def insertMaskGroup (sgn : Int) (sp : SplitPolys) : List (Int × SplitPolys) → List (Int × SplitPolys)
  | [] => [(sgn, sp)]
  | (w, d) :: rest => if d == sp then (w + sgn, d) :: rest else (w, d) :: insertMaskGroup sgn sp rest

def groupMasks (N st : Nat) (pt : CornerFast) : List (Int × SplitPolys) :=
  let raw := ([0, 2, 4, 6, 8, 10, 12, 14] : List Nat).foldl
    (fun acc mask => insertMaskGroup (maskSign mask) (slotPolysSplit N st pt mask true) acc) []
  raw.filter fun p => p.1 != 0

/-- Per-shape accumulator across `m ∈ mList sh`:
`totAcc[m][bIdx][k] : TriPoly` and `shfAcc[m][bIdx][k] : TriBins`. -/
structure ShapeAcc where
  tot : List (List (List TriPoly))
  shf : List (List (List TriBins))

def initShapeAcc (sh : Nat) : ShapeAcc :=
  let ms := mList sh
  let mkTot (m : Nat) : List (List TriPoly) :=
    let nb := if sh ≥ 4 && m ≥ 1 then 5 else 1
    List.replicate nb (List.replicate (8 - m + 1) [])
  let mkShf (m : Nat) : List (List TriBins) :=
    let nb := if sh ≥ 4 && m ≥ 1 then 5 else 1
    List.replicate nb (List.replicate (8 - m + 1) [])
  ⟨ms.map mkTot, ms.map mkShf⟩

def stepTotM (sh : Nat) (cs : Int) (sp : SplitPolys) (m : Nat)
    (ent pM : TriPoly) (accM : List (List TriPoly)) : List (List TriPoly) :=
  let kLen := 8 - m + 1
  if sh < 4 || m == 0 then
    [addTotTower cs sp.c kLen pM (accM.getD 0 [])]
  else
    let b0 := pM
    let b1 := mulTriFast ent sp.s0.1.1 sp.s0.1.2.1 sp.s0.1.2.2
    let b2 := mulTriFast ent sp.s1.1.1 sp.s1.1.2.1 sp.s1.1.2.2
    let b3 := mulTriFast ent sp.s2.1.1 sp.s2.1.2.1 sp.s2.1.2.2
    let b4 := mulTriFast ent sp.s3.1.1 sp.s3.1.2.1 sp.s3.1.2.2
    [addTotTower cs sp.c kLen b0 (accM.getD 0 []),
     addTotTower cs sp.c kLen b1 (accM.getD 1 []),
     addTotTower cs sp.c kLen b2 (accM.getD 2 []),
     addTotTower cs sp.c kLen b3 (accM.getD 3 []),
     addTotTower cs sp.c kLen b4 (accM.getD 4 [])]

def stepLocM (sh : Nat) (w : Int) (sp : SplitPolys) (m : Nat)
    (ent pM : TriPolyZ) (locM : List (List TriPolyZ)) : List (List TriPolyZ) :=
  let kLen := 8 - m + 1
  if sh < 4 then
    [addShfTowerZ w sp.c kLen 0 pM (locM.getD 0 [])]
  else
    let b0 := pM
    let b1 := mulTriZ ent sp.s0.1 sp.s0.2
    let b2 := mulTriZ ent sp.s1.1 sp.s1.2
    let b3 := mulTriZ ent sp.s2.1 sp.s2.2
    let b4 := mulTriZ ent sp.s3.1 sp.s3.2
    [addShfTowerZ w sp.c kLen 0 b0 (locM.getD 0 []),
     addShfTowerZ w sp.c kLen 0 b1 (locM.getD 1 []),
     addShfTowerZ w sp.c kLen 0 b2 (locM.getD 2 []),
     addShfTowerZ w sp.c kLen 0 b3 (locM.getD 3 []),
     addShfTowerZ w sp.c kLen 0 b4 (locM.getD 4 [])]

def accumCornerFast (sh N st : Nat) (acc : ShapeAcc) (pt : CornerFast) : ShapeAcc :=
  let tot' :=
    if pt.cs == 0 then acc.tot
    else
      let sp1 := slotPolysSplit N st pt 0 false
      let p0 : TriPoly := [[1]]
      let t0 := stepTotM sh pt.cs sp1 0 p0 p0 (acc.tot.getD 0 [])
      if sh == 0 then [t0]
      else
        let p1 := mulTriFast p0 sp1.f.1.1 sp1.f.1.2.1 sp1.f.1.2.2
        let p2 := mulTriFast p1 sp1.f.1.1 sp1.f.1.2.1 sp1.f.1.2.2
        let p3 := mulTriFast p2 sp1.f.1.1 sp1.f.1.2.1 sp1.f.1.2.2
        let p4 := mulTriFast p3 sp1.f.1.1 sp1.f.1.2.1 sp1.f.1.2.2
        [t0,
         stepTotM sh pt.cs sp1 1 p0 p1 (acc.tot.getD 1 []),
         stepTotM sh pt.cs sp1 2 p1 p2 (acc.tot.getD 2 []),
         stepTotM sh pt.cs sp1 3 p2 p3 (acc.tot.getD 3 []),
         stepTotM sh pt.cs sp1 4 p3 p4 (acc.tot.getD 4 [])]
  let shf' :=
    if pt.cf12.isEmpty then acc.shf
    else
      let sp0 := slotPolysSplit N st pt 0 true
      let s0 := [addShfTower0 pt.cf12 sp0.c 9 0 [[1]] ((acc.shf.getD 0 []).getD 0 [])]
      if sh == 0 then [s0]
      else
        let grps := groupMasks N st pt
        if grps.isEmpty then s0 :: acc.shf.tail
        else
          let nb := if sh ≥ 4 then 5 else 1
          let initLoc : List (List (List TriPolyZ)) :=
            [List.replicate nb [], List.replicate nb [], List.replicate nb [], List.replicate nb []]
          let loc := grps.foldl (fun l (w, sp) =>
            let e0 : TriPolyZ := [[[1]]]
            let e1 := mulTriZ e0 sp.f.1 sp.f.2
            let e2 := mulTriZ e1 sp.f.1 sp.f.2
            let e3 := mulTriZ e2 sp.f.1 sp.f.2
            let e4 := mulTriZ e3 sp.f.1 sp.f.2
            [stepLocM sh w sp 1 e0 e1 (l.getD 0 []),
             stepLocM sh w sp 2 e1 e2 (l.getD 1 []),
             stepLocM sh w sp 3 e2 e3 (l.getD 2 []),
             stepLocM sh w sp 4 e3 e4 (l.getD 3 [])]) initLoc
          let convM (m : Nat) (accM : List (List TriBins)) (locM : List (List TriPolyZ)) : List (List TriBins) :=
            List.zipWith (convolveTower m pt.cf12 0) accM locM
          [s0,
           convM 1 (acc.shf.getD 1 []) (loc.getD 0 []),
           convM 2 (acc.shf.getD 2 []) (loc.getD 1 []),
           convM 3 (acc.shf.getD 3 []) (loc.getD 2 []),
           convM 4 (acc.shf.getD 4 []) (loc.getD 3 [])]
  ⟨tot', shf'⟩

def accumShapeFast (sh : Nat) : ShapeAcc :=
  let N := shapeRadix sh
  let st := shapeStart sh
  (buildCornersFast sh).foldl (accumCornerFast sh N st) (initShapeAcc sh)

/-! ### 4. Direct group checking against `sharedEBank` -/

def combineRoleTri (rRaw : Nat) (b0 b1 b2 b3 b4 : TriPoly) : TriPoly :=
  if rRaw == 0 then b0
  else
    let (w0, w1, w2, w3) := roleRates rRaw
    addTri (addTri (scaleTri (w0 : Int) b1) (scaleTri (w1 : Int) b2))
           (addTri (scaleTri (w2 : Int) b3) (scaleTri (w3 : Int) b4))

def combineRoleBins (rRaw : Nat) (b0 b1 b2 b3 b4 : TriBins) : TriBins :=
  if rRaw == 0 then b0
  else
    let (w0, w1, w2, w3) := roleRates rRaw
    addTriBins (addTriBins (scaleTriBins (w0 : Int) b1) (scaleTriBins (w1 : Int) b2))
               (addTriBins (scaleTriBins (w2 : Int) b3) (scaleTriBins (w3 : Int) b4))

def decodeBinsFast (k m a b : Nat) (tv : Int) (sv : Bins16) : Option (Option (List Nat)) :=
  if tv < 0 then none
  else if tv == 0 then
    if 0 < k && a + b < k + m && sv.any (· != 0) then none
    else some none
  else
    let allNat := tv.toNat
    if !(decide (allNat < uBaseNat)) then none
    else if !(0 < k && a + b < k + m) then
      some (some (List.replicate 17 allNat))
    else if sv.length > 16 && (sv.drop 16).any (· != 0) then none
    else
      let bins16 := (List.range 16).map fun beta => sv.getD beta 0
      if bins16.any (fun x => x < 0 || !(decide (x.toNat < uBaseNat))) then none
      else
        let binsNat := bins16.map Int.toNat
        let sb := binsNat.sum
        if allNat < sb then none
        else
          let flat := allNat - sb
          some (some (flat :: scanPrefAux flat binsNat))

def buildPrefsFast (k m : Nat) (tTri : TriPoly) (sTri : TriBins) : Option (List (Nat × List Nat)) :=
  let rec goA (a : Nat) (tRows : TriPoly) (sRows : TriBins) (acc : List (Nat × List Nat)) :
      Option (List (Nat × List Nat)) :=
    match tRows, sRows with
    | [], [] => some acc.reverse
    | tr :: trs, [] =>
      let rec goB (b : Nat) (ts : RowInt) (ac : List (Nat × List Nat)) : Option (List (Nat × List Nat)) :=
        match ts with
        | [] => some ac
        | tv :: tvs =>
          match decodeBinsFast k m a b tv [] with
          | none => none
          | some none => goB (b + 1) tvs ac
          | some (some pref) => goB (b + 1) tvs ((16 * a + b, pref) :: ac)
      match goB 0 tr acc with | none => none | some ac' => goA (a + 1) trs [] ac'
    | [], sr :: srs =>
      let rec goB (b : Nat) (ss : List Bins16) : Bool :=
        match ss with
        | [] => true
        | sv :: svs =>
          (match decodeBinsFast k m a b 0 sv with | some none => true | _ => false) && goB (b + 1) svs
      if goB 0 sr then goA (a + 1) [] srs acc else none
    | tr :: trs, sr :: srs =>
      let rec goB (b : Nat) (ts : RowInt) (ss : List Bins16) (ac : List (Nat × List Nat)) :
          Option (List (Nat × List Nat)) :=
        match ts, ss with
        | [], [] => some ac
        | tv :: tvs, [] =>
          match decodeBinsFast k m a b tv [] with
          | none => none
          | some none => goB (b + 1) tvs [] ac
          | some (some pref) => goB (b + 1) tvs [] ((16 * a + b, pref) :: ac)
        | [], sv :: svs =>
          match decodeBinsFast k m a b 0 sv with
          | some none => goB (b + 1) [] svs ac
          | _ => none
        | tv :: tvs, sv :: svs =>
          match decodeBinsFast k m a b tv sv with
          | none => none
          | some none => goB (b + 1) tvs svs ac
          | some (some pref) => goB (b + 1) tvs svs ((16 * a + b, pref) :: ac)
      match goB 0 tr sr acc with | none => none | some ac' => goA (a + 1) trs srs ac'
  goA 0 tTri sTri []

def checkOneGroupFast (sh outR k m N : Nat)
    (totBases : List (List TriPoly)) (shfBases : List (List TriBins)) : Bool :=
  let den := 2048 * N * ((16 * N) ^ k) * ((32768 * N) ^ m)
  let es := sharedEBank.get (groupIdx sh outR k m)
  if !checkEdgesWellFormed es then false
  else
    let b0t := (totBases.getD 0 []).getD k []
    let b1t := (totBases.getD 1 []).getD k []
    let b2t := (totBases.getD 2 []).getD k []
    let b3t := (totBases.getD 3 []).getD k []
    let b4t := (totBases.getD 4 []).getD k []
    let b0s := (shfBases.getD 0 []).getD k []
    let b1s := (shfBases.getD 1 []).getD k []
    let b2s := (shfBases.getD 2 []).getD k []
    let b3s := (shfBases.getD 3 []).getD k []
    let b4s := (shfBases.getD 4 []).getD k []
    let optRows : Option (List (Nat × List Nat)) :=
      if outR == 0 then buildPrefsFast k m b0t b0s
      else if outR == 1 then
        buildPrefsFast k m (combineRoleTri 1 b0t b1t b2t b3t b4t) (combineRoleBins 1 b0s b1s b2s b3s b4s)
      else
        match buildPrefsFast k m (combineRoleTri 2 b0t b1t b2t b3t b4t) (combineRoleBins 2 b0s b1s b2s b3s b4s),
              buildPrefsFast k m (combineRoleTri 3 b0t b1t b2t b3t b4t) (combineRoleBins 3 b0s b1s b2s b3s b4s),
              buildPrefsFast k m (combineRoleTri 4 b0t b1t b2t b3t b4t) (combineRoleBins 4 b0s b1s b2s b3s b4s),
              buildPrefsFast k m (combineRoleTri 5 b0t b1t b2t b3t b4t) (combineRoleBins 5 b0s b1s b2s b3s b4s) with
        | some r2, some r3, some r4, some r5 =>
            some (mergeMaxPref (mergeMaxPref r2 r3) (mergeMaxPref r4 r5))
        | _, _, _, _ => none
    match optRows with
    | none => false
    | some rows => rows.all fun pr => checkRowAgainstEdges sh k m den es pr.1 pr.2

def checkShapeAllFast (sh : Nat) : Bool :=
  let N := shapeRadix sh
  let acc := accumShapeFast sh
  let ms := mList sh
  (List.range ms.length).all fun mIdx =>
    let m := ms.getD mIdx 0
    let totB := acc.tot.getD mIdx []
    let shfB := acc.shf.getD mIdx []
    let outRoles : List Nat := if sh < 4 || m == 0 then [0] else [0, 1, 2]
    (List.range (8 - m + 1)).all fun k =>
      outRoles.all fun outR => checkOneGroupFast sh outR k m N totB shfB

end Uniform2754.ChainDetailed.Product.RankCert.Fast
