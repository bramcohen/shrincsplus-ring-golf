import Alias29Alphabet
import Mathlib.Tactic.Eval
import Lean.ToExpr
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 100000
def uBaseNat : Nat := 1 <<< 224
def uMaskNat : Nat := (1 <<< 224) - 1
def uBase : Int := (uBaseNat : Int)
def shapeWord : Nat → Nat
 | 0 => _root_.Alias29.Alphabet.top
 | 1 | 2 => _root_.Alias29.Alphabet.second
 | 4 => _root_.Alias29.Alphabet.middle
 | _ => _root_.Alias29.Alphabet.last
def shapeRadix : Nat → Nat
 | 0 | 1 | 2 => 255
 | 4 => 1445
 | _ => 2025
def shapeCap : Nat → Nat
 | 0 => 7
 | 1 | 2 => 6
 | 4 => 8
 | _ => 7
def shapeStart : Nat → Nat
 | 0 => 4
 | 1 => 3
 | 2 => 2
 | _ => 0
def addList {α : Type} (add : α → α → α) : List α → List α → List α
 | [], ys => ys
 | xs, [] => xs
 | x :: xs, y :: ys => add x y :: addList add xs ys
structure Corner where
 x0 : Nat
 x1 : Nat
 x2 : Nat
 x3 : Nat
 cs : Int
 cf : Int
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
deriving DecidableEq, Lean.ToExpr
abbrev PolyAB := List (Nat × Int)
def slotPolysCorner (N start : Nat) (pt : Corner) (mask : Nat) (zVal : Int) :
    (Int × Int × Int) × (Int × Int × Int) ×
     ((Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)) :=
 let c10 : Int :=
  (if pt.f1 && ((mask &&& 2) == 0) then ((4 * pt.c01 : Nat) : Int) else 0) +
  (if pt.f2 && ((mask &&& 6) == 0) then ((2 * pt.c02 : Nat) : Int) else 0) +
  (if pt.f3 && ((mask &&& 14) == 0) then (pt.c03 : Int) else 0)
 let c01 : Int := if pt.f0 then ((8 * N : Nat) : Int) else 0
 let c00 : Int := if (mask &&& 14) == 0 then (pt.c04 : Int) else 0
 let s0 : Int × Int × Int :=
  if start ≤ 0 then
   ((if pt.f1 && ((mask &&& 2) == 0) then ((4 * N : Nat) : Int) else 0) +
    (if pt.f2 && ((mask &&& 6) == 0) then ((2 * pt.c12 : Nat) : Int) else 0) +
    (if pt.f3 && ((mask &&& 14) == 0) then (pt.c13 : Int) else 0),
    (if pt.f0 then ((8 * N : Nat) : Int) else 0) + ((8 * pt.c01 : Nat) : Int) * zVal,
    if (mask &&& 14) == 0 then (pt.c14 : Int) else 0)
  else (0, 0, 0)
 let s1 : Int × Int × Int :=
  if start ≤ 1 then
   ((if pt.f1 then ((8 * N : Nat) : Int) else 0) +
    (if pt.f2 && ((mask &&& 4) == 0) then ((4 * N : Nat) : Int) else 0) +
    (if pt.f3 && ((mask &&& 12) == 0) then ((2 * pt.c23 : Nat) : Int) else 0),
    ((8 * pt.c12 : Nat) : Int) * zVal,
    if (mask &&& 12) == 0 then ((2 * pt.c24 : Nat) : Int) else 0)
  else (0, 0, 0)
 let s2 : Int × Int × Int :=
  if start ≤ 2 then
   ((if pt.f2 then ((8 * N : Nat) : Int) else 0) +
    (if pt.f3 && ((mask &&& 8) == 0) then ((4 * N : Nat) : Int) else 0) +
    ((8 * pt.c23 : Nat) : Int) * zVal,
    0,
    if (mask &&& 8) == 0 then ((4 * pt.c34 : Nat) : Int) else 0)
  else (0, 0, 0)
 let s3 : Int × Int × Int :=
  if start ≤ 3 then
   ((if pt.f3 then ((8 * N : Nat) : Int) else 0) + ((8 * pt.c34 : Nat) : Int) * zVal,
    0,
    ((8 * N : Nat) : Int))
  else (0, 0, 0)
 let f10 := s0.1 + s1.1 + s2.1 + s3.1
 let f01 := s0.2.1 + s1.2.1 + s2.2.1 + s3.2.1
 let f00 := s0.2.2 + s1.2.2 + s2.2.2 + s3.2.2
 ((c10, c01, c00), (f10, f01, f00), (s0, s1, s2, s3))
def filterActiveAB (km : Nat) (sgn : Int) (p : PolyAB) : PolyAB :=
 p.foldr (fun kv acc =>
  if (kv.1 >>> 4) + (kv.1 &&& 15) < km then (kv.1, sgn * kv.2) :: acc else acc) []
def maskSign : Nat → Int
 | 0 | 6 | 10 | 12 => 1
 | _ => -1
def peelWords : Nat → Nat → List Nat
 | _, 0 => []
 | val, n + 1 => (val &&& 0xffff) :: peelWords (val >>> 16) n
def addOpt {α : Type} (add : α → α → α) : Option α → Option α → Option α
 | none, y => y
 | x, none => x
 | some x, some y => some (add x y)
def scanCum {α : Type} (add : α → α → α) (acc : Option α) :
    List (Option α) → List (Option α)
 | [] => [acc]
 | x :: xs => acc :: scanCum add (addOpt add acc x) xs
def buildCumStep {α : Type} (cap shift : Nat)
    (buildSub : List Nat → Option α) (addSub : α → α → α)
    (ws : List Nat) : Option (List (Option α)) :=
 if ws.isEmpty then none
 else
  let subs := (List.range (cap + 1)).map fun v =>
   buildSub (ws.filter fun w => ((w >>> shift) &&& 15) == v)
  some (scanCum addSub none subs)
def getCumStep {α : Type} (getSub : Option α → Nat)
    (t : Option (List (Option α))) (x : Nat) : Nat :=
 match t with
 | none => 0
 | some rows => getSub (rows.getD x none)
abbrev Cum1 := List (Option Nat)
abbrev Cum2 := List (Option Cum1)
abbrev Cum3 := List (Option Cum2)
abbrev Cum4 := Option (List (Option Cum3))
def buildCum0 (ws : List Nat) : Option Nat :=
 if ws.isEmpty then none else some ws.length
def addCum1 : Cum1 → Cum1 → Cum1 := addList (addOpt (· + ·))
def addCum2 : Cum2 → Cum2 → Cum2 := addList (addOpt addCum1)
def addCum3 : Cum3 → Cum3 → Cum3 := addList (addOpt addCum2)
def buildCumL3 (cap : Nat) : List Nat → Option Cum1 :=
 buildCumStep cap 12 buildCum0 (· + ·)
def buildCumL2 (cap : Nat) : List Nat → Option Cum2 :=
 buildCumStep cap 8 (buildCumL3 cap) addCum1
def buildCumL1 (cap : Nat) : List Nat → Option Cum3 :=
 buildCumStep cap 4 (buildCumL2 cap) addCum2
def buildCum4 (cap : Nat) : List Nat → Cum4 :=
 buildCumStep cap 0 (buildCumL1 cap) addCum3
def getCum0 : Option Nat → Nat
 | none => 0
 | some n => n
def getCum4 (ct : Cum4) (x0 x1 x2 x3 : Nat) : Nat :=
 getCumStep
  (fun t1 => getCumStep
    (fun t2 => getCumStep
      (fun t3 => getCumStep getCum0 t3 x3) t2 x2) t1 x1) ct x0
def diff1D {α : Type} (sub : α → α → α) (zero : α) : List α → List α
 | [] => []
 | x :: rest =>
     match rest with
     | [] => [sub x zero]
     | y :: _ => sub x y :: diff1D sub zero rest
def subPair (p q : Int × Int) : Int × Int := (p.1 - q.1, p.2 - q.2)
def subList1 : List (Int × Int) → List (Int × Int) → List (Int × Int) := addList subPair
def subList2 : List (List (Int × Int)) → List (List (Int × Int)) → List (List (Int × Int)) :=
 addList subList1
def subList3 :
    List (List (List (Int × Int))) → List (List (List (Int × Int))) → List (List (List (Int × Int))) :=
 addList subList2
def rowDiff3 (sh : Nat) (p3 : List (List (List (Int × Int)))) : List (List (List (Int × Int))) :=
 let L := shapeCap sh + 2
 let z1 : List (Int × Int) := List.replicate L (0, 0)
 let z2 : List (List (Int × Int)) := List.replicate L z1
 diff1D subList2 z2 ((p3.map fun p2 => p2.map fun p1 => diff1D subPair (0, 0) p1).map
  fun p2 => diff1D subList1 z1 p2)
def cornersOfCube (sh x0 : Nat) (cube : List (List (List (Int × Int)))) : List Corner :=
 let N := shapeRadix sh
 let cap := shapeCap sh
 let T := cap + 1
 let L := cap + 2
 let ct := buildCum4 cap (peelWords (shapeWord sh) N)
 (List.range L).flatMap fun x1 =>
  let plane := cube.getD x1 []
  (List.range L).flatMap fun x2 =>
   let row := plane.getD x2 []
   (List.range L).foldr (fun x3 acc =>
    let pr := row.getD x3 (0, 0)
    if pr.1 == 0 && pr.2 == 0 then acc
    else
     { x0 := x0, x1 := x1, x2 := x2, x3 := x3,
       cs := pr.1, cf := pr.2,
       f0 := x0 == T, f1 := x1 == T, f2 := x2 == T, f3 := x3 == T,
       c01 := getCum4 ct x0 T T T,
       c02 := getCum4 ct x0 x1 T T,
       c03 := getCum4 ct x0 x1 x2 T,
       c04 := getCum4 ct x0 x1 x2 x3,
       c12 := getCum4 ct T x1 T T,
       c13 := getCum4 ct T x1 x2 T,
       c14 := getCum4 ct T x1 x2 x3,
       c23 := getCum4 ct T T x2 T,
       c24 := getCum4 ct T T x2 x3,
       c34 := getCum4 ct T T T x3 } :: acc) []
def triK (X X16 : Int) (c : Int × Int × Int) : Int :=
 Int.add (Int.add c.2.2 (Int.mul c.2.1 X)) (Int.mul c.1 X16)
def powTriK (t : Int) : Nat → Int → Int
 | 0, p => p
 | n + 1, p => powTriK t n (Int.mul p t)
def buildBasesK (X X16 : Int) (useMarked : Bool) (targetM : Nat) (f : Int × Int × Int)
    (sl : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)) : List Int :=
 if !useMarked then [powTriK (triK X X16 f) targetM 1]
 else
  let ent := powTriK (triK X X16 f) (targetM - 1) 1
  [Int.mul ent (triK X X16 f), Int.mul ent (triK X X16 sl.1), Int.mul ent (triK X X16 sl.2.1),
   Int.mul ent (triK X X16 sl.2.2.1), Int.mul ent (triK X X16 sl.2.2.2)]
def totTowerK (t cs : Int) (kLo : Nat) : Nat → Nat → Int → List Int
 | 0, kCur, p => if kLo ≤ kCur then [Int.mul cs p] else []
 | rem + 1, kCur, p =>
    let rest := totTowerK t cs kLo rem (kCur + 1) (Int.mul p t)
    if kLo ≤ kCur then Int.mul cs p :: rest else rest
def shfTowerK (t sgn : Int) (kLo : Nat) : Nat → Nat → Int → List Int
 | 0, kCur, p => if kLo ≤ kCur then [if kCur == 0 then 0 else Int.mul sgn p] else []
 | rem + 1, kCur, p =>
    let rest := shfTowerK t sgn kLo rem (kCur + 1) (Int.mul p t)
    if kLo ≤ kCur then (if kCur == 0 then 0 else Int.mul sgn p) :: rest else rest
def addTowerK : List Int → List Int → List Int := addList Int.add
def addBasisK : List (List Int) → List (List Int) → List (List Int) := addList addTowerK
abbrev SlotData := (Int × Int × Int) × (Int × Int × Int) ×
 ((Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int))
def addGroup (g : List (Int × SlotData)) (w : Int) (d : SlotData) : List (Int × SlotData) :=
 match g with
 | [] => [(w, d)]
 | (v, e) :: rest => if e = d then (v + w, e) :: rest else (v, e) :: addGroup rest w d
def maskGroups (N st : Nat) (pt : Corner) (masks : List Nat) : List (Int × SlotData) :=
 masks.foldl (fun g mask => addGroup g (maskSign mask) (slotPolysCorner N st pt mask uBase)) []
def normTri (c : Int × Int × Int) : Nat := c.1.natAbs + c.2.1.natAbs + c.2.2.natAbs
def baseBound (useMarked : Bool) (targetM : Nat) (f : Int × Int × Int)
    (sl : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)) : Nat :=
 if !useMarked then normTri f ^ targetM
 else normTri f ^ (targetM - 1) *
  max (normTri f) (max (normTri sl.1) (max (normTri sl.2.1)
   (max (normTri sl.2.2.1) (normTri sl.2.2.2))))
def towerFactor (c : Int × Int × Int) (kHi : Nat) : Nat := (max 1 (normTri c)) ^ kHi
abbrev StK := (List (List Int) × List (List Int)) × (Nat × Nat)
def masksOf (sh targetM : Nat) : List Nat :=
 if sh == 0 || targetM == 0 then [0] else [0, 2, 4, 6, 8, 10, 12, 14]
def useMarkedOf (sh targetM : Nat) : Bool := decide (4 ≤ sh) && decide (1 ≤ targetM)
def towersTotK (X X16 : Int) (useMarked : Bool) (targetM kLo kHi : Nat) (cs : Int) (d : SlotData) :
    List (List Int) :=
 (buildBasesK X X16 useMarked targetM d.2.1 d.2.2).map fun p0 =>
  totTowerK (triK X X16 d.1) cs kLo kHi 0 p0
def towersShfK (X X16 : Int) (useMarked : Bool) (targetM kLo kHi : Nat) (w : Int) (d : SlotData) :
    List (List Int) :=
 (buildBasesK X X16 useMarked targetM d.2.1 d.2.2).map fun p0 =>
  shfTowerK (triK X X16 d.1) w kLo kHi 0 p0
def groupStepK (X X16 : Int) (useMarked : Bool) (targetM kLo kHi : Nat) (M : List (List Int))
    (wd : Int × SlotData) : List (List Int) :=
 if wd.1 == 0 then M else addBasisK M (towersShfK X X16 useMarked targetM kLo kHi wd.1 wd.2)
def groupBound (useMarked : Bool) (targetM kHi : Nat) (a : Nat) (wd : Int × SlotData) : Nat :=
 if wd.1 == 0 then a
 else a + wd.1.natAbs * baseBound useMarked targetM wd.2.2.1 wd.2.2.2 * towerFactor wd.2.1 kHi
def stepK (Xt X16t Xs X16s : Int) (sh targetM kLo kHi : Nat) (s : StK) (pt : Corner) : StK :=
 let N := shapeRadix sh
 let st := shapeStart sh
 let useMarked := useMarkedOf sh targetM
 let numBases := if useMarked then 5 else 1
 let initBases : List (List Int) := List.replicate numBases (List.replicate (kHi + 1 - kLo) 0)
 let d0 := slotPolysCorner N st pt 0 1
 let gs := maskGroups N st pt (masksOf sh targetM)
 let tot' := if pt.cs == 0 then s.1.1
  else addBasisK s.1.1 (towersTotK Xt X16t useMarked targetM kLo kHi pt.cs d0)
 let lt' := if pt.cs == 0 then s.2.1
  else s.2.1 + pt.cs.natAbs * baseBound useMarked targetM d0.2.1 d0.2.2 * towerFactor d0.1 kHi
 let shf' := if pt.cf == 0 || kHi == 0 then s.1.2
  else addBasisK s.1.2 ((gs.foldl (groupStepK Xs X16s useMarked targetM kLo kHi) initBases).map
   fun tw => tw.map (Int.mul pt.cf))
 let ls' := if pt.cf == 0 || kHi == 0 then s.2.2
  else s.2.2 + pt.cf.natAbs * gs.foldl (groupBound useMarked targetM kHi) 0
 ((tot', shf'), (lt', ls'))
def initK (sh targetM kLo kHi : Nat) : StK :=
 let useMarked : Bool := decide (4 ≤ sh) && decide (1 ≤ targetM)
 let numBases := if useMarked then 5 else 1
 ((List.replicate numBases (List.replicate (kHi + 1 - kLo) 0),
   List.replicate numBases (List.replicate (kHi + 1 - kLo) 0)), (0, 0))
def decodeK (B : Nat) : Nat → Nat → Int → PolyAB
 | 0, _, _ => []
 | fuel + 1, k, v =>
    let X : Int := Int.ofNat (2 ^ B)
    let r := v % X
    let d := if X ≤ 2 * r then r - X else r
    let v' := (v - d) / X
    if d == 0 then decodeK B fuel (k + 1) v' else (k, d) :: decodeK B fuel (k + 1) v'
abbrev StoreK := (List (List PolyAB) × List (List PolyAB)) × (Nat × Nat)
def evK (B : Nat) (p : PolyAB) : Int :=
 p.foldr (fun kv a => a + kv.2 * Int.ofNat (2 ^ (B * kv.1))) 0
def encS (Bt Bs : Nat) (L : StoreK) : StK :=
 ((L.1.1.map fun tw => tw.map (evK Bt), L.1.2.map fun tw => tw.map (evK Bs)), L.2)
def decS (Bt Bs F : Nat) (s : StK) : StoreK :=
 ((s.1.1.map fun tw => tw.map (decodeK Bt F 0), s.1.2.map fun tw => tw.map (decodeK Bs F 0)), s.2)
end Uniform2754.ChainDetailed.Product.RankCert
