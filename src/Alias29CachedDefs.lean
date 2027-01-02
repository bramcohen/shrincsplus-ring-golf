import Alias29Cache
import Mathlib.Tactic.Eval
import Lean.ToExpr

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000

namespace Alias29.FastRows
open Alphabet

namespace Cache

def validB : Cache → Bool
  | .entry k v => decide (k.compute = v)
  | .fork _ l r => validB l && validB r

theorem valid_of_validB : ∀ {t : Cache}, t.validB = true → t.valid
  | .entry k v, h => (of_decide_eq_true h : k.compute = v)
  | .fork _ l r, h => by
    rw [validB, Bool.and_eq_true] at h
    exact ⟨valid_of_validB (t := l) h.1, valid_of_validB (t := r) h.2⟩

def left : Cache → Cache
  | .fork _ l _ => l
  | t => t

def right : Cache → Cache
  | .fork _ _ r => r
  | t => t

theorem valid_of_quad : ∀ {t : Cache},
    t.left.left.validB = true →
    t.left.right.validB = true →
    t.right.left.validB = true →
    t.right.right.validB = true →
    t.valid
  | .entry _ _, h0, _, _, _ => valid_of_validB h0
  | .fork _ (.entry _ _) (.entry _ _), h0, _, h2, _ =>
    ⟨valid_of_validB h0, valid_of_validB h2⟩
  | .fork _ (.entry _ _) (.fork _ _ _), h0, _, h2, h3 =>
    ⟨valid_of_validB h0, ⟨valid_of_validB h2, valid_of_validB h3⟩⟩
  | .fork _ (.fork _ _ _) (.entry _ _), h0, h1, h2, _ =>
    ⟨⟨valid_of_validB h0, valid_of_validB h1⟩, valid_of_validB h2⟩
  | .fork _ (.fork _ _ _) (.fork _ _ _), h0, h1, h2, h3 =>
    ⟨⟨valid_of_validB h0, valid_of_validB h1⟩, ⟨valid_of_validB h2, valid_of_validB h3⟩⟩

theorem valid_of_halves : ∀ {t : Cache}, t.left.valid → t.right.valid → t.valid
  | .entry _ _, h, _ => h
  | .fork _ _ _, hl, hr => ⟨hl, hr⟩
theorem valid_of_8 {t : Cache}
    (h000 : t.left.left.left.validB = true) (h001 : t.left.left.right.validB = true)
    (h010 : t.left.right.left.validB = true) (h011 : t.left.right.right.validB = true)
    (h100 : t.right.left.left.validB = true) (h101 : t.right.left.right.validB = true)
    (h110 : t.right.right.left.validB = true) (h111 : t.right.right.right.validB = true) :
    t.valid :=
  valid_of_halves (valid_of_quad h000 h001 h010 h011) (valid_of_quad h100 h101 h110 h111)

theorem valid_of_16 {t : Cache}
    (h0000 : t.left.left.left.left.validB = true) (h0001 : t.left.left.left.right.validB = true)
    (h0010 : t.left.left.right.left.validB = true) (h0011 : t.left.left.right.right.validB = true)
    (h0100 : t.left.right.left.left.validB = true) (h0101 : t.left.right.left.right.validB = true)
    (h0110 : t.left.right.right.left.validB = true) (h0111 : t.left.right.right.right.validB = true)
    (h1000 : t.right.left.left.left.validB = true) (h1001 : t.right.left.left.right.validB = true)
    (h1010 : t.right.left.right.left.validB = true) (h1011 : t.right.left.right.right.validB = true)
    (h1100 : t.right.right.left.left.validB = true) (h1101 : t.right.right.left.right.validB = true)
    (h1110 : t.right.right.right.left.validB = true) (h1111 : t.right.right.right.right.validB = true) :
    t.valid :=
  valid_of_halves (valid_of_8 h0000 h0001 h0010 h0011 h0100 h0101 h0110 h0111)
    (valid_of_8 h1000 h1001 h1010 h1011 h1100 h1101 h1110 h1111)

#print axioms valid_of_halves

end Cache

namespace FastLit
open Lean

def intToFastExpr : Int → Expr
  | .ofNat n => mkApp (.const ``Int.ofNat []) (mkRawNatLit n)
  | .negSucc n => mkApp (.const ``Int.negSucc []) (mkRawNatLit n)

def queryToFastExpr (q : Query) : Expr :=
  mkApp7 (.const ``Query.mk []) (toExpr q.mark)
    (mkRawNatLit q.b) (mkRawNatLit q.s) (mkRawNatLit q.m)
    (mkRawNatLit q.k) (mkRawNatLit q.a) (mkRawNatLit q.c)

def cacheToFastExpr : Cache → Expr
  | .entry k v => mkApp2 (.const ``Cache.entry []) (queryToFastExpr k) (intToFastExpr v)
  | .fork c l r =>
    mkApp3 (.const ``Cache.fork []) (mkRawNatLit c) (cacheToFastExpr l) (cacheToFastExpr r)

scoped instance (priority := high) cacheToExpr : ToExpr Cache where
  toTypeExpr := .const ``Cache []
  toExpr := cacheToFastExpr

end FastLit

namespace Build

structure Pt where
  diff : Int
  fx : Bool
  fy : Bool
  fz : Bool
  fw : Bool
  c00 : Nat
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

def histLoop : Nat → Nat → Array Nat → Array Nat
  | 0, _, arr => arr
  | rem + 1, wCur, arr =>
    let a := wCur &&& 65535
    let d0 := a &&& 15
    let d1 := (a >>> 4) &&& 15
    let d2 := (a >>> 8) &&& 15
    let d3 := (a >>> 12) &&& 15
    let idx := (d0 + 1) + 10 * ((d1 + 1) + 10 * ((d2 + 1) + 10 * (d3 + 1)))
    histLoop rem (wCur >>> 16) (arr.modify idx (· + 1))

def prefixLoop (stride : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, arr => arr
  | rem + 1, i, arr =>
    let arr' :=
      if (i / stride) % 10 == 0 then arr
      else
        let prev := arr[i - stride]?.getD 0
        arr.modify i (· + prev)
    prefixLoop stride rem (i + 1) arr'

def buildCntArr (b : Nat) : Array Nat :=
  let arr := histLoop (radix b) (lookup b) (Array.replicate 10000 0)
  let arr := prefixLoop 1 10000 0 arr
  let arr := prefixLoop 10 10000 0 arr
  let arr := prefixLoop 100 10000 0 arr
  prefixLoop 1000 10000 0 arr

def buildFTabAux (b : Nat) (isMark : Bool) : Nat → Nat → Array Int → Array Int
  | 0, _, acc => acc
  | rem + 1, f, acc =>
    let v : Int := if isMark then Int.ofNat f else Int.ofNat (multi b f)
    buildFTabAux b isMark rem (f + 1) (acc.push v)

def initAmtLoop (n : Nat) (cntArr : Array Nat) (fTab : Array Int) :
    Nat → Nat → Array Int → Array Int
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let x := i % 10
    let y := (i / 10) % 10
    let z := (i / 100) % 10
    let w := i / 1000
    let v : Int :=
      if decide (n < x) || decide (n < y) || decide (n < z) || decide (n < w) then 0
      else
        let c := cntArr[i]?.getD 0
        fTab[c]?.getD 0
    initAmtLoop n cntArr fTab rem (i + 1) (acc.push v)

def diffLoop (stride : Nat) : Nat → Nat → Array Int → Array Int
  | 0, _, arr => arr
  | rem + 1, i, arr =>
    let cur := arr[i]?.getD 0
    let nxt : Int := if (i / stride) % 10 == 9 then 0 else arr[i + stride]?.getD 0
    diffLoop stride rem (i + 1) (arr.modify i (fun _ => cur - nxt))

def collectPtsLoop (n : Nat) (cntArr : Array Nat) (diffArr : Array Int) :
    Nat → List Pt → List Pt
  | 0, acc => acc
  | i + 1, acc =>
    let d := diffArr[i]?.getD 0
    if d == 0 then collectPtsLoop n cntArr diffArr i acc
    else
      let x := i % 10
      let y := (i / 10) % 10
      let z := (i / 100) % 10
      let w := i / 1000
      if decide (n < x) || decide (n < y) || decide (n < z) || decide (n < w) then
        collectPtsLoop n cntArr diffArr i acc
      else
        let rd (u0 u1 u2 u3 : Nat) : Nat :=
          cntArr[u0 + 10 * (u1 + 10 * (u2 + 10 * u3))]?.getD 0
        let pt : Pt := {
          diff := d
          fx := decide (n ≤ x)
          fy := decide (n ≤ y)
          fz := decide (n ≤ z)
          fw := decide (n ≤ w)
          c00 := rd n n n n
          c01 := rd x n n n
          c02 := rd x y n n
          c03 := rd x y z n
          c04 := rd x y z w
          c12 := rd n y n n
          c13 := rd n y z n
          c14 := rd n y z w
          c23 := rd n n z n
          c24 := rd n n z w
          c34 := rd n n n w
        }
        collectPtsLoop n cntArr diffArr i (pt :: acc)

def buildPts (b : Nat) (isMark : Bool) : List Pt :=
  let n := cap b + 1
  let cntArr := buildCntArr b
  let fTab := buildFTabAux b isMark (radix b + 1) 0 #[]
  let amt := initAmtLoop n cntArr fTab 10000 0 #[]
  let d1 := diffLoop 1 10000 0 amt
  let d2 := diffLoop 10 10000 0 d1
  let d3 := diffLoop 100 10000 0 d2
  let d4 := diffLoop 1000 10000 0 d3
  collectPtsLoop n cntArr d4 10000 []

def centralAB (p : Pt) : Nat × Nat :=
  ((if p.fx then p.c00 * 8 else 0) +
   (if p.fy then p.c01 * 4 else 0) +
   (if p.fz then p.c02 * 2 else 0) +
   (if p.fw then p.c03 else 0),
   p.c04)

def frontAB (s m : Nat) (p : Pt) : Nat × Nat :=
  let c32 := if m == 2 then 32 else 0
  if s == 0 && (m == 0 || m == 2) then
    ((if p.fx then p.c00 * 16 else 0) + p.c01 * c32 +
     (if p.fy then p.c00 * 24 else 0) +
     (if p.fz then p.c12 * 4 else 0) + (if p.fw then p.c13 * 2 else 0) +
     p.c12 * c32 + (if p.fz then p.c00 * 8 else 0) +
     (if p.fw then p.c23 * 4 else 0),
     p.c14 * 2 + p.c24 * 4)
  else if s == 1 && (m == 0 || m == 2) then
    ((if p.fy then p.c00 * 16 else 0) + p.c12 * c32 +
     (if p.fz then p.c00 * 8 else 0) + (if p.fw then p.c23 * 4 else 0),
     p.c24 * 4)
  else (0, 0)

def backAB (s m : Nat) (p : Pt) : Nat × Nat :=
  let c32 := if m == 2 then 32 else 0
  if decide (s < 3) && (m == 0 || m == 2) then
    ((if p.fz then p.c00 * 16 else 0) + p.c23 * c32 +
     (if p.fw then p.c00 * 24 else 0) + p.c34 * c32,
     p.c34 * 8 + p.c00 * 16)
  else if s == 3 && (m == 0 || m == 2) then
    ((if p.fw then p.c00 * 16 else 0) + p.c34 * c32,
     p.c00 * 16)
  else (0, 0)

def markCAB (d : Nat) (p : Pt) : Nat × Nat :=
  match d with
  | 1 => (if p.fx then p.c00 * 8 else 0, 0)
  | 2 => ((if p.fx then p.c00 * 8 else 0) + (if p.fy then p.c01 * 4 else 0), 0)
  | 3 => ((if p.fx then p.c00 * 8 else 0) + (if p.fy then p.c01 * 4 else 0) +
          (if p.fz then p.c02 * 2 else 0), 0)
  | 4 => centralAB p
  | _ => (0, 0)

def markAAB (s d : Nat) (p : Pt) : Nat × Nat :=
  match s, d with
  | 0, 1 =>
    ((if p.fx then p.c00 * 16 else 0) + p.c01 * 32 +
     (if p.fy then p.c00 * 16 else 0) + p.c12 * 32 +
     (if p.fz then p.c00 * 8 else 0) + (if p.fw then p.c23 * 4 else 0),
     p.c24 * 4)
  | 0, 2 =>
    ((if p.fx then p.c00 * 16 else 0) + p.c01 * 32 +
     (if p.fy then p.c00 * 24 else 0) + p.c12 * 32, 0)
  | 0, 3 =>
    ((if p.fx then p.c00 * 16 else 0) + p.c01 * 32 +
     (if p.fy then p.c00 * 24 else 0) + (if p.fz then p.c12 * 4 else 0) +
     p.c12 * 32 + (if p.fz then p.c00 * 8 else 0), 0)
  | 0, 4 => frontAB 0 2 p
  | 1, 1 | 1, 4 => frontAB 1 2 p
  | 1, 2 => ((if p.fy then p.c00 * 16 else 0) + p.c12 * 32, 0)
  | 1, 3 => ((if p.fy then p.c00 * 16 else 0) + p.c12 * 32 +
             (if p.fz then p.c00 * 8 else 0), 0)
  | _, _ => (0, 0)

def markBAB (s d : Nat) (p : Pt) : Nat × Nat :=
  if decide (s < 3) then
    match d with
    | 1 | 2 | 4 => backAB 0 2 p
    | 3 =>
      ((if p.fz then p.c00 * 16 else 0) + p.c23 * 32 +
       (if p.fw then p.c00 * 16 else 0) + p.c34 * 32,
       p.c00 * 16)
    | _ => (0, 0)
  else if s == 3 then
    match d with
    | 1 | 2 | 3 | 4 => backAB 3 2 p
    | _ => (0, 0)
  else (0, 0)

def shlI (x : Int) (k : Nat) : Int :=
  match x with
  | .ofNat n => .ofNat (n <<< k)
  | .negSucc n => -(.ofNat ((n + 1) <<< k))

def mulBinomAux (a b : Nat) : Nat → List Nat → List Nat
  | carry, [] => if carry == 0 then [] else [carry]
  | carry, c :: cs => (carry + c * a) :: mulBinomAux a b (c * b) cs

def powMul : Nat → (Nat × Nat) → List Nat → List Nat
  | 0, _, poly => poly
  | e + 1, ab, poly =>
    if ab.1 == 0 && ab.2 == 0 then []
    else powMul e ab (mulBinomAux ab.1 ab.2 0 poly)

def addScaled (diff : Int) : List Nat → List Int → List Int
  | [], acc => acc
  | c :: cs, [] =>
    (if c == 0 then 0 else diff * Int.ofNat c) :: addScaled diff cs []
  | c :: cs, a :: as =>
    (if c == 0 then a else a + diff * Int.ofNat c) :: addScaled diff cs as

def packAcc (sh : Nat) : Nat → List Int → Int
  | _, [] => 0
  | j, a :: as => shlI a (sh * j) + packAcc sh (j + 1) as

def ptsCode0 : List Pt := buildPts 0 false
def ptsCode1 : List Pt := buildPts 1 false
def ptsCode2 : List Pt := buildPts 2 false
def ptsCode8 : List Pt := buildPts 8 false
def ptsMark0 : List Pt := buildPts 0 true
def ptsMark1 : List Pt := buildPts 1 true
def ptsMark2 : List Pt := buildPts 2 true
def ptsMark8 : List Pt := buildPts 8 true

def ptsFor (mk : Bool) (b : Nat) : List Pt :=
  if mk then
    if b == 0 then ptsMark0 else if b == 1 then ptsMark1 else if b == 2 then ptsMark2 else ptsMark8
  else
    if b == 0 then ptsCode0 else if b == 1 then ptsCode1 else if b == 2 then ptsCode2 else ptsCode8

def evalQuery (q : Query) : Int :=
  let pts := ptsFor q.mark q.b
  let sh := if q.mark then 136 else 1632
  let acc := pts.foldl (fun acc p =>
    let ca := if q.mark then markCAB q.m p else centralAB p
    let fa := if q.mark then markAAB q.s q.m p else frontAB q.s q.m p
    let ba := if q.mark then markBAB q.s q.m p else backAB q.s q.m p
    let poly := powMul q.c ba (powMul q.a fa (powMul q.k ca [1]))
    addScaled p.diff poly acc) []
  packAcc sh 0 acc

def decodeQuery (idx : Nat) : Query :=
  let c := idx % 7; let idx := idx / 7
  let a := idx % 7; let idx := idx / 7
  let k := idx % 7; let idx := idx / 7
  let m := idx % 5; let idx := idx / 5
  let s := idx % 5; let idx := idx / 5
  let b := idx % 11; let idx := idx / 11
  { mark := idx != 0, b := b, s := s, m := m, k := k, a := a, c := c }

def undeltaAux : Nat → List Nat → List Query
  | _, [] => []
  | prev, d :: ds =>
    let cur := prev + d
    decodeQuery cur :: undeltaAux cur ds

def dummyCache : Cache := .entry ⟨false, 0, 0, 0, 0, 0, 0⟩ 0

def buildMidAux : Nat → List (Query × Int) → Cache
  | _, [] => dummyCache
  | _, [(q, v)] => .entry q v
  | 0, (q, v) :: _ => .entry q v
  | fuel + 1, xs =>
    let mid := xs.length / 2
    let l := xs.take mid
    let r := xs.drop mid
    let cut := match r with
      | (qr, _) :: _ => qr.index
      | [] => 0
    .fork cut (buildMidAux fuel l) (buildMidAux fuel r)

def buildTabD (deltas : List Nat) : Cache :=
  let qs := undeltaAux 0 deltas
  let pairs := qs.map fun q => (q, evalQuery q)
  buildMidAux pairs.length pairs

end Build

open FastLit in
def tab0 : Cache := eval% Build.buildTabD [7595,49,49,49,49,49,2500,1,1,1,1,2,1,1,1,1,3,1,1,1,4,1,1,5]
open FastLit in
def tab24 : Cache := eval% Build.buildTabD [10368,6,15,1,1,1,3,1,1,1,4,1,1,5,1,6,22,1,1,4,1,1,5,1]
open FastLit in
def tab48 : Cache := eval% Build.buildTabD [10458,29,1,5,1,6,36,6,483,1,1,1,1,1,2,1,1,1,1,3,1,1,1,4]
open FastLit in
def tab72 : Cache := eval% Build.buildTabD [11047,1,5,1,6,14,1,1,1,1,3,1,1,1,4,1,1,5,1,6,21,1,1,1]
open FastLit in
def tab96 : Cache := eval% Build.buildTabD [11130,1,1,5,1,6,28,1,1,5,1,6,35,1,6,42,785,1,1,1,1,45,1,1]
open FastLit in
def tab120 : Cache := eval% Build.buildTabD [12107,46,1,1,47,1,48,489,1,1,1,1,1,44,1,1,1,1,45,1,1,1,46,1]
open FastLit in
def tab144 : Cache := eval% Build.buildTabD [12889,47,1,48,785,1,1,1,1,45,1,1,1,46,1,1,47,1,48,489,1,1,1,1]
open FastLit in
def tab168 : Cache := eval% Build.buildTabD [14460,44,1,1,1,1,45,1,1,1,46,1,1,47,1,48,2500,1,1,1,1,2,1,1]
open FastLit in
def tab192 : Cache := eval% Build.buildTabD [17209,1,3,1,1,1,4,1,1,5,1,6,15,1,1,1,3,1,1,1,4,1,1,5]
open FastLit in
def tab216 : Cache := eval% Build.buildTabD [17270,6,22,1,1,4,1,1,5,1,6,29,1,5,1,6,36,6,483,1,1,1,1,1]
open FastLit in
def tab240 : Cache := eval% Build.buildTabD [17892,1,1,1,1,3,1,1,1,4,1,1,5,1,6,14,1,1,1,1,3,1,1,1]
open FastLit in
def tab264 : Cache := eval% Build.buildTabD [17948,1,1,5,1,6,21,1,1,1,4,1,1,5,1,6,28,1,1,5,1,6,35,1]
open FastLit in
def tab288 : Cache := eval% Build.buildTabD [18088,42,50520,1,1,1,1,2,1,1,1,1,3,1,1,1,4,1,1,5,1,6,15,1]
open FastLit in
def tab312 : Cache := eval% Build.buildTabD [68701,1,3,1,1,1,4,1,1,5,1,6,22,1,1,4,1,1,5,1,6,29,1,5]
open FastLit in
def tab336 : Cache := eval% Build.buildTabD [68804,6,36,6,483,1,1,1,1,1,2,1,1,1,1,3,1,1,1,4,1,1,5,1]
open FastLit in
def tab360 : Cache := eval% Build.buildTabD [69370,14,1,1,1,1,3,1,1,1,4,1,1,5,1,6,21,1,1,1,4,1,1,5]
open FastLit in
def tab384 : Cache := eval% Build.buildTabD [69448,6,28,1,1,5,1,6,35,1,6,42,35428,1,1,1,1,2,1,1,1,1,3,1]
open FastLit in
def tab408 : Cache := eval% Build.buildTabD [105023,1,4,1,1,5,1,6,15,1,1,1,3,1,1,1,4,1,1,5,1,6,22,1]
open FastLit in
def tab432 : Cache := eval% Build.buildTabD [105108,4,1,1,5,1,6,29,1,5,1,6,36,6,141,1,1,1,1,2,1,1,1,1]
open FastLit in
def tab456 : Cache := eval% Build.buildTabD [105364,1,1,1,4,1,1,5,1,6,15,1,1,1,3,1,1,1,4,1,1,5,1,6]
open FastLit in
def tab480 : Cache := eval% Build.buildTabD [105449,1,1,4,1,1,5,1,6,29,1,5,1,6,36,6,141,1,1,1,1,2,1,1]
open FastLit in
def tab504 : Cache := eval% Build.buildTabD [105703,1,3,1,1,1,4,1,1,5,1,6,15,1,1,1,3,1,1,1,4,1,1,5]
open FastLit in
def tab528 : Cache := eval% Build.buildTabD [105764,6,22,1,1,4,1,1,5,1,6,29,1,5,1,6,36,6,827,1,1,1,1,45]
open FastLit in
def tab552 : Cache := eval% Build.buildTabD [106773,1,1,46,1,1,47,1,48,147,1,1,1,1,45,1,1,1,46,1,1,47,1,48]
open FastLit in
def tab576 : Cache := eval% Build.buildTabD [107409,1,1,1,1,45,1,1,1,46,1,1,47,1,48,833,1,1,1,1,45,1,1,1]
open FastLit in
def tab600 : Cache := eval% Build.buildTabD [108536,1,1,47,1,48,147,1,1,1,1,45,1,1,1,46,1,1,47,1,48,147,1,1]
open FastLit in
def tab624 : Cache := eval% Build.buildTabD [109127,1,45,1,1,1,46,1,1,47,1,48,2548,1,1,1,1,2,1,1,1,1,3,1]
open FastLit in
def tab648 : Cache := eval% Build.buildTabD [111883,1,4,1,1,5,1,6,15,1,1,1,3,1,1,1,4,1,1,5,1,6,22,1]
open FastLit in
def tab672 : Cache := eval% Build.buildTabD [111968,4,1,1,5,1,6,29,1,5,1,6,36,6,141,1,1,1,1,2,1,1,1,1]
open FastLit in
def tab696 : Cache := eval% Build.buildTabD [112224,1,1,1,4,1,1,5,1,6,15,1,1,1,3,1,1,1,4,1,1,5,1,6]
open FastLit in
def tab720 : Cache := eval% Build.buildTabD [112309,1,1,4,1,1,5,1,6,29,1,5,1,6,36,6,141,1,1,1,1,2,1,1]
open FastLit in
def tab744 : Cache := eval% Build.buildTabD [112563,1,3,1,1,1,4,1,1,5,1,6,15,1,1,1,3,1,1,1,4,1,1,5]
open FastLit in
def tab768 : Cache := eval% Build.buildTabD [112624,6,22,1,1,4,1,1,5,1,6,29,1,5,1,6,36,6,98,1,1,1,1,1]
open FastLit in
def tab792 : Cache := eval% Build.buildTabD [112861,1,1,1,1,3,1,1,1,4,1,1,5,1,6,50429,1,1,1,1,2,1,1,1]
open FastLit in
def tab816 : Cache := eval% Build.buildTabD [163328,3,1,1,1,4,1,1,5,1,6,15,1,1,1,3,1,1,1,4,1,1,5,1]
open FastLit in
def tab840 : Cache := eval% Build.buildTabD [163394,22,1,1,4,1,1,5,1,6,29,1,5,1,6,36,6,141,1,1,1,1,2,1]
open FastLit in
def tab864 : Cache := eval% Build.buildTabD [163669,1,1,3,1,1,1,4,1,1,5,1,6,15,1,1,1,3,1,1,1,4,1,1]
open FastLit in
def tab888 : Cache := eval% Build.buildTabD [163730,1,6,22,1,1,4,1,1,5,1,6,29,1,5,1,6,36,6,141,1,1,1,1]
open FastLit in
def tab912 : Cache := eval% Build.buildTabD [164010,1,1,1,1,3,1,1,1,4,1,1,5,1,6,15,1,1,1,3,1,1,1,4]
open FastLit in
def tab936 : Cache := eval% Build.buildTabD [164067,1,5,1,6,22,1,1,4,1,1,5,1,6,29,1,5,1,6,36,6,98,1,1]
open FastLit in
def tab960 : Cache := eval% Build.buildTabD [164307,1,1,2,1,1,1,1,3,1,1,1,4,1,1,5,1,6]
end Alias29.FastRows
