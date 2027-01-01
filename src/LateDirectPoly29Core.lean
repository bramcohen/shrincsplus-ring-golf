import Alias29Alphabet
import LateDirectBank

/-! Computable incremental-`mulLin` `BoxPoly29` rate engine (`C4+.1`).
Zero Mathlib imports; pure structural `List Int` polynomials (degree ≤ 28,
coefficients `< 2^526`, zero divisions) over unpacked 4-level `List Nat`
block grids (`cap + 2 ≤ 10` per axis). -/
namespace Uniform2754.LateProduct.Fast.Poly29

set_option maxRecDepth 65000
set_option maxHeartbeats 50000000

abbrev Poly := List Int
abbrev PolyVec := List Poly

/-! ### 1. Exact `List Int` polynomial primitives (no truncation needed for degree ≤ 28) -/

def addPoly : Poly → Poly → Poly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addPoly xs ys

def subPoly : Poly → Poly → Poly
  | [], ys => ys.map (- ·)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: subPoly xs ys

def scalePoly (c : Int) : Poly → Poly
  | [] => []
  | x :: xs => (c * x) :: scalePoly c xs

def mulLinAux (c0 c1 carry : Int) : Poly → Poly
  | [] => if carry == 0 then [] else [carry]
  | x :: xs => (x * c0 + carry) :: mulLinAux c0 c1 (x * c1) xs

def mulLin (c0 c1 : Int) (p : Poly) : Poly :=
  if c0 == 0 && c1 == 0 then [] else mulLinAux c0 c1 0 p

def mulLinPow (c0 c1 : Int) : Nat → Poly → Poly
  | 0, p => p
  | n + 1, p => mulLinPow c0 c1 n (mulLin c0 c1 p)

def addVec : PolyVec → PolyVec → PolyVec
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addPoly x y :: addVec xs ys

def subVec : PolyVec → PolyVec → PolyVec
  | [], ys => ys.map (fun p => p.map (- ·))
  | xs, [] => xs
  | x :: xs, y :: ys => subPoly x y :: subVec xs ys

def scaleVec (c : Int) (v : PolyVec) : PolyVec :=
  if c == 0 then [] else if c == 1 then v else v.map (scalePoly c)

def mulLinVec (c0 c1 : Int) (v : PolyVec) : PolyVec :=
  if c0 == 0 && c1 == 0 then [] else v.map (mulLin c0 c1)

def stepK (c0 c1 : Int) : Nat → Poly → PolyVec
  | 0, _ => []
  | n + 1, cur => cur :: stepK c0 c1 n (mulLin c0 c1 cur)

def polyGet (p : Poly) (s : Nat) : Int := p.getD s 0

/-! ### 2. Unpacked 4-level `List Nat` block grids (`10 × 10 × 10 × 10`) -/

def listModify {α : Type} : List α → Nat → (α → α) → List α
  | [], _, _ => []
  | x :: xs, 0, f => f x :: xs
  | x :: xs, i + 1, f => x :: listModify xs i f

def gridRadix (b : Nat) : Nat :=
  if b < 2 then 255 else if b < 8 then 1445 else 2025

def gridLookup (b : Nat) : Nat :=
  if b = 0 then Alias29.Alphabet.top
  else if b = 1 then Alias29.Alphabet.second
  else if b < 8 then Alias29.Alphabet.middle
  else Alias29.Alphabet.last

def gridCap (b : Nat) : Nat :=
  if b = 0 then 7 else if b = 1 then 6 else if b < 8 then 8 else 7

def gridStarts (u b : Nat) : Nat :=
  if b = 0 then 4
  else if b = 1 then (if u = 16 then 3 else if u = 32 then 2 else 1)
  else 0

def zero4 : List (List (List (List Nat))) :=
  List.replicate 10 (List.replicate 10 (List.replicate 10 (List.replicate 10 0)))

def inc4 (g : List (List (List (List Nat)))) (x y z w : Nat) : List (List (List (List Nat))) :=
  listModify g x (fun g1 =>
    listModify g1 y (fun g2 =>
      listModify g2 z (fun g3 =>
        listModify g3 w (· + 1))))

def buildHistAux (w : Nat) : Nat → List (List (List (List Nat)))
  | 0 => zero4
  | j + 1 =>
    let a := Alias29.Alphabet.word w j
    let d0 := Alias29.Alphabet.digit a 0
    let d1 := Alias29.Alphabet.digit a 1
    let d2 := Alias29.Alphabet.digit a 2
    let d3 := Alias29.Alphabet.digit a 3
    inc4 (buildHistAux w j) d0 d1 d2 d3

def addL1 : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addL1 xs ys

def addL2 : List (List Nat) → List (List Nat) → List (List Nat)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addL1 x y :: addL2 xs ys

def addL3 : List (List (List Nat)) → List (List (List Nat)) → List (List (List Nat))
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addL2 x y :: addL3 xs ys

def prefGo {α : Type} (add : α → α → α) (acc : α) : List α → List α
  | [] => []
  | x :: xs => acc :: prefGo add (add acc x) xs

def pref1 (xs : List Nat) : List Nat := prefGo (· + ·) 0 xs
def pref2 (xs : List (List Nat)) : List (List Nat) :=
  prefGo addL1 (List.replicate 10 0) xs
def pref3 (xs : List (List (List Nat))) : List (List (List Nat)) :=
  prefGo addL2 (List.replicate 10 (List.replicate 10 0)) xs
def pref4 (xs : List (List (List (List Nat)))) : List (List (List (List Nat))) :=
  prefGo addL3 (List.replicate 10 (List.replicate 10 (List.replicate 10 0))) xs

def sumToN {α : Type} (add : α → α → α) (z : α) (n : Nat) (xs : List α) : List α :=
  let tot := (xs.take n).foldl add z
  listModify xs n (fun _ => tot)

def sumN1 (n : Nat) (xs : List Nat) : List Nat := sumToN (· + ·) 0 n xs
def sumN2 (n : Nat) (xs : List (List Nat)) : List (List Nat) :=
  sumToN addL1 (List.replicate 10 0) n xs
def sumN3 (n : Nat) (xs : List (List (List Nat))) : List (List (List Nat)) :=
  sumToN addL2 (List.replicate 10 (List.replicate 10 0)) n xs
def sumN4 (n : Nat) (xs : List (List (List (List Nat)))) : List (List (List (List Nat))) :=
  sumToN addL3 (List.replicate 10 (List.replicate 10 (List.replicate 10 0))) n xs

structure BlockGrid where
  radix : Nat
  cap : Nat
  cnt : List (List (List (List Nat)))
  mass : List (List (List (List Nat)))

def get4 (g : List (List (List (List Nat)))) (x y z w : Nat) : Nat :=
  (((g.getD x []).getD y []).getD z []).getD w 0

def BlockGrid.getCnt (g : BlockGrid) (x y z w : Nat) : Nat := get4 g.cnt x y z w
def BlockGrid.getMass (g : BlockGrid) (x y z w : Nat) : Nat := get4 g.mass x y z w

def buildBlockGrid (b : Nat) : BlockGrid :=
  let r := gridRadix b
  let c := gridCap b
  let n := c + 1
  let h := buildHistAux (gridLookup b) r
  let c3 := h.map (fun g1 => g1.map (fun g2 => g2.map pref1))
  let c2 := c3.map (fun g1 => g1.map pref2)
  let c1 := c2.map pref3
  let cntGrid := pref4 c1
  let m3 := h.map (fun g1 => g1.map (fun g2 => g2.map (sumN1 n)))
  let m2 := m3.map (fun g1 => g1.map (sumN2 n))
  let m1 := m2.map (sumN3 n)
  let massGrid := sumN4 n m1
  ⟨r, c, cntGrid, massGrid⟩

/-! ### 3. Linear coordinate factors and 2D+2D incremental `BoxPoly29` pass -/

def fallNat (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (n - k) * fallNat n k

def chooseNat (n k : Nat) : Nat :=
  if k > n then 0
  else
    let rec go (num den : Nat) : Nat → Nat
      | 0 => num / den
      | i + 1 => go (num * (n - i)) (den * (i + 1)) i
    go 1 1 k

def resOp (m lo : Bool) (r : Nat) (p0 p1 : Int) (p : Poly) : Poly :=
  if m then
    if lo then [] else mulLin (128 * (r : Int) * (16 * (r : Int) + p0)) (128 * (r : Int) * p1) p
  else scalePoly 2 p

def resOpVec (m lo : Bool) (r : Nat) (p0 p1 : Int) (v : PolyVec) : PolyVec :=
  if m then
    if lo then [] else mulLinVec (128 * (r : Int) * (16 * (r : Int) + p0)) (128 * (r : Int) * p1) v
  else scaleVec 2 v

structure InnerPt where
  sx : Bool
  sy : Bool
  raF : Poly
  raT : Poly
  lo0 : Int
  lo1 : Int
  ctr0 : Int
  ctr1 : Int

structure OuterZW where
  z : Nat
  w : Nat
  sz : Bool
  sw : Bool
  hi0 : Int
  hi1 : Int
  p2_0 : Int
  p2_1 : Int
  q3_0 : Int
  q3_1 : Int
  pts : List InnerPt

def buildOuterZW (g : BlockGrid) (u b : Nat) (v inc : Bool) : List OuterZW :=
  let s_st := gridStarts u b
  let r := g.radix
  let cap := g.cap
  let n := cap + 1
  let cnn := g.getCnt n n n n
  (List.range (n + 1)).flatMap fun z =>
    (List.range (n + 1)).filterMap fun w =>
      let pts := (List.range (n + 1)).flatMap fun x =>
        (List.range (n + 1)).filterMap fun y =>
          let m := g.getMass x y z w
          if m == 0 then none
          else
            let p0_0 : Int :=
              (if n ≤ x then 16 * r else 0) +
              (if v then 0 else 32 * g.getCnt x n n n) +
              (if n ≤ y then 8 * cnn else 0) +
              (if n ≤ z then 4 * g.getCnt n y n n else 0) +
              (if n ≤ w then 2 * g.getCnt n y z n else 0)
            let p0_1 : Int := 2 * g.getCnt n y z w
            let q1_0 : Int :=
              (if n ≤ y then 16 * r else 0) +
              (if v then 0 else 32 * g.getCnt n y n n) +
              (if n ≤ z then 8 * cnn else 0) +
              (if n ≤ w then 4 * g.getCnt n n z n else 0)
            let q1_1 : Int := 4 * g.getCnt n n z w
            let ri := resOp inc (decide (0 < s_st)) r p0_0 p0_1 [(m : Int)]
            let raF := resOp false (decide (1 < s_st)) r q1_0 q1_1 ri
            let raT := resOp true (decide (1 < s_st)) r q1_0 q1_1 ri
            let lo0 : Int := (if 0 < s_st then 0 else p0_0) + (if 1 < s_st then 0 else q1_0)
            let lo1 : Int := (if 0 < s_st then 0 else p0_1) + (if 1 < s_st then 0 else q1_1)
            let ctr0 : Int :=
              (if n ≤ x then 8 * cnn else 0) +
              (if n ≤ y then 4 * g.getCnt x n n n else 0) +
              (if n ≤ z then 2 * g.getCnt x y n n else 0) +
              (if n ≤ w then g.getCnt x y z n else 0)
            let ctr1 : Int := g.getCnt x y z w
            some ⟨decide (x ≤ cap), decide (y ≤ cap), raF, raT, lo0, lo1, ctr0, ctr1⟩
      if pts.isEmpty then none
      else
        let p2_0 : Int :=
          (if n ≤ z then 16 * r else 0) +
          (if v then 0 else 32 * g.getCnt n n z n) +
          (if n ≤ w then 8 * cnn else 0)
        let p2_1 : Int := 8 * g.getCnt n n n w
        let q3_0 : Int :=
          (if n ≤ w then 16 * r else 0) +
          (if v then 0 else 32 * g.getCnt n n n w)
        let q3_1 : Int := 16 * cnn
        let hi0 : Int := (if 2 < s_st then 0 else p2_0) + (if 3 < s_st then 0 else q3_0)
        let hi1 : Int := (if 2 < s_st then 0 else p2_1) + (if 3 < s_st then 0 else q3_1)
        some ⟨z, w, decide (z ≤ cap), decide (w ≤ cap), hi0, hi1, p2_0, p2_1, q3_0, q3_1, pts⟩

/-- Compute `(in_cT, in_cF)` of length `deg_e + 1` for a fixed `(oz, e, a_m1)`. -/
def computeInnerPair (oz : OuterZW) (deg_e kp : Nat) (a_m1 : Bool) : PolyVec × PolyVec :=
  let (q00, q01, q10, q11) := oz.pts.foldl (fun (a00, a01, a10, a11) pt =>
    let ra := if a_m1 then pt.raT else pt.raF
    if ra.isEmpty then (a00, a01, a10, a11)
    else
      let bp := mulLinPow pt.lo0 pt.lo1 kp ra
      let rows := stepK pt.ctr0 pt.ctr1 (deg_e + 1) bp
      if pt.sx then
        if pt.sy then (a00, a01, a10, addVec a11 rows)
        else (a00, a01, addVec a10 rows, a11)
      else
        if pt.sy then (a00, addVec a01 rows, a10, a11)
        else (addVec a00 rows, a01, a10, a11))
    ([], [], [], [])
  let in_cT := if a_m1 then q11 else subVec q01 q11
  let in_cF := subVec (if a_m1 then q10 else subVec q00 q10) in_cT
  (in_cT, in_cF)

/-- For a fixed `(e, uh)` and `(a_m1, c_m2, r_m3)`, reduce a list of `(oz, vec)` into `(accT, accF)`
for `o = true` and `o = false`, truncated to `max_k + 1` entries. -/
def reduceZW (r s_st max_k : Nat) (c_m2 r_m3 : Bool) (items : List (OuterZW × PolyVec)) :
    PolyVec × PolyVec :=
  let (accT, accF) := items.foldl (fun (aT, aF) (oz, vec) =>
    if r_m3 && !oz.sz then (aT, aF)
    else
      let v0 := vec.take (max_k + 1)
      let v1 := resOpVec c_m2 (decide (2 < s_st)) r oz.p2_0 oz.p2_1 v0
      let v2 := resOpVec r_m3 (decide (3 < s_st)) r oz.q3_0 oz.q3_1 v1
      let neg := !r_m3 && oz.sz
      if oz.sw then
        (if neg then subVec aT v2 else addVec aT v2, aF)
      else
        (aT, if neg then subVec aF v2 else addVec aF v2))
    ([], [])
  (accT, subVec accF accT)

/-- Slice of reduced `(o = true, o = false)` vectors at a single `uh` for all valid `(a_m1, c_m2, r_m3)`. -/
structure UhSlice where
  -- For `v = true` (only needed when `!inc`, `a_m1 = c_m2 = r_m3 = false`):
  vT_000 : PolyVec × PolyVec
  -- For `v = false`, indexed by `(a_m1, c_m2, r_m3)`:
  vF : Bool → Bool → Bool → PolyVec × PolyVec

def emptyUhSlice : UhSlice := ⟨([], []), fun _ _ _ => ([], [])⟩

def evalUhSlice (r s_st e uh : Nat) (inc : Bool)
    (curT : List (OuterZW × PolyVec))
    (curF : Bool → Bool → List (OuterZW × PolyVec)) : UhSlice :=
  let max_k0 := 28 - e - uh
  let vT0 := if inc then ([], []) else reduceZW r s_st max_k0 false false curT
  let mk (a_m1 c_m2 r_m3 : Bool) : PolyVec × PolyVec :=
    let de := (if inc then 2 else 0) + (if a_m1 then 2 else 0)
    let dl := (if c_m2 then 2 else 0) + (if r_m3 then 2 else 0)
    if de > e || (a_m1 && 1 < s_st) || (c_m2 && 2 < s_st) || (r_m3 && 3 < s_st) || uh + dl > 28 - e then
      ([], [])
    else
      reduceZW r s_st (28 - e - (uh + dl)) c_m2 r_m3 (curF a_m1 c_m2)
  let r000 := mk false false false
  let r001 := mk false false true
  let r010 := mk false true false
  let r011 := mk false true true
  let r100 := mk true false false
  let r101 := mk true false true
  let r110 := mk true true false
  let r111 := mk true true true
  ⟨vT0, fun a c rm =>
    match a, c, rm with
    | false, false, false => r000
    | false, false, true  => r001
    | false, true,  false => r010
    | false, true,  true  => r011
    | true,  false, false => r100
    | true,  false, true  => r101
    | true,  true,  false => r110
    | true,  true,  true  => r111⟩

def stepItems (nxt_max_k : Nat) (items : List (OuterZW × PolyVec)) : List (OuterZW × PolyVec) :=
  items.map fun (oz, vec) =>
    (oz, mulLinVec oz.hi0 oz.hi1 (vec.take (nxt_max_k + 1)))

/-- Combine the 5-wide sliding window `(s0 = uh(l), s2 = uh(l-2), s4 = uh(l-4))` into
`((ke_F, ko_F), (ke_T, ko_T))` for `(e, l)`. -/
def combineAtL (e l : Nat) (inc : Bool) (s0 s2 s4 : UhSlice) :
    (PolyVec × PolyVec) × (PolyVec × PolyVec) :=
  let fe0 := (fallNat e 0 : Int)
  let fe2 := (fallNat e 2 : Int)
  let fe4 := (fallNat e 4 : Int)
  let fl0 := (fallNat l 0 : Int)
  let fl2 := (fallNat l 2 : Int)
  let fl4 := (fallNat l 4 : Int)
  let pick (o : Bool) (p : PolyVec × PolyVec) : PolyVec := if o then p.1 else p.2
  let buildO (o : Bool) : PolyVec × PolyVec :=
    let ke := if inc then [] else scaleVec (4 * fe0 * fl0) (pick o s0.vT_000)
    let ko0 :=
      if inc then []
      else scaleVec (2 * fe0 * fl0) (subVec (pick o (s0.vF false false false)) (pick o s0.vT_000))
    let addTerm (acc : PolyVec) (a_m1 c_m2 r_m3 : Bool) : PolyVec :=
      if !(inc || a_m1 || c_m2 || r_m3) then acc
      else
        let de := (if inc then 2 else 0) + (if a_m1 then 2 else 0)
        let dl := (if c_m2 then 2 else 0) + (if r_m3 then 2 else 0)
        if de > e || dl > l then acc
        else
          let fe := if de == 0 then fe0 else if de == 2 then fe2 else fe4
          let fl := if dl == 0 then fl0 else if dl == 2 then fl2 else fl4
          let sl := if dl == 0 then s0 else if dl == 2 then s2 else s4
          addVec acc (scaleVec (fe * fl) (pick o (sl.vF a_m1 c_m2 r_m3)))
    let ko :=
      let ko := addTerm [] false false false
      let ko := addTerm ko false false true
      let ko := addTerm ko false true false
      let ko := addTerm ko false true true
      let ko := addTerm ko true false false
      let ko := addTerm ko true false true
      let ko := addTerm ko true true false
      addTerm ko true true true
    (ke, addVec ko0 ko)
  (buildO false, buildO true)

/-! ### 4. Table-checking drivers (`detailTable` + `poolTable`) -/

def checkPolyLe (T : Bank.Table) (pos : Nat) (p : Poly) (len : Nat) : Bool :=
  let rec go (s : Nat) : Poly → Bool
    | [] => true
    | x :: xs =>
      if s ≥ len then true
      else decide (0 ≤ x ∧ x.toNat ≤ Bank.read T pos s) && go (s + 1) xs
  go 0 p

def checkDetailGo (Tdet : Bank.Table) (f e l : Nat) (inc : Bool) :
    Nat → Nat → PolyVec → PolyVec → PolyVec → PolyVec → Bool
  | 0, _, _, _, _, _ => true
  | rem + 1, k, ef, of_, et, ot =>
    let len := k + e + l + 1
    let ok :=
      checkPolyLe Tdet (Bank.fine f k e l inc false 0) (ef.headD []) len &&
      checkPolyLe Tdet (Bank.fine f k e l inc false 2) (of_.headD []) len &&
      checkPolyLe Tdet (Bank.fine f k e l inc true 0) (et.headD []) len &&
      checkPolyLe Tdet (Bank.fine f k e l inc true 2) (ot.headD []) len
    ok && checkDetailGo Tdet f e l inc rem (k + 1) ef.tail of_.tail et.tail ot.tail

def checkDetailPair (Tdet : Bank.Table) (f e l : Nat) (inc : Bool)
    (keF koF keT koT : PolyVec) : Bool :=
  let kLim := if f == 0 then 29 else 11 - (e + l)
  checkDetailGo Tdet f e l inc kLim 0 keF koF keT koT

def checkPoolK (Tpool : Bank.Table) (f d : Nat) (inc : Bool) :
    Nat → Nat → PolyVec → PolyVec → Bool
  | 0, _, _, _ => true
  | rem + 1, k, pf, pt =>
    let len := k + d + 1
    checkPolyLe Tpool (Bank.pool f k d inc false) (pf.headD []) len &&
    checkPolyLe Tpool (Bank.pool f k d inc true) (pt.headD []) len &&
    checkPoolK Tpool f d inc rem (k + 1) pf.tail pt.tail

def checkPoolD (Tpool : Bank.Table) (f : Nat) (inc : Bool)
    (poolF poolT : List PolyVec) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, d =>
    checkPoolK Tpool f d inc (29 - d) 0 (poolF.getD d []) (poolT.getD d []) &&
    checkPoolD Tpool f inc poolF poolT rem (d + 1)

def checkPoolTableAcc (Tpool : Bank.Table) (f : Nat) (inc : Bool)
    (poolF poolT : List PolyVec) : Bool :=
  checkPoolD Tpool f inc poolF poolT 29 0

def loopLStep (Tdet : Bank.Table) (f r s_st e deg_e : Nat) (inc : Bool) :
    Nat → Nat →
    List (OuterZW × PolyVec) →
    List (OuterZW × PolyVec) → List (OuterZW × PolyVec) →
    List (OuterZW × PolyVec) → List (OuterZW × PolyVec) →
    UhSlice → UhSlice → UhSlice → UhSlice →
    List PolyVec → List PolyVec →
    Option (List PolyVec × List PolyVec)
  | 0, _, _, _, _, _, _, _, _, _, _, pF, pT => some (pF, pT)
  | rem + 1, l, cT, cFFT, cFFF, cFTT, cFTF, w1, w2, w3, w4, pF, pT =>
    let curFn (a c : Bool) :=
      match a, c with
      | false, true  => cFFT
      | false, false => cFFF
      | true,  true  => cFTT
      | true,  false => cFTF
    let s0 := evalUhSlice r s_st e l inc cT curFn
    let ((keF, koF), (keT, koT)) := combineAtL e l inc s0 w2 w4
    let d := e + l
    let detOk :=
      if (f == 0 && d == 0) || (f > 0 && d ≤ 10) then
        checkDetailPair Tdet f e l inc keF koF keT koT
      else true
    if !detOk then none
    else
      let (pF', pT') :=
        if f == 0 then (pF, pT)
        else
          let bin := (chooseNat d e : Int)
          let totF := scaleVec bin (addVec keF koF)
          let totT := scaleVec bin (addVec keT koT)
          (listModify pF d (fun cur => addVec cur totF),
           listModify pT d (fun cur => addVec cur totT))
      match rem with
      | 0 => some (pF', pT')
      | _ =>
        let nxtMaxK := deg_e - (l + 1)
        loopLStep Tdet f r s_st e deg_e inc rem (l + 1)
          (stepItems nxtMaxK cT)
          (stepItems nxtMaxK cFFT)
          (stepItems nxtMaxK cFFF)
          (stepItems nxtMaxK cFTT)
          (stepItems nxtMaxK cFTF)
          s0 w1 w2 w3 pF' pT'

def loopEStep (Tdet Tpool : Bank.Table) (f r s_st : Nat) (inc : Bool)
    (ozF ozT : List OuterZW) :
    Nat → Nat → List PolyVec → List PolyVec → Bool
  | 0, _, poolF, poolT =>
    if f == 0 then true else checkPoolTableAcc Tpool f inc poolF poolT
  | rem + 1, e, poolF, poolT =>
    let deg_e := 28 - e
    let lCount := if f == 0 then 1 else deg_e + 1
    let de0 := if inc then 2 else 0
    let de1 := de0 + 2
    let curT0 :=
      if inc then []
      else ozT.map fun oz => (oz, (computeInnerPair oz deg_e e false).2)
    let curF00 :=
      if de0 > e then []
      else ozF.map fun oz =>
        let (cT, cF) := computeInnerPair oz deg_e (e - de0) false
        (oz, cT, cF)
    let curF10 :=
      if de1 > e || 1 < s_st then []
      else ozF.map fun oz =>
        let (cT, cF) := computeInnerPair oz deg_e (e - de1) true
        (oz, cT, cF)
    let cF_FT := curF00.map fun (oz, cT, _) => (oz, cT)
    let cF_FF := curF00.map fun (oz, _, cF) => (oz, cF)
    let cF_TT := curF10.map fun (oz, cT, _) => (oz, cT)
    let cF_TF := curF10.map fun (oz, _, cF) => (oz, cF)
    match loopLStep Tdet f r s_st e deg_e inc lCount 0
        curT0 cF_FT cF_FF cF_TT cF_TF
        emptyUhSlice emptyUhSlice emptyUhSlice emptyUhSlice poolF poolT with
    | none => false
    | some (pF', pT') => loopEStep Tdet Tpool f r s_st inc ozF ozT rem (e + 1) pF' pT'

/-- Run one full `(f, inc)` channel pass, checking `detailTable` inline and accumulating
the binomial sum for `poolTable` (for `f ≥ 1`) with a 5-wide sliding `uh` window. -/
def checkChannel (g : BlockGrid) (Tdet Tpool : Bank.Table) (f : Nat) (inc : Bool) : Bool :=
  let u := if f == 2 then 32 else if f == 3 then 64 else 16
  let b := if f == 0 then 0 else if f ≤ 3 then 1 else if f == 4 then 2 else 8
  let s_st := gridStarts u b
  let r := g.radix
  let ozF := buildOuterZW g u b false inc
  let ozT := if inc then [] else buildOuterZW g u b true inc
  let eCount := if f ≤ 2 then 1 else 29
  loopEStep Tdet Tpool f r s_st inc ozF ozT eCount 0
    (List.replicate 29 []) (List.replicate 29 [])

def checkTables04 (Tdet Tpool : Bank.Table) : Bool :=
  let g0 := buildBlockGrid 0
  let g1 := buildBlockGrid 1
  let g2 := buildBlockGrid 2
  checkChannel g0 Tdet Tpool 0 false &&
  checkChannel g1 Tdet Tpool 1 false &&
  checkChannel g1 Tdet Tpool 2 false &&
  checkChannel g1 Tdet Tpool 3 false &&
  checkChannel g2 Tdet Tpool 4 false &&
  checkChannel g2 Tdet Tpool 4 true

def checkTables5 (Tdet Tpool : Bank.Table) : Bool :=
  let g8 := buildBlockGrid 8
  checkChannel g8 Tdet Tpool 5 false &&
  checkChannel g8 Tdet Tpool 5 true

end Uniform2754.LateProduct.Fast.Poly29
