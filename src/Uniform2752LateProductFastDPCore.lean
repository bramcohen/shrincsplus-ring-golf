import Alias29Alphabet
import Uniform2754LateProductCheckRaw
import Uniform2754LateProductEndData
import Uniform2754LateProductPeakRaw

/-! Self-contained computable `BoxPoly29` + `b = 8 → 0` backward-DP engine (`C4+.3`).
Eliminates `Uniform2754LateProductCosts.lean` (`2.59 MB`), `Last7..28`, `LastAll`,
`RowsN7..28`, `LateProductRows`, and `RateWords` / `RateFixed*` simultaneously.
Pure structural `List` recursion (zero `WellFounded.fix`, zero `645,888`-bit packing). -/
namespace Uniform2754.LateProduct.FastDP

set_option maxRecDepth 65000
set_option maxHeartbeats 50000000

abbrev Poly := List Int
abbrev PolyVec := List Poly

/-! ### 1. Exact `List Int` polynomial primitives & 4-level block grids -/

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
    inc4 (buildHistAux w j)
      (Alias29.Alphabet.digit a 0) (Alias29.Alphabet.digit a 1)
      (Alias29.Alphabet.digit a 2) (Alias29.Alphabet.digit a 3)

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
def pref2 (xs : List (List Nat)) : List (List Nat) := prefGo addL1 (List.replicate 10 0) xs
def pref3 (xs : List (List (List Nat))) : List (List (List Nat)) :=
  prefGo addL2 (List.replicate 10 (List.replicate 10 0)) xs
def pref4 (xs : List (List (List (List Nat)))) : List (List (List (List Nat))) :=
  prefGo addL3 (List.replicate 10 (List.replicate 10 (List.replicate 10 0))) xs

def sumToN {α : Type} (add : α → α → α) (z : α) (n : Nat) (xs : List α) : List α :=
  listModify xs n (fun _ => (xs.take n).foldl add z)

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
  let cntGrid := pref4 ((h.map fun g1 => g1.map fun g2 => g2.map pref1).map (fun g1 => g1.map pref2) |>.map pref3)
  let massGrid := sumN4 n (((h.map fun g1 => g1.map fun g2 => g2.map (sumN1 n)).map (fun g1 => g1.map (sumN2 n))).map (sumN3 n))
  ⟨r, c, cntGrid, massGrid⟩

/-! ### 2. `BoxPoly29` `vTable` builder for `f = 0..4` -/

def fallNat (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (n - k) * fallNat n k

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

structure UhSlice where
  vT_000 : PolyVec × PolyVec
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

/-! ### 3. Unpacked `vTable` (`ceil(count * 2^304 / Dot.unit b j)`) -/

def ceilDiv (x d : Nat) : Nat := (x + d - 1) / d

def upNat (x s : Nat) : Nat := (x + (2 ^ s - 1)) >>> s

def unitList (r : Nat) : List Nat :=
  let step := 16 * r
  let rec go (cur : Nat) : Nat → List Nat
    | 0 => []
    | rem + 1 => cur :: go (cur * step) rem
  go (4 * step) 29

def interleaveV (unit_j : Nat) : Nat → Poly → Poly → Poly → Poly → List Nat
  | 0, _, _, _, _ => []
  | rem + 1, ef, of_, et, ot =>
    let v0 := ceilDiv ((ef.headD 0).toNat <<< 304) unit_j
    let v1 := ceilDiv ((of_.headD 0).toNat <<< 304) unit_j
    let v2 := ceilDiv ((et.headD 0).toNat <<< 304) unit_j
    let v3 := ceilDiv ((ot.headD 0).toNat <<< 304) unit_j
    v0 :: v1 :: v2 :: v3 :: interleaveV unit_j rem ef.tail of_.tail et.tail ot.tail

/-- Build `[vRow(k=0), vRow(k=1), ..., vRow(k=28-(e+l))]` for fixed `(e, l)`. -/
def buildVRowsAtEL (units : List Nat) (d : Nat) :
    Nat → Nat → PolyVec → PolyVec → PolyVec → PolyVec → List (List Nat)
  | 0, _, _, _, _, _ => []
  | rem + 1, k, ef, of_, et, ot =>
    let j := k + d
    let row := interleaveV (units.getD j 1) (j + 1) (ef.headD []) (of_.headD []) (et.headD []) (ot.headD [])
    row :: buildVRowsAtEL units d rem (k + 1) ef.tail of_.tail et.tail ot.tail

def buildChannelL (units : List Nat) (r s_st e deg_e : Nat) (inc : Bool) :
    Nat → Nat →
    List (OuterZW × PolyVec) →
    List (OuterZW × PolyVec) → List (OuterZW × PolyVec) →
    List (OuterZW × PolyVec) → List (OuterZW × PolyVec) →
    UhSlice → UhSlice → UhSlice → UhSlice →
    List (List (List Nat))
  | 0, _, _, _, _, _, _, _, _, _, _ => []
  | rem + 1, l, cT, cFFT, cFFF, cFTT, cFTF, w1, w2, w3, w4 =>
    let curFn (a c : Bool) :=
      match a, c with
      | false, true  => cFFT
      | false, false => cFFF
      | true,  true  => cFTT
      | true,  false => cFTF
    let s0 := evalUhSlice r s_st e l inc cT curFn
    let ((keF, koF), (keT, koT)) := combineAtL e l inc s0 w2 w4
    let d := e + l
    let rowsK := buildVRowsAtEL units d (28 - d + 1) 0 keF koF keT koT
    match rem with
    | 0 => [rowsK]
    | _ =>
      let nxtMaxK := deg_e - (l + 1)
      rowsK :: buildChannelL units r s_st e deg_e inc rem (l + 1)
        (stepItems nxtMaxK cT)
        (stepItems nxtMaxK cFFT)
        (stepItems nxtMaxK cFFF)
        (stepItems nxtMaxK cFTT)
        (stepItems nxtMaxK cFTF)
        s0 w1 w2 w3

def buildChannelE (units : List Nat) (f r s_st : Nat) (inc : Bool)
    (ozF ozT : List OuterZW) : Nat → Nat → List (List (List (List Nat)))
  | 0, _ => []
  | rem + 1, e =>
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
    let sliceL := buildChannelL units r s_st e deg_e inc lCount 0
      curT0 cF_FT cF_FF cF_TT cF_TF
      emptyUhSlice emptyUhSlice emptyUhSlice emptyUhSlice
    sliceL :: buildChannelE units f r s_st inc ozF ozT rem (e + 1)

/-- Channel table indexed by `[e][l][k][r]`. -/
abbrev VChannel := List (List (List (List Nat)))

def buildChannelV (g : BlockGrid) (f : Nat) (inc : Bool) : VChannel :=
  let u := if f == 2 then 32 else if f == 3 then 64 else 16
  let b := if f == 0 then 0 else if f ≤ 3 then 1 else 2
  let s_st := gridStarts u b
  let r := g.radix
  let units := unitList r
  let ozF := buildOuterZW g u b false inc
  let ozT := if inc then [] else buildOuterZW g u b true inc
  let eCount := if f ≤ 2 then 1 else 29
  buildChannelE units f r s_st inc ozF ozT eCount 0

structure Rates04 where
  v0 : VChannel
  v1 : VChannel
  v2 : VChannel
  v3 : VChannel
  v4F : VChannel
  v4T : VChannel

def buildRates04 : Rates04 :=
  let g0 := buildBlockGrid 0
  let g1 := buildBlockGrid 1
  let g2 := buildBlockGrid 2
  ⟨buildChannelV g0 0 false,
   buildChannelV g1 1 false,
   buildChannelV g1 2 false,
   buildChannelV g1 3 false,
   buildChannelV g2 4 false,
   buildChannelV g2 4 true⟩

def Rates04.getChannel (R : Rates04) (u b : Nat) (i : Bool) : VChannel :=
  if b == 0 then R.v0
  else if b == 1 then
    if i then []
    else if u == 16 then R.v1 else if u == 32 then R.v2 else R.v3
  else if i then R.v4T else R.v4F

/-! ### 4. Unpacked 1D/2D lower-triangle DP and `b = 8 → 0` backward synthesis -/

def scoreOpt (p : Digits.Options) (v e l : Nat) : Nat :=
  max (max (p.fresh.apply v e l) (p.x.apply v e l))
      (max (p.y.apply v e l) (p.z.apply v e l))

def stepRow1D (p : Digits.Options) : List Nat → List Nat
  | v :: (vE :: rest) => ceilDiv (scoreOpt p v vE 0) Digits.unit :: stepRow1D p (vE :: rest)
  | _ => []

def run1D (p : Rates) : Nat → List Nat → Nat
  | 0, r => r.headD 0
  | 1, r =>
    let last := (stepRow1D p.plain r).headD 0
    let v0 := r.headD 0
    let v1 := (r.tail).headD 0
    let one := max (ceilDiv (p.y.apply v0 v1 0) Digits.unit)
                   (ceilDiv (p.z.apply v0 v1 0) Digits.unit)
    max last one
  | 2, r =>
    let r1 := stepRow1D p.plain r
    let last := (stepRow1D p.plain r1).headD 0
    let w0 := r1.headD 0
    let w1 := (r1.tail).headD 0
    let one := max (ceilDiv (p.y.apply w0 w1 0) Digits.unit)
                   (ceilDiv (p.z.apply w0 w1 0) Digits.unit)
    let v0 := r.headD 0
    let v1 := (r.tail).headD 0
    let v2 := (r.tail.tail).headD 0
    let s0 := ceilDiv (p.z.apply v0 v1 0) Digits.unit
    let s1 := ceilDiv (p.z.apply v1 v2 0) Digits.unit
    let two := ceilDiv (p.y.apply s0 s1 0) Digits.unit
    max last (max one two)
  | rem + 3, r => run1D p (rem + 2) (stepRow1D p.plain r)

def stepRow2D (p : Digits.Options) : List Nat → List Nat → List Nat
  | v :: (vL :: rest), vE :: restE =>
    ceilDiv (scoreOpt p v vE vL) Digits.unit :: stepRow2D p (vL :: rest) restE
  | _, _ => []

def stepTri2D (p : Digits.Options) : List (List Nat) → List (List Nat)
  | r0 :: (r1 :: rest) => stepRow2D p r0 r1 :: stepTri2D p (r1 :: rest)
  | _ => []

def run2D (p : Rates) : Nat → List (List Nat) → Nat
  | 0, g => (g.headD []).headD 0
  | 1, g =>
    let g1 := stepTri2D p.plain g
    let last := (g1.headD []).headD 0
    let r0 := g.headD []
    let r1 := g.tail.headD []
    let v00 := r0.headD 0
    let v01 := r0.tail.headD 0
    let v10 := r1.headD 0
    let one := max (ceilDiv (p.y.apply v00 v10 v01) Digits.unit)
                   (ceilDiv (p.z.apply v00 v10 v01) Digits.unit)
    max last one
  | 2, g =>
    let g1 := stepTri2D p.plain g
    let g2 := stepTri2D p.plain g1
    let last := (g2.headD []).headD 0
    let r0 := g1.headD []
    let r1 := g1.tail.headD []
    let w00 := r0.headD 0
    let w01 := r0.tail.headD 0
    let w10 := r1.headD 0
    let one := max (ceilDiv (p.y.apply w00 w10 w01) Digits.unit)
                   (ceilDiv (p.z.apply w00 w10 w01) Digits.unit)
    let a0 := g.headD []
    let a1 := g.tail.headD []
    let a2 := g.tail.tail.headD []
    let s00 := ceilDiv (p.z.apply (a0.headD 0) (a1.headD 0) (a0.tail.headD 0)) Digits.unit
    let s10 := ceilDiv (p.z.apply (a1.headD 0) (a2.headD 0) (a1.tail.headD 0)) Digits.unit
    let s01 := ceilDiv (p.z.apply (a0.tail.headD 0) (a1.tail.headD 0) (a0.tail.tail.headD 0)) Digits.unit
    let two := ceilDiv (p.y.apply s00 s10 s01) Digits.unit
    max last (max one two)
  | rem + 3, g => run2D p (rem + 2) (stepTri2D p.plain g)

def dotZip : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotZip xs ys

def powList (X n : Nat) : List Nat :=
  let rec go (cur : Nat) : Nat → List Nat
    | 0 => []
    | rem + 1 => cur :: go (cur * X) rem
  go (1 <<< 64) (n + 1)

def buildLanesAtJ (P : Nat) (xPows cF cT : List Nat) (j : Nat) : List Nat :=
  let rec go (s : Nat) (cf ct : List Nat) : Nat → List Nat
    | 0 => []
    | rem + 1 =>
      let a := j - s
      let y := xPows.getD a 0
      let c0 := cf.headD 0 * y
      let c1 := ct.headD 0 * y
      upNat c0 (22 * a) ::
      upNat (c0 * P) (22 * (a + 1)) ::
      upNat c1 (22 * a) ::
      upNat (c1 * P) (22 * (a + 1)) ::
      go (s + 1) cf.tail ct.tail rem
  go 0 cF cT (j + 1)

def buildLanesByJ (X P : Nat) (cF cT : List Nat) (n : Nat) : List (List Nat) :=
  let xPows := powList X n
  (List.range (n + 1)).map fun j => buildLanesAtJ P xPows cF cT j

def synthBlock8 (n u c : Nat) : List Nat × List Nat :=
  let a8 := proposed n u c 8
  let p8 := factorsToRates (finalFactors a8) u 8
  let peaksF := (List.range (n + 1)).map fun t => fastPeak n u c a8 t false
  let peaksT := (List.range (n + 1)).map fun t => fastPeak n u c a8 t true
  let mkRow (i : Bool) : List Nat :=
    (List.range (n + 1)).map fun k =>
      let d := n - k
      let g0 := (List.range (d + 1)).map fun e =>
        let partF := fastH c k e 0 i false * peaksF.getD (k + e) 0
        let partT := fastH c k e 0 i true * peaksT.getD (k + e) 0
        ceilRatio (partF + partT) (4 * 32400 ^ (k + e + 1))
      run1D p8 d g0 + 1
  (mkRow false, mkRow true)

def stepBlock (R : Rates04) (n u c b : Nat) (cNext : List Nat × List Nat) : List Nat × List Nat :=
  let a := proposed n u c b
  let dPar := proposed n u c (b + 1)
  let p := factorsToRates (ordinaryFactors a dPar) u b
  let lanesByJ := buildLanesByJ dPar.X dPar.P cNext.1 cNext.2 n
  let mkRow (i : Bool) : List Nat :=
    let ch := R.getChannel u b i
    if ch.isEmpty then List.replicate (n + 1) 1
    else
      (List.range (n + 1)).map fun k =>
        let d := n - k
        let g0 := (List.range (d + 1)).map fun e =>
          let chE := ch.getD e []
          (List.range (d - e + 1)).map fun l =>
            let vRow := (chE.getD l []).getD k []
            upNat (dotZip vRow (lanesByJ.getD (k + e + l) [])) 368
        run2D p d g0 + 1
  (mkRow false, mkRow true)

def synthBlock0 (R : Rates04) (n u c : Nat) (c1 : List Nat × List Nat) : List Nat :=
  let d1 := proposed n u c 1
  let lanesByJ := buildLanesByJ d1.X d1.P c1.1 c1.2 n
  let ch0 := (R.v0.getD 0 []).getD 0 []
  (List.range (n + 1)).map fun k =>
    upNat (dotZip (ch0.getD k []) (lanesByJ.getD k [])) 368 + 1

def chooseNat (n k : Nat) : Nat :=
  if k > n then 0
  else
    let rec go (num den : Nat) : Nat → Nat
      | 0 => num / den
      | i + 1 => go (num * (n - i)) (den * (i + 1)) i
    go 1 1 k

def totalCostList (n u : Nat) (c0 : List Nat) : Nat :=
  let rec go (k : Nat) (xs : List Nat) : Nat → Nat
    | 0 => 0
    | rem + 1 =>
      chooseNat n k * ((u - 1) ^ (n - k) * xs.headD 0) + go (k + 1) xs.tail rem
  go 0 c0 (n + 1)

def synthAllBlocks (R : Rates04) (n u c : Nat) : List (List Nat × List Nat) :=
  let c8 := synthBlock8 n u c
  let c7 := stepBlock R n u c 7 c8
  let c6 := stepBlock R n u c 6 c7
  let c5 := stepBlock R n u c 5 c6
  let c4 := stepBlock R n u c 4 c5
  let c3 := stepBlock R n u c 3 c4
  let c2 := stepBlock R n u c 2 c3
  let c1 := stepBlock R n u c 1 c2
  let c0 := (synthBlock0 R n u c c1, [])
  [c0, c1, c2, c3, c4, c5, c6, c7, c8]

def checkTripleDP (R : Rates04) (n u c : Nat) : Bool :=
  let p := proposed n u c
  let banksOk := (List.range 8).all fun j => decide (bankOK (p (j + 1)))
  let linksOk := (List.range 7).all fun j =>
    let a := p (j + 1)
    let d := p (j + 2)
    (a.P == d.Q) && decide (factorsToRates (ordinaryFactors a d) u (j + 1)).plain.fits
  let fit8 := decide (factorsToRates (finalFactors (p 8)) u 8).plain.fits
  if !(banksOk && linksOk && fit8) then false
  else
    let c0 := (synthAllBlocks R n u c).headD ([], []) |>.1
    decide (totalCostList n u c0 ≤ (price n u c + 1) * (u ^ n * 2 ^ 20))

def checkAllTriples132 : Bool :=
  let R := buildRates04
  (List.range 22).all fun i =>
    let n := i + 7
    checkTripleDP R n 16 0 && checkTripleDP R n 16 1 &&
    checkTripleDP R n 32 0 && checkTripleDP R n 32 1 &&
    checkTripleDP R n 64 0 && checkTripleDP R n 64 1

end Uniform2754.LateProduct.FastDP
