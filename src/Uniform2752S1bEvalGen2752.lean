import Lean.ToExpr
import Mathlib.Tactic.Eval
import Uniform2752S1bCheckFast
import Uniform2752InteriorBandRates
import Uniform2752InteriorBandAllowances

/-! Pure computable forward generator for `Uniform2752S1bLoad{29..45}Data`,
replacing all retained base-85 witness streams (`splitStream`, `frontStream`,
`pricesStream`, `miscStream`) and `fidxTable`s across widths `k ∈ {0, 1, 2}`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen
open FirstCover FirstCover.Rank.Packed
open Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveBinsTab
open Uniform2752InteriorBandSieveAggLookup Uniform2752InteriorBandSieveBinsFast
open Uniform2752RetainedFrontGaps Uniform2752RetainedFrontWalkFast
open Uniform2752RetainedFrontUniversalMenus
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace FastLit
open Lean
scoped instance (priority := high) natToExpr : ToExpr Nat where
  toTypeExpr := .const ``Nat []
  toExpr n := mkRawNatLit n
end FastLit

/-- Per-width materialized cell tuple:
`(allPrices, allEntries, allWords, earlyPack, middlePack)` where each entry of
`allEntries` is `(blocks, prices, guards, fidx)`. -/
abbrev CellBundle :=
  List (List Nat) × List (List (Nat × Nat × Nat × Nat)) × List (List Nat) × Nat × Nat

/-- Per-load materialized bundle: `(slotSplits, fronts, [K0, K1, K2])`. -/
abbrev LoadBundle :=
  List (List (List (Nat × Nat))) × List Nat × List CellBundle

def endpointsArr : Array Nat := #[1, 2, 3, 5, 8, 13, 20, 33]
def endpointsList : List Nat := [1, 2, 3, 5, 8, 13, 20, 33]

def epIdx (e : Nat) : Nat :=
  match e with
  | 1 => 0 | 2 => 1 | 3 => 2 | 5 => 3 | 8 => 4 | 13 => 5 | 20 => 6 | 33 => 7 | _ => 8

/-! ### 1. Memoized global `bins(0..33)` and universal `21`-column menus -/

private def fastBuildAllBins : Array Rows := Id.run do
  let mut aggArr : Array (Array Nat) := Array.mkEmpty 63
  for eta' in [:3] do
    for col in [:21] do
      let mut a := Array.replicate 4386 0
      for p in aggD (col % 7) (col / 7) eta' do
        if p.1 < 4386 then
          a := a.set! p.1 p.2
      aggArr := aggArr.push a
  let mut erasArr : Array (Array Nat) := Array.mkEmpty 34
  let mut erasSuf : Array (Array Nat) := Array.mkEmpty 34
  for i in [:34] do
    let e := (erasV i).toArray
    erasArr := erasArr.push e
    let mut suf := Array.replicate 129 0
    let mut run := 0
    for k in [:129] do
      let d := 128 - k
      run := run + e.getD d 0
      suf := suf.set! d run
    erasSuf := erasSuf.push suf
  let mut allOut : Array Rows := Array.mkEmpty 34
  for i in [:34] do
    let eArr := erasArr.getD i #[]
    let sArr := erasSuf.getD i #[]
    let mut rowsOut : Array (Nat × Nat × List (Nat × List (Nat × Nat))) := #[]
    for M in [:34] do
      for eta' in [:3] do
        let gs := gapTab.getD (3 * M + eta') []
        if i ≤ M && !gs.isEmpty then
          let maxG := gs.foldl max 0
          let mBase := (M - i) * 129
          let mut lows : Array (Nat × List (Nat × Nat)) := #[]
          for step in [:maxG + 1] do
            let low := maxG - step
            let gLo := max i low
            let mut ser : Array (Nat × Nat) := #[]
            for col in [:21] do
              let colAgg := aggArr.getD (21 * eta' + col) #[]
              let mut sum := 0
              if low == 0 then
                for off in [:129 - gLo] do
                  let g := gLo + off
                  let av := colAgg.getD (mBase + g) 0
                  if av != 0 then
                    sum := sum + av * sArr.getD g 0
              else
                for off in [:129 - gLo] do
                  let g := gLo + off
                  let av := colAgg.getD (mBase + g) 0
                  if av != 0 then
                    sum := sum + av * eArr.getD (g - low) 0
              if sum != 0 then
                ser := ser.push (col, sum)
            if !ser.isEmpty then
              lows := lows.push (low, ser.toList)
          if !lows.isEmpty then
            rowsOut := rowsOut.push (M, eta', lows.toList)
    allOut := allOut.push rowsOut.toList
  return allOut

private def allBinsRows : Array Rows := fastBuildAllBins
private def allUnivMenus : List (List (List UnivRow)) := computeUnivShard 0 21

private def evalPartialArr (q r : Nat) (caps : List Nat) (i : Nat) (bRows : Rows) : Array Nat :=
  let n := CUT + 1 - min i CUT
  let z0 := List.replicate n 0
  bRows.foldl (fun acc entry =>
    let P := profilesF q r caps entry.1 entry.2.1
    if P.isEmpty then acc else walkArr i n P P z0 entry.2.2 acc)
    (Array.replicate 168 0)

private def evalFinalArrQ (q r : Nat) (caps : List Nat) : Array Nat :=
  (List.range (1 + min q 33)).foldl (fun acc i =>
    let pArr := evalPartialArr q r caps i (allBinsRows.getD i [])
    let m := min i CUT
    let den := FAR * NEAR * T ^ i
    (List.range 8).foldl (fun a h =>
      if m ≤ h then
        (List.range 21).foldl (fun a' c =>
          let v := pArr.getD (21 * (h - m) + c) 0
          if v == 0 then a' else a'.modify (21 * h + c) (· + ceildiv v den)) a
      else a) acc)
    (Array.replicate 168 0)

private def greedySplitsAux (mArr eArr : Array Nat) (target : Nat) :
    Nat → List Nat → List (Nat × Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, h0 :: hs =>
    let best := hs.foldl (fun (bestH, bestCut) h =>
      let cand := target - eArr.getD h 0
      if cand < bestCut then (h, cand) else (bestH, bestCut))
      (h0, target - eArr.getD h0 0)
    let cut := best.2
    let todo := h0 :: hs
    let keep := todo.filter fun h => decide (mArr.getD h 0 ≤ cut)
    let rest := todo.filter fun h => !decide (mArr.getD h 0 ≤ cut)
    let mask := keep.foldl (fun acc h => acc + (1 <<< h)) 0
    (mask, cut) :: greedySplitsAux mArr eArr target fuel rest

/-! ### 2. Fast `Array`-backed transport and polynomial evaluation -/

private def jnArr : Array (Array Nat) :=
  (Uniform2752InteriorBandTransportCheck.JN.map List.toArray).toArray

private def jgArr : Array (Array Nat) :=
  (Uniform2752InteriorBandTransportCheckG.JG.map List.toArray).toArray

private def lnArr : Array (Array (Array Nat)) :=
  (Uniform2752InteriorBandTransportCheck.LN.map fun m => (m.map List.toArray).toArray).toArray

private def zero10Arr : Array Nat := Array.replicate 10 0
private def shapeArr : Array Nat := #[1, 2, 4, 8, 17, 42, 76, 250]

private def fastTransport (guard : Bool) (rows : Array (Array Nat)) : Nat := Id.run do
  let r0 := rows.getD 0 zero10Arr
  let r1 := rows.getD 1 zero10Arr
  let r2 := rows.getD 2 zero10Arr
  let early := (if guard then 3 * r0.getD 0 0 + 7 * r0.getD 1 0 else 0) +
    r1.getD 0 0 + 3 * r1.getD 1 0 + r2.getD 1 0
  let mut jp : Array Nat := Array.mkEmpty (if guard then 40 else 32)
  let mut anyJp := false
  if guard then
    for cOff in [:8] do
      let v := r0.getD (2 + cOff) 0
      if v != 0 then anyJp := true
      jp := jp.push v
  for h in [:4] do
    let rh := rows.getD (h + 1) zero10Arr
    for cOff in [:8] do
      let v := rh.getD (2 + cOff) 0
      if v != 0 then anyJp := true
      jp := jp.push v
  let mut bestJ := 0
  if anyJp then
    let mat := if guard then jgArr else jnArr
    for row in mat do
      let mut dot := 0
      for idx in [:jp.size] do
        dot := dot + jp.getD idx 0 * row.getD idx 0
      if dot > bestJ then bestJ := dot
  let mut lagSum := 0
  for idx in [:6] do
    let rl := rows.getD (5 + idx) zero10Arr
    let mut anyLag := false
    for cOff in [:8] do
      if rl.getD (2 + cOff) 0 != 0 then anyLag := true
    if anyLag then
      let mut bestL := 0
      for row in lnArr.getD idx #[] do
        let mut dot := 0
        for c in [:8] do
          dot := dot + rl.getD (2 + c) 0 * row.getD c 0
        if dot > bestL then bestL := dot
      lagSum := lagSum + bestL
  return early + bestJ + lagSum

private structure PolySpec where
  monomials : Array (Array Nat)
  laterCoeff : Array Nat
  markedRows : Array (Array Nat × Array (Nat × Nat))

private def decChoice : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, n => if n == 0 then [] else ((n % 9) - 1) :: decChoice f (n / 9)

private def buildPolySpec (q c : Nat) (packedChoices : List Nat) : PolySpec := Id.run do
  let chs : Array (List Nat) := (packedChoices.map (decChoice 4)).toArray
  let poly := Uniform2752InteriorBandTariff.polynomial Uniform2752InteriorBandTariffCheck.TK q c
  let nTerms := poly.length
  let mut monos : Array (Array Nat) := Array.mkEmpty nTerms
  let mut later : Array Nat := Array.mkEmpty nTerms
  let mut byChoice : Array (Array (Nat × Nat)) := Array.replicate chs.size #[]
  let mut termIdx := 0
  for term in poly do
    let k := term.1
    let val := term.2
    let kCodes := (k.map Uniform2752InteriorBandTariff.code).toArray
    monos := monos.push kCodes
    let factor := val * 65536 ^ (4 - k.length)
    let pts := Uniform2752InteriorBandTariff.parts k
    let headCnt := ((pts.head?.map (·.2)).getD 0)
    later := later.push (factor * headCnt)
    for p in pts.drop 1 do
      let jc := p.1.map Uniform2752InteriorBandTariff.code
      for ci in [:chs.size] do
        if chs.getD ci [] == jc then
          byChoice := byChoice.modify ci (fun arr => arr.push (termIdx, factor * p.2))
    termIdx := termIdx + 1
  let mut mRows : Array (Array Nat × Array (Nat × Nat)) := Array.mkEmpty chs.size
  for ci in [:chs.size] do
    mRows := mRows.push ((chs.getD ci []).toArray, byChoice.getD ci #[])
  return ⟨monos, later, mRows⟩

private def h1Guards (idx : Nat) (notTriple : Bool) : Nat :=
  let p : Nat × Nat :=
    match idx with
    | 0 => (0, 0) | 1 => (0, 0)
    | 2 => (0, 3) | 3 => (0, 3) | 4 => (0, 3) | 5 => (0, 3)
    | 6 => (3, 3) | 7 => (3, 3)
    | 8 => (3, 63)
    | _ => (15, 27)
  if notTriple then p.2 else p.1

private structure BandRawOut where
  r : Nat
  datedWord : Nat
  blocksWord : Nat
  pricesWord : Nat
  guardsWord : Nat
  donorWord : Nat

private def evalBand (u : Nat) (basics : Array (Nat × Nat)) (allow : Array (Nat × Nat))
    (colIdx : Array Nat) (specs : Array PolySpec) (e j : Nat) (triple : Bool) : BandRawOut := Id.run do
  let mut P : Array Nat := Array.replicate 46 0
  let mut A : Array (Array Nat) := Array.mkEmpty 36
  let mut H : Array Nat := Array.replicate 44 0
  let mut scales : Array Nat := Array.replicate 36 0
  let mut arr0 := Array.replicate 44 0
  let mut arr1 := Array.replicate 44 0
  let mut arr2 := Array.replicate 44 0
  let mut arr3 := Array.replicate 44 0
  let mut guard0 := 0
  let mut guard1 := 0
  for s in [:46] do
    let b := basics.getD s (0, 1)
    let exits := (if 11 ≤ s then e else 0) + (if 11 ≤ s && s ≤ 14 && u == 16 then 2 else 0)
    let base0 := Uniform2752InteriorBandRates.radd b (exits, 1)
    let base :=
      if j + 10 ≤ s && s ≤ j + 19 then
        Uniform2752InteriorBandRates.radd base0 (allow.getD (s - j) (0, 1))
      else base0
    let amount := fun (flg : Nat) (grd : Bool) => Id.run do
      if b.1 == 0 then return 0
      let blk := s / 4
      let mut used : Array (Array Nat) := Array.mkEmpty 11
      let nA := A.size
      for lagIdx in [:11] do
        let n := 9 + lagIdx
        if s < n || s - n ≥ nA then
          used := used.push zero10Arr
        else
          let t := s - n
          let d := blk - t / 4
          if t > j && 1 ≤ d && d ≤ 3 && (((flg >>> (d - 1)) &&& 1) == 0) then
            used := used.push zero10Arr
          else
            used := used.push (A.getD t zero10Arr)
      let v := if grd then Uniform2752InteriorBandRates.radd base (2 * e, 1) else base
      let x := fastTransport grd used
      return Uniform2752DonorScale.roundUp (32 * (v.1 * (1 <<< 25) + x * v.2)) (v.2 * (1 <<< 25))
    let p := amount 7 false
    P := P.set! s p
    if s < 44 then
      let fastSkip := s < j + 11
      arr0 := arr0.set! s (if fastSkip then p else amount 1 false)
      arr1 := arr1.set! s (if fastSkip then p else amount 3 false)
      arr2 := arr2.set! s (if fastSkip then p else amount 5 false)
      arr3 := arr3.set! s p
    if 9 ≤ s && s ≤ 44 then
      let t := s - 9
      if t == j then
        A := A.push zero10Arr
        H := H.set! t (1 <<< 88)
      else if t < j then
        let pt := P.getD t 0
        let pt1 := P.getD (t + 1) 0
        let both := pt != 0
        let hPre := (max pt pt1 * (if both then 2 else 1)) <<< 72
        H := H.set! t hPre
        let a0 := if both then 1 <<< 24 else 0
        let a1 := if both then 1 <<< 24 else if hPre != 0 then 1 <<< 25 else 0
        let mut aVec := Array.replicate 10 0
        aVec := aVec.set! 0 a0
        aVec := aVec.set! 1 a1
        A := A.push aVec
      else
        let y0 := max 32 (P.getD t 0)
        let y1 := max 32 (P.getD (t + 1) 0)
        let mut chg : Array Nat := Array.mkEmpty 8
        for ii in [:8] do
          let pA := P.getD (t + 9 - ii) 0
          let pB := if ii == 0 then 0 else P.getD (t + 10 - ii) 0
          chg := chg.push (max 32 (max pA pB))
        let spec := specs.getD (colIdx.getD t 0) ⟨#[], #[], #[]⟩
        let nM := spec.monomials.size
        let mut prods : Array Nat := Array.mkEmpty nM
        let mut laterSum := 0
        for m in [:nM] do
          let mono := spec.monomials.getD m #[]
          let mut pr := 1
          for idx in mono do
            pr := pr * chg.getD idx 0
          prods := prods.push pr
          laterSum := laterSum + pr * spec.laterCoeff.getD m 0
        let h := (y0 + y1) * (1 <<< 128) + laterSum
        H := H.set! t (Uniform2752DonorScale.roundUp h (1 <<< 56))
        let mut fScale := 0
        for mr in spec.markedRows do
          let jArr := mr.1
          let terms := mr.2
          let mut v := 0
          for tc in terms do
            v := v + prods.getD tc.1 0 * tc.2
          let mut g := 1
          for idx in jArr do
            g := g * (shapeArr.getD idx 0 * chg.getD idx 0)
          let vv := Uniform2752DonorScale.roundUp v g
          let dLen := jArr.size
          let cand := Uniform2752InteriorBandPrice.root
            (Uniform2752DonorScale.roundUp (vv <<< (45 * dLen)) h) dLen
          if cand > fScale then fScale := cand
        scales := scales.set! t fScale
        let mut aVec : Array Nat := Array.mkEmpty 10
        aVec := aVec.push (Uniform2752DonorScale.roundUp (y0 <<< 153) h)
        aVec := aVec.push (Uniform2752DonorScale.roundUp (y1 <<< 153) h)
        for ii in [:8] do
          aVec := aVec.push
            (Uniform2752DonorScale.roundUp (shapeArr.getD ii 0 * chg.getD ii 0 * fScale) (1 <<< 20))
        A := A.push aVec
    if s == 44 then
      guard0 := Uniform2752DonorScale.roundUp (amount 3 true) 32
      guard1 := Uniform2752DonorScale.roundUp (amount 7 true) 32
  for tOff in [:8] do
    let t := 36 + tOff
    let mut rLate := 0
    for ii in [:44 - t] do
      let pv := P.getD (t + 2 + ii) 0
      if pv > rLate then rLate := pv
    let hLate := ((P.getD t 0 + P.getD (t + 1) 0) <<< 72) +
      Uniform2752RetainedFeeWord.complete (44 - t) rLate
    H := H.set! t hLate
  let stop := min 46 (j + (if triple then 3 else 10))
  let mut maxP := 0
  if j + 1 < stop then
    for sOff in [:stop - (j + 1)] do
      let pv := P.getD (j + 1 + sOff) 0
      if pv > maxP then maxP := pv
  let rOut := Uniform2752DonorScale.roundUp maxP 32
  let mut datedWord := 0
  for s in [:46] do
    datedWord := datedWord + (P.getD s 0 <<< (16 * s))
  let mut pricesWord := 0
  for step in [:44] do
    let t := 43 - step
    pricesWord := (pricesWord <<< 89) + H.getD t 0
  let mut blocksWord := 0
  let arrs : Array (Array Nat) := #[arr0, arr1, arr2, arr3]
  for zOff in [:10] do
    let z := 1 + zOff
    let mut bw := 0
    for g in [:4] do
      let ag := arrs.getD g #[]
      let mut m4 := 0
      for l in [:4] do
        let v := (ag.getD (4 * z + l) 0 + 31) / 32
        if v > m4 then m4 := v
      bw := bw + (m4 <<< (8 * g))
    blocksWord := blocksWord + (bw <<< (32 * z))
  let bonus := if 26 ≤ j then h1Guards (j - 26) (!triple) else 0
  let guardsWord := (guard0 + bonus) + 256 * (guard1 + bonus)
  let mut scalesWord := 0
  if j < 35 then
    let nSc := 35 - j
    for step in [:nSc] do
      let uIdx := nSc - 1 - step
      scalesWord := (scalesWord <<< 27) + scales.getD (j + 1 + uIdx) 0
  let pFn := fun s => P.getD s 0
  let mut donorWord := 0
  for step in [:360] do
    let n := 359 - step
    donorWord := (donorWord <<< 26) +
      Uniform2752DonorScale.field pFn pricesWord scalesWord j (n / 10) (n % 10)
  return ⟨rOut, datedWord, blocksWord, pricesWord, guardsWord, donorWord⟩

/-! ### 3. Pure computable mirror of `sharedQuoteK` for `early` and `middle` -/

private def evalSelectBox (z : Fin 11) (f : Option (Fin 4)) : LawBox :=
  if z.val == 0 then box0
  else if z.val == 1 then
    match f with
    | none => box1
    | some i => if i.val == 2 then box2 else box3
  else if z.val < 8 then
    match f with
    | none => box4
    | some i =>
      if i.val == 0 then box5 else if i.val == 1 then box6
      else if i.val == 2 then box7 else box8
  else
    match f with
    | none => box9
    | some i =>
      if i.val == 0 then box10 else if i.val == 1 then box11
      else if i.val == 2 then box12 else box13

private def evalSelectBoxK (k : Nat) (z : Fin 11) (f : Option (Fin 4)) : LawBox :=
  if z.val == 1 then
    if k == 0 then
      match f with
      | none => FirstCover.Rank.Packed.S1b.boxK0_none
      | some _ => FirstCover.Rank.Packed.S1b.boxK0_3
    else if k == 1 then
      evalSelectBox z f
    else
      match f with
      | none => FirstCover.Rank.Packed.S1b.boxK2_none
      | some i =>
        if i.val == 1 then FirstCover.Rank.Packed.S1b.boxK2_1
        else if i.val == 2 then FirstCover.Rank.Packed.S1b.boxK2_2
        else FirstCover.Rank.Packed.S1b.boxK2_3
  else
    evalSelectBox z f

private def evalBookK (k : Nat) (z : Fin 11) : Part → Option (Fin 4)
  | .inl (some i) => if 11 ≤ 4 + k + (4 * z.val + i.val) then some i else none
  | _ => none

private def evalExitLimitK (k : Nat) (z : Fin 11) (e : Nat) : Nat :=
  exitLimit z (if k == 0 && z.val == 0 then e + 2 else e)

private def allArms : Array (Part × Bool) :=
  #[(.inl none, true), (.inl none, false),
    (.inl (some 0), true), (.inl (some 0), false),
    (.inl (some 1), true), (.inl (some 1), false),
    (.inl (some 2), true), (.inl (some 2), false),
    (.inl (some 3), true), (.inl (some 3), false),
    (.inr true, true), (.inr true, false),
    (.inr false, true), (.inr false, false)]

private def strictCanonical (V : PackedState) : PackedState :=
  let f0 := V false 0; let f1 := V false 1; let f2 := V false 2; let f3 := V false 3
  let f4 := V false 4; let f5 := V false 5; let f6 := V false 6; let f7 := V false 7
  let t0 := V true 0;  let t1 := V true 1;  let t2 := V true 2;  let t3 := V true 3
  let t4 := V true 4;  let t5 := V true 5;  let t6 := V true 6;  let t7 := V true 7
  fun b f =>
    if b then
      match f.val with
      | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3 | 4 => t4 | 5 => t5 | 6 => t6 | _ => t7
    else
      match f.val with
      | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | 4 => f4 | 5 => f5 | 6 => f6 | _ => f7

private def evalModeSteps (k : Nat) (a : Raw) (j : Nat) (z : Fin 11) (up : Bool) (limit : Nat)
    (special head : Bool) (V : PackedState) : Fin 8 → Nat :=
  let lim := evalExitLimitK k z limit
  let toC := toCount z
  let frC := fromCount z
  let den := 672 + extra special
  let active : Array (Part × Bool × Nat × LawBox) := Id.run do
    let mut out : Array (Part × Bool × Nat × LawBox) := Array.mkEmpty 14
    for ud in allArms do
      let P := revPack (a.price j z special head ud.1 ud.2) 16
      if P != 0 then
        out := out.push (ud.1, ud.2, P, evalSelectBoxK k z (evalBookK k z ud.1))
    return out
  let stepF := fun (f : Fin 8) =>
    if active.isEmpty then 0 else
      let blk8 := Raw.read a.blocks 8 (4 * z.val + f.val / 2)
      output (fun c =>
        active.foldl (fun acc entry =>
          let u := entry.1
          let d := entry.2.1
          let P := entry.2.2.1
          let o := entry.2.2.2
          acc + quickDot (layer o.T o.M o.d up lim blk8) (V (carry u) (flag f d)) c toC * P) 0)
        up den frC
  let s0 := stepF 0; let s1 := stepF 1; let s2 := stepF 2; let s3 := stepF 3
  let s4 := stepF 4; let s5 := stepF 5; let s6 := stepF 6; let s7 := stepF 7
  fun f =>
    match f.val with
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5 | 6 => s6 | _ => s7

private def evalUpdateK (k : Nat) (a : Raw) (j : Nat) (up : Bool) (limit : Nat) (z : Fin 11)
    (V : PackedState) : PackedState :=
  let start := (j + 1) / 4
  let falseFn :=
    if z.val == start then evalModeSteps k a j z up limit true true V
    else evalModeSteps k a j z up limit false false V
  if start < z.val then
    let trueFn := evalModeSteps k a j z up limit true false V
    fun b f => if b then trueFn f else falseFn f
  else
    fun b f => if b then 0 else falseFn f

private def evalBackK (k : Nat) (a : Raw) (j : Nat) (up : Bool) (limit : Nat) : Nat → PackedState
  | 0 => strictCanonical (a.ending up)
  | t + 1 => evalUpdateK k a j up limit (previous t) (evalBackK k a j up limit t)

private def evalQuoteWithPack (k : Nat) (wPack : Nat) (a : Raw) (j : Nat) (up : Bool) (limit : Nat) : Nat :=
  let V := evalBackK k a j up limit 11 false 0
  digit1280 (series 34 (2 ^ 1280) (digit1280 V) * wPack) 33

/-! ### 4. Top-level load bundle builder and `Load<q>Data` projections -/

def buildLoadBundle (q : Nat) (caps : List Nat) (cov : List Nat)
    (thresholds : List Nat) (packedChoices : List (List Nat)) : LoadBundle := Id.run do
  let colIdx : Array Nat := (cov.map fun c => thresholds.idxOf c).toArray
  let mut specs : Array PolySpec := Array.mkEmpty thresholds.length
  for ti in [:thresholds.length] do
    specs := specs.push (buildPolySpec q (thresholds.getD ti 0) (packedChoices.getD ti []))
  let allowFalse :=
    (Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame.allowances false).toArray
  let allowTrue :=
    (Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame.allowances true).toArray
  -- Pass 1: evaluate all 3 widths × 8 endpoints × nCases bands
  let mut bandsByK : Array (Array (Array BandRawOut)) := Array.mkEmpty 3
  let mut distinctR : Array Nat := #[]
  for k in [:3] do
    let u := 16 * (1 <<< k)
    let basics : Array (Nat × Nat) :=
      ((List.range 46).map (Uniform2752InteriorBandRates.basic u q)).toArray
    let minTr := 5 - k
    let nCases := minTr + 2 * (36 - minTr)
    let mut byE : Array (Array BandRawOut) := Array.mkEmpty 8
    for ei in [:8] do
      let e := endpointsArr.getD ei 33
      let mut byI : Array BandRawOut := Array.mkEmpty nCases
      for i in [:nCases] do
        let j := if i < minTr then i else minTr + (i - minTr) / 2
        let tr := decide (minTr ≤ i ∧ (i - minTr) % 2 == 1)
        let out := evalBand u basics (if tr then allowTrue else allowFalse) colIdx specs e j tr
        if !tr then
          let mut hasR := false
          for dr in distinctR do
            if dr == out.r then hasR := true
          if !hasR then
            distinctR := distinctR.push out.r
        byI := byI.push out
      byE := byE.push byI
    bandsByK := bandsByK.push byE
  -- Pass 2: compute sieve main & extra arrays for each distinct b=false rate r
  let sortedR := Uniform2752InteriorBandTariff.msort (fun a b => decide (a ≤ b)) 12 distinctR.toList
  let menuTab := menuTableOf caps allUnivMenus
  let mut rTable : Array (Nat × Array Nat × List (List (List Nat))) := Array.mkEmpty sortedR.length
  let mut rfFronts : Array (Nat × Nat × Nat) := Array.mkEmpty (3 * sortedR.length)
  for r in sortedR do
    let wArr := evalFinalArrQ q r caps
    let em := CheckFront.extraMatQ q r menuTab
    rTable := rTable.push (r, wArr, em)
    for fst in [:3] do
      let mut fw := 0
      for z in [:7] do
        let mut best := 0
        for h in [:8] do
          let tot := Fast.CheckFrontFast.mainSuffixArr wArr fst z h +
            CheckFront.extraSuffixAtQ em fst z h
          if tot > best then best := tot
        fw := fw + (best <<< (225 * z))
      rfFronts := rfFronts.push (r, fst, fw)
  let lookupSieveFront := fun (r fst : Nat) => Id.run do
    for entry in rfFronts do
      if entry.1 == r && entry.2.1 == fst then
        return entry.2.2
    return 0
  -- Pass 3: deduplicate front words in exact insertion order and record rf -> fidx
  let mut frontWords : Array Nat := #[]
  let mut rfPairs : Array (Nat × Nat × Nat) := #[]
  let mut fidxByK : Array (Array (Array Nat)) := Array.mkEmpty 3
  for k in [:3] do
    let firstK := 7 - k
    let minTr := 5 - k
    let nCases := minTr + 2 * (36 - minTr)
    let byE := bandsByK.getD k #[]
    let mut kFidx : Array (Array Nat) := Array.mkEmpty 8
    for ei in [:8] do
      let byI := byE.getD ei #[]
      let mut eFidx : Array Nat := Array.mkEmpty nCases
      for i in [:nCases] do
        let j := if i < minTr then i else minTr + (i - minTr) / 2
        let tr := decide (minTr ≤ i ∧ (i - minTr) % 2 == 1)
        let r := (byI.getD i ⟨0, 0, 0, 0, 0, 0⟩).r
        let fst := firstK - 1 - j
        let fw :=
          if tr then
            let x := ceildiv (r * (r - 1) * (r - 2) * SCALE) (B ^ 3)
            let f1 := if fst == 0 then x else 0
            let f2 := x * (2 - fst)
            (f1 <<< 225) + (f2 <<< 450)
          else
            lookupSieveFront r (min fst 2)
        let mut fidx := frontWords.size
        for idx in [:frontWords.size] do
          if frontWords.getD idx 0 == fw && fidx == frontWords.size then
            fidx := idx
        if fidx == frontWords.size then
          frontWords := frontWords.push fw
        if !tr then
          let rfFst := min fst 2
          let mut seen := false
          for p in rfPairs do
            if p.1 == r && p.2.1 == rfFst then seen := true
          if !seen then
            rfPairs := rfPairs.push (r, rfFst, fidx)
        eFidx := eFidx.push fidx
      kFidx := kFidx.push eFidx
    fidxByK := fidxByK.push kFidx
  -- Pass 4: sort unique (r, first) slots and compute greedy 220-bit slotSplits
  let sortedSlots := Uniform2752InteriorBandTariff.msort
    (fun a b => decide (4 * a.1 + a.2.1 ≤ 4 * b.1 + b.2.1)) 12 rfPairs.toList
  let laneMask := (1 <<< 225) - 1
  let mut slotSplits : Array (List (List (Nat × Nat))) := Array.mkEmpty sortedSlots.length
  for sl in sortedSlots do
    let r := sl.1
    let fst := sl.2.1
    let fw := frontWords.getD sl.2.2 0
    let mut wArr : Array Nat := #[]
    let mut em : List (List (List Nat)) := []
    for rt in rTable do
      if rt.1 == r then
        wArr := rt.2.1
        em := rt.2.2
    let mut perZ : Array (List (Nat × Nat)) := Array.mkEmpty 7
    for z in [:7] do
      let mut mArr : Array Nat := Array.mkEmpty 8
      let mut eArr : Array Nat := Array.mkEmpty 8
      for h in [:8] do
        mArr := mArr.push (Fast.CheckFrontFast.mainSuffixArr wArr fst z h)
        eArr := eArr.push (CheckFront.extraSuffixAtQ em fst z h)
      let target := (fw >>> (225 * z)) &&& laneMask
      perZ := perZ.push (greedySplitsAux mArr eArr target 8 (List.range 8))
    slotSplits := slotSplits.push perZ.toList
  -- Pass 5: assemble CellBundles and pack exact 64-bit earlyPack & middlePack
  let mut cellBundles : Array CellBundle := Array.mkEmpty 3
  for k in [:3] do
    let minTr := 5 - k
    let nEarly := 47 + k
    let nCases := 67 + k
    let shift := 56 + (4 + k) * q
    let shiftUnit := 1 <<< shift
    let wPack := revPack (fun c => Nat.choose q c * (16 * (1 <<< k) - 1) ^ (q - c)) 34
    let byE := bandsByK.getD k #[]
    let kFidx := fidxByK.getD k #[]
    let mut allPrices : Array (List Nat) := Array.mkEmpty 8
    let mut allEntries : Array (List (Nat × Nat × Nat × Nat)) := Array.mkEmpty 8
    let mut allWords : Array (List Nat) := Array.mkEmpty 8
    let mut earlyPack := 0
    let mut middlePack := 0
    for ei in [:8] do
      let e := endpointsArr.getD ei 33
      let prevE := if ei == 0 then 0 else endpointsArr.getD (ei - 1) 0
      let byI := byE.getD ei #[]
      let eFidx := kFidx.getD ei #[]
      let mut pRow := Array.replicate 72 0
      let mut wRow := Array.replicate 72 0
      let mut entRow : Array (Nat × Nat × Nat × Nat) := Array.mkEmpty nCases
      for i in [:nCases] do
        let j := if i < minTr then i else minTr + (i - minTr) / 2
        let tr := decide (minTr ≤ i ∧ (i - minTr) % 2 == 1)
        let bOut := byI.getD i ⟨0, 0, 0, 0, 0, 0⟩
        let fidx := eFidx.getD i 0
        let fw := frontWords.getD fidx 0
        let slot72 := 2 * j + tr.toNat
        pRow := pRow.set! slot72 bOut.datedWord
        wRow := wRow.set! slot72 bOut.donorWord
        entRow := entRow.push (bOut.blocksWord, bOut.pricesWord, bOut.guardsWord, fidx)
        let raw : Raw := ⟨bOut.blocksWord, bOut.pricesWord, bOut.guardsWord, fw⟩
        let qTrue := evalQuoteWithPack k wPack raw j true e
        let qFalse := if ei == 0 then 0 else evalQuoteWithPack k wPack raw j false prevE
        let diff := qTrue - qFalse
        let unit := (diff + shiftUnit - 1) >>> shift
        if i < nEarly then
          let earlyIdx := ei * nEarly + i
          earlyPack := earlyPack + (unit <<< (64 * earlyIdx))
        else
          let midIdx := ei * 20 + (i - nEarly)
          middlePack := middlePack + (unit <<< (64 * midIdx))
      allPrices := allPrices.push pRow.toList
      allEntries := allEntries.push entRow.toList
      allWords := allWords.push wRow.toList
    cellBundles := cellBundles.push
      (allPrices.toList, allEntries.toList, allWords.toList, earlyPack, middlePack)
  return (slotSplits.toList, frontWords.toList, cellBundles.toList)

def cellDataFrom (fronts : List Nat) (cells : List CellBundle) (k : Fin 3) : CellData :=
  let cb := cells.getD k.val ([], [], [], 0, 0)
  let minTr := 5 - k.val
  let datedRow := fun e j (b : Bool) =>
    (cb.1.getD (epIdx e) []).getD (2 * j + b.toNat) 0
  let rates := fun e j (b : Bool) =>
    let ei := min (epIdx e) 7
    let i := Codec.caseIdx minTr j b
    let x := (cb.2.1.getD ei []).getD i (0, 0, 0, 0)
    ⟨x.1, x.2.1, x.2.2.1, fronts.getD x.2.2.2 0⟩
  let donorRow := fun e j (b : Bool) =>
    (cb.2.2.1.getD (epIdx e) []).getD (2 * j + b.toNat) 0
  ⟨datedRow, rates, donorRow⟩

def earlyFrom (q : Nat) (cells : List CellBundle) (k : Fin 3) : List Retained.Compact.Item :=
  let cb := cells.getD k.val ([], [], [], 0, 0)
  let pack := cb.2.2.2.1
  let minTr := 5 - k.val
  let nEarly := 47 + k.val
  let shift := 56 + (4 + k.val) * q
  (List.range (8 * nEarly)).map fun i =>
    let r := i % nEarly
    let j := if r < minTr then r else minTr + (r - minTr) / 2
    let b := decide (minTr ≤ r ∧ (r - minTr) % 2 = 1)
    ⟨endpointsList.getD (i / nEarly) 0, j, b, ((pack >>> (64 * i)) % 2 ^ 64) <<< shift⟩

def middleFrom (q : Nat) (cells : List CellBundle) (k : Fin 3) : List Retained.Compact.Item :=
  let cb := cells.getD k.val ([], [], [], 0, 0)
  let pack := cb.2.2.2.2
  let shift := 56 + (4 + k.val) * q
  (List.range (8 * 20)).map fun i =>
    let r := i % 20
    let t := r + 52
    ⟨endpointsList.getD (i / 20) 0, t / 2, decide (t % 2 = 1),
      ((pack >>> (64 * i)) % 2 ^ 64) <<< shift⟩

theorem all_nil {p : Nat → Bool} : ([] : List Nat).all p = true := rfl
theorem all_cons {p : Nat → Bool} {a : Nat} {l : List Nat}
    (hl : l.all p = true) (ha : p a = true := by decide +kernel) : (a :: l).all p = true := by
  simp [ha, hl]
theorem all_c4 {p : Nat → Bool} {a b c d : Nat} {l : List Nat}
    (hl : l.all p = true)
    (ha : p a = true := by decide +kernel)
    (hb : p b = true := by decide +kernel)
    (hc : p c = true := by decide +kernel)
    (hd : p d = true := by decide +kernel) : (a :: b :: c :: d :: l).all p = true := by
  simp [ha, hb, hc, hd, hl]

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen
