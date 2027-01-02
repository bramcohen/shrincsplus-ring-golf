import Uniform2752FinalPProductRankBridge4

/-!
Statement and proofs; built by the lead before landing.

Port of part 5 of carbon-a1 `Uniform2752FinalPProductRanksV2` (lines 2379-3036):
tower indexing and `accumCorners_spec` (carbon §4d). Namespace `Uniform2754.ChainDetailed.Product.RankCert`, on the definitions of
`Uniform2752FinalPProductRankCertDefs`. Zero open inputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product.RankCert

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open scoped Classical BigOperators

private local instance kindFiniteV2 : Fintype Reentry.Paired.ChainHistory.Kind :=
  ⟨{.center, .one, .two, .fresh, .older, .free}, fun c => by cases c <;> simp⟩

/-! #### Tower Indexing, `accumCorners` Evaluation, and 8-Mask Send-Shifted Integral -/

theorem powTri_succ_right (c10 c01 c00 : ℤ) :
    ∀ (n : ℕ) (p : PolyAB),
      mulTri (powTri n c10 c01 c00 p) c10 c01 c00 = powTri (n + 1) c10 c01 c00 p
  | 0, _ => rfl
  | n + 1, p => powTri_succ_right c10 c01 c00 n (mulTri p c10 c01 c00)

theorem buildTotKTower_spec (c : ℤ × ℤ × ℤ) (cs : ℤ) (kLo : ℕ) :
    ∀ (rem kCur : ℕ) (poly : PolyAB),
      (buildTotKTower c cs kLo rem kCur poly).length = (kCur + rem + 1) - max kLo kCur ∧
      ∀ k, max kLo kCur ≤ k → k ≤ kCur + rem →
        (buildTotKTower c cs kLo rem kCur poly).getD (k - max kLo kCur) [] =
          scalePoly cs (powTri (k - kCur) c.1 c.2.1 c.2.2 poly)
  | 0, kCur, poly => by
      unfold buildTotKTower
      by_cases hlo : kLo ≤ kCur
      · rw [if_pos hlo, Nat.max_eq_right hlo]
        refine ⟨by simp <;> omega, fun k hk1 hk2 => ?_⟩
        have hk : k = kCur := by omega
        subst hk
        simp [powTri]
      · rw [if_neg hlo, Nat.max_eq_left (by omega)]
        refine ⟨by simp; omega, fun k hk1 hk2 => by omega⟩
  | rem + 1, kCur, poly => by
      unfold buildTotKTower
      obtain ⟨ih_len, ih_get⟩ :=
        buildTotKTower_spec c cs kLo rem (kCur + 1) (mulTri poly c.1 c.2.1 c.2.2)
      by_cases hlo : kLo ≤ kCur
      · rw [if_pos hlo, Nat.max_eq_right hlo]
        have hmax1 : max kLo (kCur + 1) = kCur + 1 := Nat.max_eq_right (by omega)
        rw [hmax1] at ih_len ih_get
        refine ⟨by simp [ih_len]; omega, fun k hk1 hk2 => ?_⟩
        by_cases hk0 : k = kCur
        · subst hk0; simp [powTri]
        · have hk_gt : kCur + 1 ≤ k := by omega
          have hidx : k - kCur = (k - (kCur + 1)) + 1 := by omega
          rw [hidx, List.getD_cons_succ, ih_get k hk_gt (by omega)]
          have hpow : powTri (k - (kCur + 1)) c.1 c.2.1 c.2.2 (mulTri poly c.1 c.2.1 c.2.2) =
              powTri ((k - (kCur + 1)) + 1) c.1 c.2.1 c.2.2 poly := rfl
          rw [hpow, ← hidx]
      · rw [if_neg hlo]
        have hle1 : kCur + 1 ≤ kLo := by omega
        have hmax0 : max kLo kCur = kLo := Nat.max_eq_left (by omega)
        have hmax1 : max kLo (kCur + 1) = kLo := Nat.max_eq_left hle1
        rw [hmax0]
        rw [hmax1] at ih_len ih_get
        refine ⟨by omega, fun k hk1 hk2 => ?_⟩
        rw [ih_get k hk1 (by omega)]
        have hsub : k - kCur = (k - (kCur + 1)) + 1 := by omega
        rw [hsub]
        try rfl

theorem buildShfMaskKTower_spec (c : ℤ × ℤ × ℤ) (sgn : ℤ) (targetM kLo : ℕ) :
    ∀ (rem kCur : ℕ) (poly : PolyAB),
      (buildShfMaskKTower c sgn targetM kLo rem kCur poly).length =
        (kCur + rem + 1) - max kLo kCur ∧
      ∀ k, max kLo kCur ≤ k → k ≤ kCur + rem →
        (buildShfMaskKTower c sgn targetM kLo rem kCur poly).getD (k - max kLo kCur) [] =
          (if k == 0 then []
           else filterActiveAB (k + targetM) sgn
             (powTri (k - kCur) c.1 c.2.1 c.2.2 poly))
  | 0, kCur, poly => by
      unfold buildShfMaskKTower
      by_cases hlo : kLo ≤ kCur
      · rw [if_pos hlo, Nat.max_eq_right hlo]
        refine ⟨by simp <;> omega, fun k hk1 hk2 => ?_⟩
        have hk : k = kCur := by omega
        subst hk
        simp [powTri]
      · rw [if_neg hlo, Nat.max_eq_left (by omega)]
        refine ⟨by simp; omega, fun k hk1 hk2 => by omega⟩
  | rem + 1, kCur, poly => by
      unfold buildShfMaskKTower
      obtain ⟨ih_len, ih_get⟩ :=
        buildShfMaskKTower_spec c sgn targetM kLo rem (kCur + 1)
          (mulTri poly c.1 c.2.1 c.2.2)
      by_cases hlo : kLo ≤ kCur
      · rw [if_pos hlo, Nat.max_eq_right hlo]
        have hmax1 : max kLo (kCur + 1) = kCur + 1 := Nat.max_eq_right (by omega)
        rw [hmax1] at ih_len ih_get
        refine ⟨by simp [ih_len]; omega, fun k hk1 hk2 => ?_⟩
        by_cases hk0 : k = kCur
        · subst hk0; simp [powTri]
        · have hk_gt : kCur + 1 ≤ k := by omega
          have hidx : k - kCur = (k - (kCur + 1)) + 1 := by omega
          rw [hidx, List.getD_cons_succ, ih_get k hk_gt (by omega)]
          have hpow : powTri (k - (kCur + 1)) c.1 c.2.1 c.2.2 (mulTri poly c.1 c.2.1 c.2.2) =
              powTri ((k - (kCur + 1)) + 1) c.1 c.2.1 c.2.2 poly := rfl
          rw [hpow, ← hidx]
      · rw [if_neg hlo]
        have hle1 : kCur + 1 ≤ kLo := by omega
        have hmax0 : max kLo kCur = kLo := Nat.max_eq_left (by omega)
        have hmax1 : max kLo (kCur + 1) = kLo := Nat.max_eq_left hle1
        rw [hmax0]
        rw [hmax1] at ih_len ih_get
        refine ⟨by omega, fun k hk1 hk2 => ?_⟩
        rw [ih_get k hk1 (by omega)]
        have hsub : k - kCur = (k - (kCur + 1)) + 1 := by omega
        rw [hsub]
        try rfl

def HasShape (nB len : ℕ) (bases : List (List PolyAB)) : Prop :=
  bases.length = nB ∧ ∀ tw ∈ bases, tw.length = len

theorem addList_eq_len_getD {α : Type} (op : α → α → α) (dflt : α) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      (addList op l1 l2).length = l1.length ∧
      ∀ i < l1.length, (addList op l1 l2).getD i dflt = op (l1.getD i dflt) (l2.getD i dflt)
  | [], [], _ => ⟨rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      have hlen : as.length = bs.length := Nat.succ.inj h
      obtain ⟨ih_len, ih_get⟩ := addList_eq_len_getD op dflt as bs hlen
      refine ⟨by simp [addList, ih_len], fun i hi => ?_⟩
      cases i with
      | zero => rfl
      | succ i => exact ih_get i (Nat.lt_of_succ_lt_succ hi)

theorem getD_out_of_bounds {α : Type} :
    ∀ (xs : List α) {i : ℕ} (dflt : α), xs.length ≤ i → xs.getD i dflt = dflt
  | [], _, _, _ => rfl
  | _ :: xs, i + 1, dflt, h => getD_out_of_bounds xs dflt (Nat.le_of_succ_le_succ h)
  | _ :: _, 0, _, h => by simp at h

theorem addBasisTowers_spec {nB len : ℕ} {A B : List (List PolyAB)}
    (hA : HasShape nB len A) (hB : HasShape nB len B) :
    HasShape nB len (addBasisTowers A B) ∧
      ∀ bIdx kIdx, kIdx < len →
        getBasisPoly (addBasisTowers A B) bIdx kIdx =
          mergeAddPoly (getBasisPoly A bIdx kIdx) (getBasisPoly B bIdx kIdx) := by
  have hlenAB : A.length = B.length := hA.1.trans hB.1.symm
  obtain ⟨hlen_out, hget_out⟩ := addList_eq_len_getD addTower [] A B hlenAB
  have hABdef : addList addTower A B = addBasisTowers A B := rfl
  rw [hABdef] at hlen_out hget_out
  have htw_len : ∀ tw ∈ addBasisTowers A B, tw.length = len := by
    intro tw htw
    rw [List.mem_iff_getElem] at htw
    obtain ⟨i, hi, rfl⟩ := htw
    have hiA : i < A.length := by rw [← hlen_out]; exact hi
    have hget_eq : (addBasisTowers A B)[i] = (addBasisTowers A B).getD i [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hget_eq, hget_out i hiA]
    have hAi_mem : A.getD i [] ∈ A := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiA]
      exact List.getElem_mem hiA
    have hiB : i < B.length := hlenAB ▸ hiA
    have hBi_mem : B.getD i [] ∈ B := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiB]
      exact List.getElem_mem hiB
    have hAl := hA.2 _ hAi_mem
    have hBl := hB.2 _ hBi_mem
    exact (addList_eq_len_getD mergeAddPoly [] _ _ (hAl.trans hBl.symm)).1.trans hAl
  refine ⟨⟨hlen_out.trans hA.1, htw_len⟩, fun bIdx kIdx hk => ?_⟩
  by_cases hb : bIdx < nB
  · have hbA : bIdx < A.length := hA.1 ▸ hb
    have hbB : bIdx < B.length := hB.1 ▸ hb
    unfold getBasisPoly
    rw [hget_out bIdx hbA]
    have hAi_mem : A.getD bIdx [] ∈ A := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbA]
      exact List.getElem_mem hbA
    have hBi_mem : B.getD bIdx [] ∈ B := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbB]
      exact List.getElem_mem hbB
    have hAl := hA.2 _ hAi_mem
    have hBl := hB.2 _ hBi_mem
    exact (addList_eq_len_getD mergeAddPoly [] _ _ (hAl.trans hBl.symm)).2 kIdx (hAl ▸ hk)
  · unfold getBasisPoly
    rw [getD_out_of_bounds (addBasisTowers A B) [] (by rw [hlen_out, hA.1]; omega),
      getD_out_of_bounds A [] (by rw [hA.1]; omega),
      getD_out_of_bounds B [] (by rw [hB.1]; omega)]
    try rfl

theorem initBases_spec (nB len : ℕ) :
    HasShape nB len (List.replicate nB (List.replicate len ([] : PolyAB))) ∧
      (∀ bIdx kIdx,
        getBasisPoly (List.replicate nB (List.replicate len ([] : PolyAB))) bIdx kIdx = []) := by
  refine ⟨⟨List.length_replicate .., fun tw htw => ?_⟩, fun bIdx kIdx => ?_⟩
  · rw [List.eq_of_mem_replicate htw, List.length_replicate]
  · unfold getBasisPoly
    by_cases hb : bIdx < nB
    · rw [replicate_eq_map_range _ nB, map_range_getD _ nB [] hb]
      by_cases hk : kIdx < len
      · rw [replicate_eq_map_range _ len, map_range_getD _ len [] hk]
      · exact getD_out_of_bounds _ [] (by rw [List.length_replicate]; omega)
    · rw [getD_out_of_bounds (List.replicate nB (List.replicate len ([] : PolyAB))) []
        (by rw [List.length_replicate]; omega)]
      try rfl

theorem buildBases_spec (useMarked : Bool) (targetM : ℕ) (hm1 : useMarked = true → 1 ≤ targetM)
    (f : ℤ × ℤ × ℤ)
    (sl : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :
    let nB := if useMarked then 5 else 1
    (buildBases useMarked targetM f sl).length = nB ∧
      (∀ bIdx, targetM ≤ 15 →
        PolyDeg targetM ((buildBases useMarked targetM f sl).getD bIdx [])) ∧
      (buildBases useMarked targetM f sl).getD 0 [] =
        powTri targetM f.1 f.2.1 f.2.2 [(0, 1)] ∧
      (useMarked = true →
        let ent := powTri (targetM - 1) f.1 f.2.1 f.2.2 [(0, 1)]
        (buildBases useMarked targetM f sl).getD 1 [] = mulTri ent sl.1.1 sl.1.2.1 sl.1.2.2 ∧
        (buildBases useMarked targetM f sl).getD 2 [] = mulTri ent sl.2.1.1 sl.2.1.2.1 sl.2.1.2.2 ∧
        (buildBases useMarked targetM f sl).getD 3 [] = mulTri ent sl.2.2.1.1 sl.2.2.1.2.1 sl.2.2.1.2.2 ∧
        (buildBases useMarked targetM f sl).getD 4 [] = mulTri ent sl.2.2.2.1 sl.2.2.2.2.1 sl.2.2.2.2.2) := by
  intro nB
  cases useMarked
  · unfold buildBases
    refine ⟨rfl, fun bIdx hm15 => ?_, rfl, fun h => by cases h⟩
    cases bIdx with
    | zero =>
        simpa using polyDeg_powTri targetM 0 (by omega) polyDeg_unit f.1 f.2.1 f.2.2
    | succ bIdx => exact polyDeg_nil targetM
  · have hm : 1 ≤ targetM := hm1 rfl
    unfold buildBases
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    have h0_eq :
        mulTri (powTri (targetM - 1) f.1 f.2.1 f.2.2 [(0, 1)]) f.1 f.2.1 f.2.2 =
          powTri targetM f.1 f.2.1 f.2.2 [(0, 1)] := by
      rw [powTri_succ_right, show targetM - 1 + 1 = targetM by omega]
    refine ⟨rfl, fun bIdx hm15 => ?_, h0_eq, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    have hent : PolyDeg (targetM - 1) (powTri (targetM - 1) f.1 f.2.1 f.2.2 [(0, 1)]) := by
      simpa using polyDeg_powTri (targetM - 1) 0 (by omega) polyDeg_unit f.1 f.2.1 f.2.2
    have hmul : ∀ a b c, PolyDeg targetM
        (mulTri (powTri (targetM - 1) f.1 f.2.1 f.2.2 [(0, 1)]) a b c) := by
      intro a b c
      have h1 := polyDeg_mulTri (by omega) hent a b c
      rwa [show targetM - 1 + 1 = targetM by omega] at h1
    match bIdx with
    | 0 => exact hmul _ _ _
    | 1 => exact hmul _ _ _
    | 2 => exact hmul _ _ _
    | 3 => exact hmul _ _ _
    | 4 => exact hmul _ _ _
    | _ + 5 => exact polyDeg_nil targetM

/-- Exact evaluation and `PolyDeg` invariant of `accumCorners sh targetM kLo kHi` at `k ∈ kLo..kHi`. -/
theorem accumCorners_spec (sh targetM kLo kHi : ℕ)
    {k : ℕ} (hklo : kLo ≤ k) (hkhi : k ≤ kHi) (hkm : k + targetM ≤ 8) :
    let (totBases, shfBases) := accumCorners sh targetM kLo kHi
    let N := shapeRadix sh
    let st := shapeStart sh
    let cap := shapeCap sh
    let T := cap + 1
    let L := cap + 2
    let ct := buildCum4 cap (peelWords (shapeWord sh) N)
    let useMarked : Bool := decide (4 ≤ sh) && decide (1 ≤ targetM)
    let masks : List ℕ := if sh == 0 || targetM == 0 then [0] else [0, 2, 4, 6, 8, 10, 12, 14]
    let kIdx := k - kLo
    (∀ bIdx, PolyDeg (k + targetM) (getBasisPoly totBases bIdx kIdx) ∧
             PolyDeg (k + targetM) (getBasisPoly shfBases bIdx kIdx)) ∧
    (∀ bIdx ab,
      evalPolyAB (getBasisPoly totBases bIdx kIdx) ab =
        ∑ x0 ∈ Finset.range L, ∑ x1 ∈ Finset.range L,
          ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range L,
            let pt := mkCornerAt ct T x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3)
            let (c1, f1, sl1) := slotPolysCorner N st pt 0 1
            let p0 := (buildBases useMarked targetM f1 sl1).getD bIdx []
            pt.cs * evalPolyAB (powTri k c1.1 c1.2.1 c1.2.2 p0) ab) ∧
    (∀ bIdx ab, 0 < k → (ab >>> 4) + (ab &&& 15) < k + targetM →
      evalPolyAB (getBasisPoly shfBases bIdx kIdx) ab =
        ∑ x0 ∈ Finset.range L, ∑ x1 ∈ Finset.range L,
          ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range L,
            let pt := mkCornerAt ct T x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3)
            pt.cf *
              (masks.map fun mask =>
                let (cU, fU, slU) := slotPolysCorner N st pt mask uBase
                let p0 := (buildBases useMarked targetM fU slU).getD bIdx []
                maskSign mask * evalPolyAB (powTri k cU.1 cU.2.1 cU.2.2 p0) ab).sum) := by
  let N := shapeRadix sh
  let st := shapeStart sh
  let useMarked : Bool := decide (4 ≤ sh) && decide (1 ≤ targetM)
  let masks : List ℕ := if sh == 0 || targetM == 0 then [0] else [0, 2, 4, 6, 8, 10, 12, 14]
  let len := kHi + 1 - kLo
  let nB := if useMarked then 5 else 1
  let kIdx := k - kLo
  have hkIdx_lt : kIdx < len := by dsimp only [kIdx, len]; omega
  have hm1 : useMarked = true → 1 ≤ targetM := fun h =>
    of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have hm15 : targetM ≤ 15 := by omega
  let initB := List.replicate nB (List.replicate len ([] : PolyAB))
  obtain ⟨hinit_sh, hinit_get⟩ := initBases_spec nB len
  let stepPt (acc : List (List PolyAB) × List (List PolyAB)) (pt : Corner) :
      List (List PolyAB) × List (List PolyAB) :=
    let tot' :=
      if pt.cs == 0 then acc.1
      else
        let (c1, f1, sl1) := slotPolysCorner N st pt 0 1
        let bs1 := buildBases useMarked targetM f1 sl1
        let tw1 := bs1.map fun p0 => buildTotKTower c1 pt.cs kLo kHi 0 p0
        addBasisTowers acc.1 tw1
    let shf' :=
      if pt.cf == 0 || kHi == 0 then acc.2
      else
        let ptMasks := masks.foldl (fun mAcc mask =>
          let sgn := maskSign mask
          let (cU, fU, slU) := slotPolysCorner N st pt mask uBase
          let bsU := buildBases useMarked targetM fU slU
          let twU := bsU.map fun p0 => buildShfMaskKTower cU sgn targetM kLo kHi 0 p0
          addBasisTowers mAcc twU) initB
        let scaled := ptMasks.map fun tw => tw.map (scalePoly pt.cf)
        addBasisTowers acc.2 scaled
    (tot', shf')
  have hacc_eq : accumCorners sh targetM kLo kHi = (buildCorners sh).foldl stepPt (initB, initB) :=
    rfl
  have htw1_spec : ∀ pt : Corner,
      let (c1, f1, sl1) := slotPolysCorner N st pt 0 1
      let bs1 := buildBases useMarked targetM f1 sl1
      let tw1 := bs1.map fun p0 => buildTotKTower c1 pt.cs kLo kHi 0 p0
      HasShape nB len tw1 ∧
      ∀ bIdx, PolyDeg (k + targetM) (getBasisPoly tw1 bIdx kIdx) ∧
        evalPolyAB (getBasisPoly tw1 bIdx kIdx) =
          fun ab => pt.cs * evalPolyAB (powTri k c1.1 c1.2.1 c1.2.2 (bs1.getD bIdx [])) ab := by
    intro pt
    let res := slotPolysCorner N st pt 0 1
    let c1 := res.1; let f1 := res.2.1; let sl1 := res.2.2
    let bs1 := buildBases useMarked targetM f1 sl1
    let tw1 := bs1.map fun p0 => buildTotKTower c1 pt.cs kLo kHi 0 p0
    show HasShape nB len tw1 ∧
      ∀ bIdx, PolyDeg (k + targetM) (getBasisPoly tw1 bIdx kIdx) ∧
        evalPolyAB (getBasisPoly tw1 bIdx kIdx) =
          fun ab => pt.cs * evalPolyAB (powTri k c1.1 c1.2.1 c1.2.2 (bs1.getD bIdx [])) ab
    obtain ⟨hbs_len, hbs_deg, _, _⟩ := buildBases_spec useMarked targetM hm1 f1 sl1
    have hsh1 : HasShape nB len tw1 := by
      refine ⟨by rw [List.length_map]; exact hbs_len, fun tw htw => ?_⟩
      obtain ⟨p0, _, rfl⟩ := List.mem_map.mp htw
      have hl := (buildTotKTower_spec c1 pt.cs kLo kHi 0 p0).1
      rw [Nat.zero_add, Nat.max_eq_left (Nat.zero_le kLo)] at hl
      exact hl
    refine ⟨hsh1, fun bIdx => ?_⟩
    by_cases hb : bIdx < nB
    · have hb_bs : bIdx < bs1.length := hbs_len ▸ hb
      have hget_tw : tw1.getD bIdx [] =
          buildTotKTower c1 pt.cs kLo kHi 0 (bs1.getD bIdx []) := by
        dsimp only [tw1]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hb_bs, Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_bs, Option.getD_some]
      have hget_k : getBasisPoly tw1 bIdx kIdx =
          scalePoly pt.cs (powTri k c1.1 c1.2.1 c1.2.2 (bs1.getD bIdx [])) := by
        unfold getBasisPoly
        rw [hget_tw]
        have hg := (buildTotKTower_spec c1 pt.cs kLo kHi 0 (bs1.getD bIdx [])).2 k
          (by rw [Nat.max_eq_left (Nat.zero_le kLo)]; exact hklo)
          (by rw [Nat.zero_add]; exact hkhi)
        simpa only [Nat.max_eq_left (Nat.zero_le kLo), Nat.sub_zero] using hg
      rw [hget_k]
      refine ⟨polyDeg_scalePoly pt.cs ?_, funext fun ab => evalPolyAB_scalePoly _ _ ab⟩
      have hd := polyDeg_powTri k targetM (by omega) (hbs_deg bIdx hm15) c1.1 c1.2.1 c1.2.2
      rwa [Nat.add_comm] at hd
    · have hget0 : getBasisPoly tw1 bIdx kIdx = [] := by
        unfold getBasisPoly
        rw [getD_out_of_bounds tw1 [] (by rw [hsh1.1]; omega)]
        try rfl
      have hbs0 : bs1.getD bIdx [] = [] :=
        getD_out_of_bounds bs1 [] (by rw [hbs_len]; omega)
      have hpow0 : ∀ n, powTri n c1.1 c1.2.1 c1.2.2 [] = [] := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn =>
            have hmul0 : mulTri [] c1.1 c1.2.1 c1.2.2 = [] := by
              unfold mulTri scalePoly shiftScalePoly mergeAddPoly mergeAddFuel
              split_ifs <;> rfl
            unfold powTri
            rw [hmul0]
            exact ihn
      rw [hget0, hbs0]
      refine ⟨polyDeg_nil _, funext fun ab => ?_⟩
      rw [hpow0 k, evalPolyAB_nil, mul_zero]
  have htwU_mask_spec : ∀ (pt : Corner) (mask : ℕ),
      let sgn := maskSign mask
      let (cU, fU, slU) := slotPolysCorner N st pt mask uBase
      let bsU := buildBases useMarked targetM fU slU
      let twU := bsU.map fun p0 => buildShfMaskKTower cU sgn targetM kLo kHi 0 p0
      HasShape nB len twU ∧
      ∀ bIdx, PolyDeg (k + targetM) (getBasisPoly twU bIdx kIdx) ∧
        (∀ ab, 0 < k → (ab >>> 4) + (ab &&& 15) < k + targetM →
          evalPolyAB (getBasisPoly twU bIdx kIdx) ab =
            sgn * evalPolyAB (powTri k cU.1 cU.2.1 cU.2.2 (bsU.getD bIdx [])) ab) := by
    intro pt mask
    let sgn := maskSign mask
    let res := slotPolysCorner N st pt mask uBase
    let cU := res.1; let fU := res.2.1; let slU := res.2.2
    let bsU := buildBases useMarked targetM fU slU
    let twU := bsU.map fun p0 => buildShfMaskKTower cU sgn targetM kLo kHi 0 p0
    show HasShape nB len twU ∧
      ∀ bIdx, PolyDeg (k + targetM) (getBasisPoly twU bIdx kIdx) ∧
        (∀ ab, 0 < k → (ab >>> 4) + (ab &&& 15) < k + targetM →
          evalPolyAB (getBasisPoly twU bIdx kIdx) ab =
            sgn * evalPolyAB (powTri k cU.1 cU.2.1 cU.2.2 (bsU.getD bIdx [])) ab)
    obtain ⟨hbs_len, hbs_deg, _, _⟩ := buildBases_spec useMarked targetM hm1 fU slU
    have hshU : HasShape nB len twU := by
      refine ⟨by rw [List.length_map]; exact hbs_len, fun tw htw => ?_⟩
      obtain ⟨p0, _, rfl⟩ := List.mem_map.mp htw
      have hl := (buildShfMaskKTower_spec cU sgn targetM kLo kHi 0 p0).1
      rw [Nat.zero_add, Nat.max_eq_left (Nat.zero_le kLo)] at hl
      exact hl
    refine ⟨hshU, fun bIdx => ?_⟩
    by_cases hb : bIdx < nB
    · have hb_bs : bIdx < bsU.length := hbs_len ▸ hb
      have hget_tw : twU.getD bIdx [] =
          buildShfMaskKTower cU sgn targetM kLo kHi 0 (bsU.getD bIdx []) := by
        dsimp only [twU]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hb_bs, Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_bs, Option.getD_some]
      have hget_k : getBasisPoly twU bIdx kIdx =
          (if k == 0 then []
           else filterActiveAB (k + targetM) sgn
             (powTri k cU.1 cU.2.1 cU.2.2 (bsU.getD bIdx []))) := by
        unfold getBasisPoly
        rw [hget_tw]
        have hg := (buildShfMaskKTower_spec cU sgn targetM kLo kHi 0 (bsU.getD bIdx [])).2 k
          (by rw [Nat.max_eq_left (Nat.zero_le kLo)]; exact hklo)
          (by rw [Nat.zero_add]; exact hkhi)
        simpa only [Nat.max_eq_left (Nat.zero_le kLo), Nat.sub_zero] using hg
      rw [hget_k]
      have hpow_deg : PolyDeg (k + targetM)
          (powTri k cU.1 cU.2.1 cU.2.2 (bsU.getD bIdx [])) := by
        have hd := polyDeg_powTri k targetM (by omega) (hbs_deg bIdx hm15) cU.1 cU.2.1 cU.2.2
        rwa [Nat.add_comm] at hd
      refine ⟨by split_ifs; exact polyDeg_nil _; exact polyDeg_filterActiveAB _ _ hpow_deg,
        fun ab hk0 hab_lt => ?_⟩
      have hk_ne : (k == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      rw [if_neg (by simpa [hk_ne]), evalPolyAB_filterActiveAB, if_pos hab_lt]
    · have hget0 : getBasisPoly twU bIdx kIdx = [] := by
        unfold getBasisPoly
        rw [getD_out_of_bounds twU [] (by rw [hshU.1]; omega)]
        try rfl
      have hbs0 : bsU.getD bIdx [] = [] :=
        getD_out_of_bounds bsU [] (by rw [hbs_len]; omega)
      have hpow0 : ∀ n, powTri n cU.1 cU.2.1 cU.2.2 [] = [] := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn =>
            have hmul0 : mulTri [] cU.1 cU.2.1 cU.2.2 = [] := by
              unfold mulTri scalePoly shiftScalePoly mergeAddPoly mergeAddFuel
              split_ifs <;> rfl
            unfold powTri; rw [hmul0]; exact ihn
      rw [hget0, hbs0]
      refine ⟨polyDeg_nil _, fun ab _ _ => ?_⟩
      rw [hpow0 k, evalPolyAB_nil, mul_zero]
  have hptMasks_spec : ∀ (pt : Corner) (ms : List ℕ) (mAcc : List (List PolyAB)),
      HasShape nB len mAcc →
      (∀ bIdx, PolyDeg (k + targetM) (getBasisPoly mAcc bIdx kIdx)) →
      let out := ms.foldl (fun a mask =>
        let sgn := maskSign mask
        let (cU, fU, slU) := slotPolysCorner N st pt mask uBase
        let bsU := buildBases useMarked targetM fU slU
        let twU := bsU.map fun p0 => buildShfMaskKTower cU sgn targetM kLo kHi 0 p0
        addBasisTowers a twU) mAcc
      HasShape nB len out ∧
      (∀ bIdx, PolyDeg (k + targetM) (getBasisPoly out bIdx kIdx)) ∧
      (∀ bIdx ab, 0 < k → (ab >>> 4) + (ab &&& 15) < k + targetM →
        evalPolyAB (getBasisPoly out bIdx kIdx) ab =
          evalPolyAB (getBasisPoly mAcc bIdx kIdx) ab +
          (ms.map fun mask =>
            let (cU, fU, slU) := slotPolysCorner N st pt mask uBase
            let p0 := (buildBases useMarked targetM fU slU).getD bIdx []
            maskSign mask * evalPolyAB (powTri k cU.1 cU.2.1 cU.2.2 p0) ab).sum) := by
    intro pt ms
    induction ms with
    | nil =>
        intro mAcc hsh hdeg
        exact ⟨hsh, hdeg, fun _ _ _ _ => by simp⟩
    | cons mask rest ih =>
        intro mAcc hsh hdeg
        let res := slotPolysCorner N st pt mask uBase
        let bsU := buildBases useMarked targetM res.2.1 res.2.2
        let twU := bsU.map fun p0 =>
          buildShfMaskKTower res.1 (maskSign mask) targetM kLo kHi 0 p0
        obtain ⟨hshM, hM⟩ : HasShape nB len twU ∧
            ∀ bIdx, PolyDeg (k + targetM) (getBasisPoly twU bIdx kIdx) ∧
              (∀ ab, 0 < k → (ab >>> 4) + (ab &&& 15) < k + targetM →
                evalPolyAB (getBasisPoly twU bIdx kIdx) ab =
                  maskSign mask *
                    evalPolyAB (powTri k res.1.1 res.1.2.1 res.1.2.2 (bsU.getD bIdx [])) ab) :=
          htwU_mask_spec pt mask
        obtain ⟨hsh_add, hget_add⟩ := addBasisTowers_spec hsh hshM
        have hdeg_add : ∀ bIdx,
            PolyDeg (k + targetM) (getBasisPoly (addBasisTowers mAcc twU) bIdx kIdx) := by
          intro bIdx
          rw [hget_add bIdx kIdx hkIdx_lt]
          exact polyDeg_mergeAddPoly (hdeg bIdx) (hM bIdx).1
        obtain ⟨hsh_f, hdeg_f, hev_f⟩ := ih _ hsh_add hdeg_add
        refine ⟨hsh_f, hdeg_f, fun bIdx ab hk0 hab_lt => ?_⟩
        rw [List.foldl_cons, hev_f bIdx ab hk0 hab_lt, hget_add bIdx kIdx hkIdx_lt,
          evalPolyAB_mergeAddPoly, (hM bIdx).2 ab hk0 hab_lt, List.map_cons, List.sum_cons]
        try ring
  have hscaled_spec : ∀ (cf : ℤ) (M : List (List PolyAB)),
      HasShape nB len M →
      (∀ bIdx, PolyDeg (k + targetM) (getBasisPoly M bIdx kIdx)) →
      let sc := M.map fun tw => tw.map (scalePoly cf)
      HasShape nB len sc ∧
      (∀ bIdx, PolyDeg (k + targetM) (getBasisPoly sc bIdx kIdx) ∧
        ∀ ab, evalPolyAB (getBasisPoly sc bIdx kIdx) ab =
          cf * evalPolyAB (getBasisPoly M bIdx kIdx) ab) := by
    intro cf M hshM hdegM
    let sc := M.map fun tw => tw.map (scalePoly cf)
    have hsh_sc : HasShape nB len sc := by
      refine ⟨by rw [List.length_map]; exact hshM.1, fun tw htw => ?_⟩
      obtain ⟨tw0, htw0, rfl⟩ := List.mem_map.mp htw
      rw [List.length_map]
      exact hshM.2 tw0 htw0
    refine ⟨hsh_sc, fun bIdx => ?_⟩
    by_cases hb : bIdx < nB
    · have hbM : bIdx < M.length := hshM.1 ▸ hb
      have htw_mem : M[bIdx] ∈ M := List.getElem_mem hbM
      have hkM : kIdx < M[bIdx].length := (hshM.2 _ htw_mem) ▸ hkIdx_lt
      have hget_sc : getBasisPoly sc bIdx kIdx = scalePoly cf (getBasisPoly M bIdx kIdx) := by
        unfold getBasisPoly
        dsimp only [sc]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hbM, Option.map_some, Option.getD_some,
          List.getElem?_eq_getElem hkM]
        try simp [hbM, hkM]
      rw [hget_sc]
      exact ⟨polyDeg_scalePoly cf (hdegM bIdx), fun ab => evalPolyAB_scalePoly cf _ ab⟩
    · have h0_sc : getBasisPoly sc bIdx kIdx = [] := by
        unfold getBasisPoly
        rw [getD_out_of_bounds sc [] (by rw [hsh_sc.1]; omega)]
        try rfl
      have h0_M : getBasisPoly M bIdx kIdx = [] := by
        unfold getBasisPoly
        rw [getD_out_of_bounds M [] (by rw [hshM.1]; omega)]
        try rfl
      rw [h0_sc, h0_M]
      exact ⟨polyDeg_nil _, fun _ => by simp [evalPolyAB_nil]⟩
  have hstep_inv : ∀ (acc : List (List PolyAB) × List (List PolyAB)) (pt : Corner),
      HasShape nB len acc.1 → HasShape nB len acc.2 →
      (∀ bIdx, PolyDeg (k + targetM) (getBasisPoly acc.1 bIdx kIdx) ∧
               PolyDeg (k + targetM) (getBasisPoly acc.2 bIdx kIdx)) →
      HasShape nB len (stepPt acc pt).1 ∧
      HasShape nB len (stepPt acc pt).2 ∧
      (∀ bIdx, PolyDeg (k + targetM) (getBasisPoly (stepPt acc pt).1 bIdx kIdx) ∧
               PolyDeg (k + targetM) (getBasisPoly (stepPt acc pt).2 bIdx kIdx)) ∧
      (∀ bIdx ab,
        evalPolyAB (getBasisPoly (stepPt acc pt).1 bIdx kIdx) ab =
          evalPolyAB (getBasisPoly acc.1 bIdx kIdx) ab +
            let (c1, f1, sl1) := slotPolysCorner N st pt 0 1
            let p0 := (buildBases useMarked targetM f1 sl1).getD bIdx []
            pt.cs * evalPolyAB (powTri k c1.1 c1.2.1 c1.2.2 p0) ab) ∧
      (∀ bIdx ab, 0 < k → (ab >>> 4) + (ab &&& 15) < k + targetM →
        evalPolyAB (getBasisPoly (stepPt acc pt).2 bIdx kIdx) ab =
          evalPolyAB (getBasisPoly acc.2 bIdx kIdx) ab +
            pt.cf *
              (masks.map fun mask =>
                let (cU, fU, slU) := slotPolysCorner N st pt mask uBase
                let p0 := (buildBases useMarked targetM fU slU).getD bIdx []
                maskSign mask * evalPolyAB (powTri k cU.1 cU.2.1 cU.2.2 p0) ab).sum) := by
    intro acc pt hsh1 hsh2 hdeg
    dsimp only [stepPt]
    obtain ⟨htw1_sh, htw1_b⟩ := htw1_spec pt
    obtain ⟨hpm_sh, hpm_deg, hpm_ev⟩ :=
      hptMasks_spec pt masks initB hinit_sh (fun bIdx => by rw [hinit_get]; exact polyDeg_nil _)
    obtain ⟨hsc_sh, hsc_b⟩ := hscaled_spec pt.cf _ hpm_sh hpm_deg
    have h1_gen : ∀ tw1 : List (List PolyAB), HasShape nB len tw1 →
        (∀ bIdx, PolyDeg (k + targetM) (getBasisPoly tw1 bIdx kIdx) ∧
          evalPolyAB (getBasisPoly tw1 bIdx kIdx) = fun ab => pt.cs *
            evalPolyAB (powTri k (slotPolysCorner N st pt 0 1).1.1 (slotPolysCorner N st pt 0 1).1.2.1
              (slotPolysCorner N st pt 0 1).1.2.2
              ((buildBases useMarked targetM (slotPolysCorner N st pt 0 1).2.1
                (slotPolysCorner N st pt 0 1).2.2).getD bIdx [])) ab) →
        HasShape nB len (if pt.cs == 0 then acc.1 else addBasisTowers acc.1 tw1) ∧
        (∀ bIdx, PolyDeg (k + targetM)
          (getBasisPoly (if pt.cs == 0 then acc.1 else addBasisTowers acc.1 tw1) bIdx kIdx)) ∧
        (∀ bIdx ab,
          evalPolyAB (getBasisPoly (if pt.cs == 0 then acc.1 else addBasisTowers acc.1 tw1) bIdx kIdx) ab =
            evalPolyAB (getBasisPoly acc.1 bIdx kIdx) ab +
              let (c1, f1, sl1) := slotPolysCorner N st pt 0 1
              let p0 := (buildBases useMarked targetM f1 sl1).getD bIdx []
              pt.cs * evalPolyAB (powTri k c1.1 c1.2.1 c1.2.2 p0) ab) := by
      intro tw1 htw1_sh htw1_b
      by_cases hcs0 : (pt.cs == 0) = true
      · rw [if_pos hcs0]
        refine ⟨hsh1, fun bIdx => (hdeg bIdx).1, fun bIdx ab => ?_⟩
        rw [beq_iff_eq.mp hcs0]; simp
      · rw [if_neg hcs0]
        obtain ⟨hadd_sh, hadd_get⟩ := addBasisTowers_spec hsh1 htw1_sh
        refine ⟨hadd_sh, fun bIdx => ?_, fun bIdx ab => ?_⟩
        · rw [hadd_get bIdx kIdx hkIdx_lt]
          exact polyDeg_mergeAddPoly (hdeg bIdx).1 (htw1_b bIdx).1
        · rw [hadd_get bIdx kIdx hkIdx_lt, evalPolyAB_mergeAddPoly,
            congrFun (htw1_b bIdx).2 ab]
          try rfl
    have h1_part := h1_gen _ htw1_sh htw1_b
    have h2_gen : ∀ sc : List (List PolyAB), HasShape nB len sc →
        (∀ bIdx, PolyDeg (k + targetM) (getBasisPoly sc bIdx kIdx) ∧
          ∀ ab, 0 < k → (ab >>> 4) + (ab &&& 15) < k + targetM →
            evalPolyAB (getBasisPoly sc bIdx kIdx) ab =
              pt.cf *
                (masks.map fun mask =>
                  let (cU, fU, slU) := slotPolysCorner N st pt mask uBase
                  let p0 := (buildBases useMarked targetM fU slU).getD bIdx []
                  maskSign mask * evalPolyAB (powTri k cU.1 cU.2.1 cU.2.2 p0) ab).sum) →
        HasShape nB len (if pt.cf == 0 || kHi == 0 then acc.2 else addBasisTowers acc.2 sc) ∧
        (∀ bIdx, PolyDeg (k + targetM)
          (getBasisPoly (if pt.cf == 0 || kHi == 0 then acc.2 else addBasisTowers acc.2 sc) bIdx kIdx)) ∧
        (∀ bIdx ab, 0 < k → (ab >>> 4) + (ab &&& 15) < k + targetM →
          evalPolyAB (getBasisPoly (if pt.cf == 0 || kHi == 0 then acc.2 else addBasisTowers acc.2 sc) bIdx kIdx) ab =
            evalPolyAB (getBasisPoly acc.2 bIdx kIdx) ab +
              pt.cf *
                (masks.map fun mask =>
                  let (cU, fU, slU) := slotPolysCorner N st pt mask uBase
                  let p0 := (buildBases useMarked targetM fU slU).getD bIdx []
                  maskSign mask * evalPolyAB (powTri k cU.1 cU.2.1 cU.2.2 p0) ab).sum) := by
      intro sc hsc_sh hsc_b
      by_cases hcf0 : (pt.cf == 0 || kHi == 0) = true
      · rw [if_pos hcf0]
        refine ⟨hsh2, fun bIdx => (hdeg bIdx).2, fun bIdx ab hk0 _ => ?_⟩
        rcases Bool.or_eq_true_iff.mp hcf0 with h1 | h2
        · rw [beq_iff_eq.mp h1]; simp
        · have hkhi0 : kHi = 0 := beq_iff_eq.mp h2
          omega
      · rw [if_neg hcf0]
        obtain ⟨hadd_sh, hadd_get⟩ := addBasisTowers_spec hsh2 hsc_sh
        refine ⟨hadd_sh, fun bIdx => ?_, fun bIdx ab hk0 hab_lt => ?_⟩
        · rw [hadd_get bIdx kIdx hkIdx_lt]
          exact polyDeg_mergeAddPoly (hdeg bIdx).2 (hsc_b bIdx).1
        · rw [hadd_get bIdx kIdx hkIdx_lt, evalPolyAB_mergeAddPoly,
            (hsc_b bIdx).2 ab hk0 hab_lt]
    have h2_part := h2_gen _ hsc_sh (fun bIdx => ⟨(hsc_b bIdx).1, fun ab hk0 hab_lt => by
      rw [(hsc_b bIdx).2 ab, hpm_ev bIdx ab hk0 hab_lt, hinit_get, evalPolyAB_nil, zero_add]⟩)
    exact ⟨h1_part.1, h2_part.1, fun bIdx => ⟨h1_part.2.1 bIdx, h2_part.2.1 bIdx⟩,
      h1_part.2.2, h2_part.2.2⟩
  have hfold_deg :
      ∀ (pts : List Corner) (acc : List (List PolyAB) × List (List PolyAB)),
        HasShape nB len acc.1 → HasShape nB len acc.2 →
        (∀ bIdx, PolyDeg (k + targetM) (getBasisPoly acc.1 bIdx kIdx) ∧
                 PolyDeg (k + targetM) (getBasisPoly acc.2 bIdx kIdx)) →
        let out := pts.foldl stepPt acc
        (∀ bIdx, PolyDeg (k + targetM) (getBasisPoly out.1 bIdx kIdx) ∧
                 PolyDeg (k + targetM) (getBasisPoly out.2 bIdx kIdx)) := by
    intro pts
    induction pts with
    | nil => intro _ _ _ hdeg; exact hdeg
    | cons pt rest ih =>
        intro acc hs1 hs2 hdeg
        obtain ⟨hs1', hs2', hdeg', _, _⟩ := hstep_inv acc pt hs1 hs2 hdeg
        exact ih (stepPt acc pt) hs1' hs2' hdeg'
  -- For `evalPolyAB`, lift `(HasShape, PolyDeg)` into a subtype so `buildCorners_foldl_eq` applies directly!
  let ValState : Type :=
    { acc : List (List PolyAB) × List (List PolyAB) //
        HasShape nB len acc.1 ∧ HasShape nB len acc.2 ∧
        ∀ bIdx, PolyDeg (k + targetM) (getBasisPoly acc.1 bIdx kIdx) ∧
                PolyDeg (k + targetM) (getBasisPoly acc.2 bIdx kIdx) }
  let stepVal (s0 : ValState) (pt : Corner) : ValState :=
    ⟨stepPt s0.val pt,
      let h := hstep_inv s0.val pt s0.property.1 s0.property.2.1 s0.property.2.2
      ⟨h.1, h.2.1, h.2.2.1⟩⟩
  let initVal : ValState :=
    ⟨(initB, initB), hinit_sh, hinit_sh,
      fun bIdx => by rw [hinit_get]; exact ⟨polyDeg_nil _, polyDeg_nil _⟩⟩
  have hval_fold : ∀ (pts : List Corner) (s0 : ValState),
      (pts.foldl stepVal s0).val = pts.foldl stepPt s0.val := by
    intro pts
    induction pts with
    | nil => intro _; rfl
    | cons pt rest ih => intro s0; exact ih (stepVal s0 pt)
  rw [hacc_eq]
  refine ⟨hfold_deg (buildCorners sh) (initB, initB) hinit_sh hinit_sh
      (fun bIdx => by rw [hinit_get]; exact ⟨polyDeg_nil _, polyDeg_nil _⟩),
    fun bIdx ab => ?_, fun bIdx ab hk0 hab_lt => ?_⟩
  · rw [← hval_fold (buildCorners sh) initVal]
    have hc := buildCorners_foldl_eq sh
      (fun s0 : ValState => evalPolyAB (getBasisPoly s0.val.1 bIdx kIdx) ab)
      stepVal
      (fun pt =>
        let (c1, f1, sl1) := slotPolysCorner N st pt 0 1
        let p0 := (buildBases useMarked targetM f1 sl1).getD bIdx []
        pt.cs * evalPolyAB (powTri k c1.1 c1.2.1 c1.2.2 p0) ab)
      (fun s0 pt => (hstep_inv s0.val pt s0.property.1 s0.property.2.1 s0.property.2.2).2.2.2.1 bIdx ab)
      (fun pt hcs _ => by try dsimp only; rw [hcs, zero_mul])
      initVal
    change evalPolyAB (getBasisPoly ((buildCorners sh).foldl stepVal initVal).val.1 bIdx kIdx) ab = _ at hc
    rw [hc]
    change evalPolyAB (getBasisPoly initB bIdx kIdx) ab + _ = _
    rw [hinit_get, evalPolyAB_nil, zero_add]
  · rw [← hval_fold (buildCorners sh) initVal]
    have hc := buildCorners_foldl_eq sh
      (fun s0 : ValState => evalPolyAB (getBasisPoly s0.val.2 bIdx kIdx) ab)
      stepVal
      (fun pt =>
        pt.cf *
          (masks.map fun mask =>
            let (cU, fU, slU) := slotPolysCorner N st pt mask uBase
            let p0 := (buildBases useMarked targetM fU slU).getD bIdx []
            maskSign mask * evalPolyAB (powTri k cU.1 cU.2.1 cU.2.2 p0) ab).sum)
      (fun s0 pt => (hstep_inv s0.val pt s0.property.1 s0.property.2.1 s0.property.2.2).2.2.2.2 bIdx ab hk0 hab_lt)
      (fun pt _ hcf => by try dsimp only; rw [hcf, zero_mul])
      initVal
    change evalPolyAB (getBasisPoly ((buildCorners sh).foldl stepVal initVal).val.2 bIdx kIdx) ab = _ at hc
    rw [hc]
    change evalPolyAB (getBasisPoly initB bIdx kIdx) ab + _ = _
    rw [hinit_get, evalPolyAB_nil, zero_add]

end Uniform2754.ChainDetailed.Product.RankCert
