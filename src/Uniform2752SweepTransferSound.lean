import Uniform2752SweepTransferGraph

/-!
# Soundness of `evalTransferDAG` against `Donor.markerJ` and `Donor.suffixTable`

Proves:
1. `markerJ_eq_dot8`: for `n ∈ 9..19` and `z < 2049`, `Donor.markerJ` on any
   8-weight selection function equals `dot8 A ((columnsAt n).getD z #[]) / (2048 * 2^23)`.
2. `suffixTable_le_evalTransferDAG`: for every residue `z` in the guard/plain
   strip and every `k`-bit suffix `b < 2^k`, `Donor.suffixTable` is bounded by
   `evalTransferDAG choices s guard / (2048 * 2^23)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransferSound
open Finset Contacts LargePort.Donor
open LargePort.SweepTransfer LargePort.SweepTransferGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 200000

/-- Marker weight `128 / 2^i` at endpoints `x ∈ {0, 2^i}`, `256 / 2^i` in interior. -/
def markerWeight (i x : ℕ) : ℕ :=
  (if x = 0 || x = 2^i then 128 else 256) / 2^i

/-- Weight-class indicator function `(i, x) ↦ 1` iff `weightIdx (markerWeight i x) = wi`. -/
def unitWeightCoeff (n z wi : ℕ) : ℕ :=
  ((markerGrid n).filter fun p =>
    onStrip z p.1 p.2 ∧ weightIdx (markerWeight (n - p.1 - 2) p.2) = wi).sum
      fun p => 2^(11 - p.1) - 1

/-- Check that `columnsAt n` matches `unitWeightCoeff n z wi` for all `n ∈ 9..19, z < 2049, wi < 8`. -/
private theorem columnsAt_eq_unitWeight :
    (List.range 11).all (fun idx =>
      let n := 9 + idx
      let cols := columnsAt n
      (List.range 2049).all fun z =>
        let row := cols.getD z #[]
        (List.range 8).all fun wi =>
          decide (row.getD wi 0 = unitWeightCoeff n z wi)) = true := by
  decide +kernel

/-- Rational selection-weight function from an 8-entry `ℕ` vector `A` in units of `2^-23`. -/
noncomputable def weightFn (A : Array ℕ) (i x : ℕ) : ℚ :=
  ((A.getD (weightIdx (markerWeight i x)) 0 : ℕ) : ℚ) / (2^23 : ℚ)

theorem weightFn_nonneg (A : Array ℕ) (i x : ℕ) : 0 ≤ weightFn A i x := by
  unfold weightFn; positivity

theorem markerJ_eq_dot8 (A : Array ℕ) (n z : ℕ) (hlo : 9 ≤ n) (hhi : n ≤ 19) (hz : z < 2049) :
    Donor.markerJ (weightFn A) n z =
      ((dot8 A ((columnsAt n).getD z #[]) : ℕ) : ℚ) / ((2048 * 2^23 : ℕ) : ℚ) := by
  have hcol : ∀ wi < 8, ((columnsAt n).getD z #[]).getD wi 0 = unitWeightCoeff n z wi := by
    intro wi hwi
    have h1 := List.all_eq_true.mp columnsAt_eq_unitWeight (n - 9) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 z (List.mem_range.mpr hz)
    have h3 := List.all_eq_true.mp h2 wi (List.mem_range.mpr hwi)
    have hn : 9 + (n - 9) = n := by omega
    rw [hn] at h3
    exact of_decide_eq_true h3
  have hdot : dot8 A ((columnsAt n).getD z #[]) =
      ∑ wi ∈ range 8, A.getD wi 0 * unitWeightCoeff n z wi := by
    unfold dot8
    have hfold : ∀ (m : ℕ) (hm : m ≤ 8) (init : ℕ),
        (List.range m).foldl (fun acc i => acc + A.getD i 0 * ((columnsAt n).getD z #[]).getD i 0) init =
        init + ∑ i ∈ range m, A.getD i 0 * unitWeightCoeff n z i := by
      intro m hm init
      induction m generalizing init with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (by omega), sum_range_succ, hcol m (by omega)]
        omega
    simpa using hfold 8 le_rfl 0
  rw [hdot]
  unfold Donor.markerJ weightFn Donor.lagCharge unitWeightCoeff
  have hmaps : ∀ p ∈ (markerGrid n).filter (fun p => onStrip z p.1 p.2),
      weightIdx (markerWeight (n - p.1 - 2) p.2) ∈ range 8 := by
    intro p _; unfold weightIdx; split_ifs <;> simp
  rw [← sum_filter, ← sum_fiberwise_of_maps_to hmaps]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun wi _ => ?_
  rw [Finset.filter_filter, mul_sum, sum_div]
  refine sum_congr rfl fun p hp => ?_
  have hwi := (mem_filter.mp hp).2.2
  rw [hwi]
  ring

/-- Pure-functional DAG layer values after `k` steps (`0 ≤ k ≤ 10`). -/
def dagValsAt (choices : Array (Array ℕ)) (s : ℕ) (guard : Bool) : ℕ → Array ℕ
  | 0 =>
    if guard then
      let A := choices.getD (s - 9) #[]
      guardInit.map fun (x, y) => max (dot8 A x) (dot8 A y)
    else #[0]
  | k + 1 =>
    let vals := dagValsAt choices s guard k
    let layers := if guard then guardLayers else plainLayers
    let (n, forms, edges) := layers.getD k (10 + k, #[], #[])
    let A := choices.getD (s - n) #[]
    let new := forms.map (dot8 A)
    edges.map fun (i, j) => vals.getD i 0 + new.getD j 0

/-- Pure-`ℕ` suffix table matching `Donor.suffixTable` (scaled by `2048 * 2^23`). -/
def suffixTableNat (choices : Array (Array ℕ)) (s : ℕ) (guard : Bool) (z : ℕ) : ℕ → ℕ → ℕ
  | 0, _ =>
    if guard then
      let A := choices.getD (s - 9) #[]
      let cols9 := columnsAt 9
      max (dot8 A (cols9.getD z #[])) (dot8 A (cols9.getD (Donor.rewind z 384) #[]))
    else 0
  | k + 1, b =>
    let n := k + 10
    let A := choices.getD (s - n) #[]
    let z' := Donor.rewind (512 * b + z) (if b < 2^k then 3 * 2^(k + 8) else 0)
    suffixTableNat choices s guard z k (b % 2^k) + dot8 A ((columnsAt n).getD z' #[])

/-- Verify one DAG layer `k` maps every `(b, z_off)` to an edge `(pi, fj)` with matching `forms[fj]`. -/
def buildLayerRows (guard : Bool) : ℕ → Option (Array (Array ℕ))
  | 0 =>
    let low := if guard then 512 else 1024
    let width := if guard then 1537 else 513
    if guard then
      let cols9 := columnsAt 9
      let ids := (List.range width).map fun off =>
        let z := low + off
        let pair := (cols9.getD z #[], cols9.getD (Donor.rewind z 384) #[])
        guardInit.findIdx? (fun p => p == pair)
      if ids.all Option.isSome then some #[(ids.map (·.getD 0)).toArray] else none
    else
      some #[Array.replicate width 0]
  | k + 1 =>
    match buildLayerRows guard k with
    | none => none
    | some rows =>
      let low := if guard then 512 else 1024
      let width := if guard then 1537 else 513
      let layers := if guard then guardLayers else plainLayers
      let (n, forms, edges) := layers.getD k (10 + k, #[], #[])
      if n != 10 + k then none
      else
        let cols := columnsAt n
        let colIds := (List.range 2049).map fun z =>
          forms.findIdx? (fun f => f == cols.getD z #[])
        if !(colIds.all Option.isSome) then none
        else
          let cid := (colIds.map (·.getD 0)).toArray
          let maxPrev := edges.foldl (fun mx p => max mx p.1) 0
          let adj : Array (List (ℕ × ℕ)) :=
            (List.range edges.size).foldl (fun a idx =>
              let (pi, fj) := edges.getD idx (0, 0)
              a.set! pi ((fj, idx) :: a.getD pi []))
              (Array.replicate (maxPrev + 1) [])
          let m := 2 ^ k
          let nextOpt : List (Option (Array ℕ)) := (List.range (2 * m)).map fun b =>
            let prevRow := rows.getD (b % m) #[]
            let rowOpt := (List.range width).map fun off =>
              let z := low + off
              let z' := Donor.rewind (512 * b + z) (if b < m then 3 * 2 ^ (k + 8) else 0)
              let pi := prevRow.getD off 0
              let fj := cid.getD z' 0
              (adj.getD pi []).find? (fun p => p.1 == fj) |>.map Prod.snd
            if rowOpt.all Option.isSome then some (rowOpt.map (·.getD 0)).toArray else none
          if nextOpt.all Option.isSome then
            some (nextOpt.map (·.getD #[])).toArray
          else none

private theorem plainDAG_valid : (buildLayerRows false 10).isSome = true := by decide +kernel
private theorem guardDAG_valid : (buildLayerRows true 10).isSome = true := by decide +kernel

/-- Verify `plainLayers` and `guardLayers` have exact length 10 and matching lag numbers `10..19`. -/
private theorem layers_meta :
    plainLayers.size = 10 ∧ guardLayers.size = 10 ∧
    (List.range 10).all (fun k =>
      decide ((plainLayers.getD k (0, #[], #[])).1 = 10 + k) &&
      decide ((guardLayers.getD k (0, #[], #[])).1 = 10 + k)) = true := by
  decide +kernel

theorem foldl_max_ge (arr : Array ℕ) (init : ℕ) :
    init ≤ arr.foldl max init ∧ ∀ i < arr.size, arr[i]! ≤ arr.foldl max init := by
  have h : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => intro a; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons y ys ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (max a y)
      refine ⟨(le_max_left a y).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact (le_max_right a y).trans h1
      · exact h2 x hmem
  rw [Array.foldl_eq_foldl_toList]
  obtain ⟨h1, h2⟩ := h arr.toList init
  refine ⟨h1, fun i hi => ?_⟩
  have hmem : arr[i]! ∈ arr.toList := by
    rw [getElem!_pos arr i hi]
    exact Array.getElem_mem_toList hi
  exact h2 _ hmem

/-- `evalTransferDAG` equals `(dagValsAt choices s guard k).foldl max 0` for `k = min (s - 9) 10`. -/
theorem evalTransferDAG_eq_foldl (choices : Array (Array ℕ)) (s : ℕ) (guard : Bool)
    (hs : 9 ≤ s) :
    evalTransferDAG choices s guard =
      (dagValsAt choices s guard (min (s - 9) 10)).foldl max 0 := by
  unfold evalTransferDAG
  have hmeta := layers_meta
  have hlen : (if guard then guardLayers else plainLayers).size = 10 := by
    cases guard <;> simp [hmeta.1, hmeta.2.1]
  have hn : ∀ k < 10, ((if guard then guardLayers else plainLayers).getD k (0, #[], #[])).1 = 10 + k := by
    intro k hk
    have h1 := List.all_eq_true.mp hmeta.2.2 k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    cases guard
    · exact h1.1
    · exact h1.2
  -- Show the array foldl over `layers` matches `dagValsAt ... (min (s - 9) 10)`
  let layers := if guard then guardLayers else plainLayers
  let stepFn := fun (vals : Array ℕ) (layer : ℕ × Array (Array ℕ) × Array (ℕ × ℕ)) =>
    let (n, forms, edges) := layer
    if n > s then vals
    else
      let A := choices.getD (s - n) #[]
      let new := forms.map (dot8 A)
      edges.map fun (i, j) => vals.getD i 0 + new.getD j 0
  have hfold : ∀ m ≤ 10,
      (layers.toList.take m).foldl stepFn (dagValsAt choices s guard 0) =
      dagValsAt choices s guard (min (s - 9) m) := by
    intro m hm
    induction m with
    | zero => simp [Nat.min_zero]
    | succ m ih =>
      have hmlt : m < layers.toList.length := by rw [Array.length_toList]; omega
      rw [List.take_succ_eq_append_getElem hmlt, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega)]
      have hget : layers.toList[m]'hmlt = layers.getD m (10 + m, #[], #[]) := by
        simp [Array.getD, hlen, show m < 10 by omega]
      have hget0 : layers.toList[m]'hmlt = layers.getD m (0, #[], #[]) := by
        simp [Array.getD, hlen, show m < 10 by omega]
      have hnm : (layers.getD m (10 + m, #[], #[])).1 = 10 + m := by
        rw [← hget, hget0]; exact hn m (by omega)
      rw [hget]
      dsimp only [stepFn]
      rcases hL : layers.getD m (10 + m, #[], #[]) with ⟨n, forms, edges⟩
      rw [hL] at hnm
      dsimp only at hnm
      by_cases hgt : n > s
      · rw [if_pos hgt]
        have hmin : min (s - 9) (m + 1) = min (s - 9) m := by omega
        rw [hmin]
      · rw [if_neg hgt]
        have hmin1 : min (s - 9) m = m := by omega
        have hmin2 : min (s - 9) (m + 1) = m + 1 := by omega
        rw [hmin1, hmin2]
        simp only [dagValsAt, layers, hL]
  have hall := hfold 10 le_rfl
  rw [show layers.toList.take 10 = layers.toList from List.take_of_length_le (by rw [Array.length_toList]; omega)] at hall
  rw [Array.foldl_eq_foldl_toList]
  change (List.foldl stepFn (dagValsAt choices s guard 0) layers.toList).foldl max 0 = _
  rw [hall]

/-- `suffixTableNat` equals `Donor.suffixTable` scaled by `2048 * 2^23`. -/
theorem suffixTable_eq_nat (choices : Array (Array ℕ)) (s : ℕ) (guard : Bool)
    (z k b : ℕ) (hz : z < 2049) (hk : k ≤ 10) :
    Donor.suffixTable (fun n r => Donor.markerJ (weightFn (choices.getD (s - n) #[])) n r) guard z k b =
      ((suffixTableNat choices s guard z k b : ℕ) : ℚ) / ((2048 * 2^23 : ℕ) : ℚ) := by
  induction k generalizing b with
  | zero =>
    unfold Donor.suffixTable Donor.suffixStart suffixTableNat
    cases guard
    · simp
    · simp only [↓reduceIte]
      have hrew : Donor.rewind z 384 < 2049 := Nat.mod_lt _ (by decide)
      rw [markerJ_eq_dot8 _ 9 z (by decide) (by decide) hz,
          markerJ_eq_dot8 _ 9 (Donor.rewind z 384) (by decide) (by decide) hrew]
      rw [← max_div_of_nonneg _ _ (by positivity : (0 : ℚ) ≤ ((2048 * 2^23 : ℕ) : ℚ))]
      congr 1
      exact (Nat.cast_max _ _).symm
  | succ k ih =>
    unfold Donor.suffixTable Donor.suffixCell suffixTableNat
    rw [ih (b % 2^k) (by omega)]
    have hrew : Donor.rewind (512 * b + z) (if b < 2^k then 3 * 2^(k + 8) else 0) < 2049 :=
      Nat.mod_lt _ (by decide)
    rw [markerJ_eq_dot8 _ (k + 10) _ (by omega) (by omega) hrew]
    push_cast
    rw [add_div]

private theorem findIdx?_some_spec {α : Type} (arr : Array α) (p : α → Bool) (i : ℕ)
    (h : arr.findIdx? p = some i) :
    i < arr.size ∧ p (arr[i]!) = true := by
  have h1 := Array.findIdx?_eq_some_iff_findIdx_eq.mp h
  have hlt : i < arr.size := by
    rw [← h1.2]
    exact Array.findIdx_lt_size_of_exists h1.1
  refine ⟨hlt, ?_⟩
  rw [getElem!_pos arr i hlt, ← h1.2]
  exact Array.getElem_findIdx h1.1

private theorem adj_mem_edges (edges : Array (ℕ × ℕ)) (maxPrev : ℕ)
    (hmax : ∀ idx < edges.size, (edges.getD idx (0, 0)).1 ≤ maxPrev) :
    let adj : Array (List (ℕ × ℕ)) :=
      (List.range edges.size).foldl (fun a idx =>
        let (pi, fj) := edges.getD idx (0, 0)
        a.set! pi ((fj, idx) :: a.getD pi []))
        (Array.replicate (maxPrev + 1) [])
    ∀ pi fj eIdx, (fj, eIdx) ∈ adj.getD pi [] →
      eIdx < edges.size ∧ edges.getD eIdx (0, 0) = (pi, fj) := by
  intro adj
  have hinv : ∀ m ≤ edges.size,
      let a := (List.range m).foldl (fun a idx =>
        let (pi, fj) := edges.getD idx (0, 0)
        a.set! pi ((fj, idx) :: a.getD pi []))
        (Array.replicate (maxPrev + 1) [])
      a.size = maxPrev + 1 ∧
      ∀ pi fj eIdx, (fj, eIdx) ∈ a.getD pi [] →
        eIdx < m ∧ edges.getD eIdx (0, 0) = (pi, fj) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by simp, fun pi fj eIdx hmem => ?_⟩
      simp [Array.getD] at hmem
      split_ifs at hmem <;> simp at hmem
    | succ m ih =>
      obtain ⟨hsz, hprev⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set a := (List.range m).foldl _ (Array.replicate (maxPrev + 1) [])
      set e := edges.getD m (0, 0)
      have hlt : e.1 < a.size := by rw [hsz]; have := hmax m (by omega); omega
      refine ⟨by simp [Array.set!, hlt, hsz], fun pi fj eIdx hmem => ?_⟩
      by_cases hpi : pi = e.1
      · subst hpi
        have hget : (a.set! e.1 ((e.2, m) :: a.getD e.1 [])).getD e.1 [] =
            (e.2, m) :: a.getD e.1 [] := by
          simp [Array.set!, Array.getD, hlt]
        rw [hget, List.mem_cons] at hmem
        rcases hmem with heq | hold
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨Nat.lt_succ_self m, rfl⟩
        · obtain ⟨h1, h2⟩ := hprev e.1 fj eIdx hold
          exact ⟨Nat.lt_succ_of_lt h1, h2⟩
      · have hget : (a.set! e.1 ((e.2, m) :: a.getD e.1 [])).getD pi [] = a.getD pi [] := by
          simp only [Array.set!, hlt, ↓reduceDIte, Array.getD, Array.size_set]
          split_ifs with hlt2
          · exact Array.getElem_set_ne (Ne.symm hpi)
          · rfl
        rw [hget] at hmem
        obtain ⟨h1, h2⟩ := hprev pi fj eIdx hmem
        exact ⟨Nat.lt_succ_of_lt h1, h2⟩
  exact (hinv edges.size le_rfl).2

/-- Induction soundness of `buildLayerRows`: every `(b, off)` entry maps to a valid DAG node
whose value in `dagValsAt` equals `suffixTableNat`. -/
theorem buildLayerRows_sound (choices : Array (Array ℕ)) (s : ℕ) (guard : Bool)
    (k : ℕ) (rows : Array (Array ℕ)) (hrows : buildLayerRows guard k = some rows) :
    ∀ b < 2 ^ k, ∀ off < (if guard then 1537 else 513),
      let idx := (rows.getD b #[]).getD off 0
      idx < (dagValsAt choices s guard k).size ∧
      (dagValsAt choices s guard k).getD idx 0 =
        suffixTableNat choices s guard ((if guard then 512 else 1024) + off) k b := by
  induction k generalizing rows with
  | zero =>
    intro b hb off hoff
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0
    cases guard
    · simp only [buildLayerRows, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrows
      subst hrows
      simp only [dagValsAt, suffixTableNat, Bool.false_eq_true, ↓reduceIte, Array.getD,
        List.size_toArray, List.length_cons, List.length_nil, zero_add, Nat.zero_lt_one,
        ↓reduceDIte, Array.size_replicate, hoff, Array.getElem_replicate]
      exact ⟨Nat.zero_lt_one, rfl⟩
    · simp only [buildLayerRows, ↓reduceIte] at hrows
      split_ifs at hrows with hall
      · cases hrows
        have hmem_off : off < 1537 := by simpa using hoff
        have hsome := List.all_eq_true.mp hall _ (List.mem_map.mpr ⟨off, List.mem_range.mpr hmem_off, rfl⟩)
        rcases hfind : guardInit.findIdx? (fun p =>
            p == ((columnsAt 9).getD (512 + off) #[], (columnsAt 9).getD (Donor.rewind (512 + off) 384) #[])) with _ | idx
        · simp [hfind] at hsome
        · obtain ⟨hidx_lt, hidx_eq⟩ := findIdx?_some_spec _ _ _ hfind
          have hpair : guardInit[idx]! =
              ((columnsAt 9).getD (512 + off) #[], (columnsAt 9).getD (Donor.rewind (512 + off) 384) #[]) := by
            simpa [beq_iff_eq] using hidx_eq
          have hidx_get : (#[((List.range 1537).map fun off =>
              (guardInit.findIdx? fun p =>
                p == ((columnsAt 9).getD (512 + off) #[], (columnsAt 9).getD (Donor.rewind (512 + off) 384) #[])).getD 0).toArray].getD 0 #[]).getD off 0 = idx := by
            simp [Array.getD, hmem_off, hfind]
          dsimp only
          rw [hidx_get]
          refine ⟨by simp [dagValsAt, hidx_lt], ?_⟩
          simp only [dagValsAt, suffixTableNat, ↓reduceIte, Array.getD, Array.size_map, hidx_lt,
            ↓reduceDIte, Array.getElem_map]
          have hgi : guardInit[idx]'hidx_lt = guardInit[idx]! := (getElem!_pos guardInit idx hidx_lt).symm
          rw [hgi, hpair]
  | succ k ih =>
    unfold buildLayerRows at hrows
    rcases hprev : buildLayerRows guard k with _ | prevRows
    · simp [hprev] at hrows
    · simp only [hprev] at hrows
      set layers := if guard then guardLayers else plainLayers
      rcases hL : layers.getD k (10 + k, #[], #[]) with ⟨n, forms, edges⟩
      simp only [layers, hL] at hrows
      split_ifs at hrows with hne hcol_bad hall_rows
      · simp at hrows
      · simp at hrows
      · cases hrows
        have hn_eq : n = 10 + k := by simpa [bne_iff_ne] using hne
        have hcol_all : ((List.range 2049).map fun z => forms.findIdx? (fun f => f == (columnsAt n).getD z #[])).all Option.isSome = true := by
          simpa using hcol_bad
        intro b hb off hoff
        have hb_lt : b < 2 * 2^k := by simpa [pow_succ, mul_comm] using hb
        have hw_lt : off < (if guard then 1537 else 513) := hoff
        have hrow_some := List.all_eq_true.mp hall_rows _ (List.mem_map.mpr ⟨b, List.mem_range.mpr hb_lt, rfl⟩)
        dsimp only at hrow_some
        split_ifs at hrow_some with hrow_all
        · have hcell_some := List.all_eq_true.mp hrow_all _ (List.mem_map.mpr ⟨off, List.mem_range.mpr hw_lt, rfl⟩)
          dsimp only at hcell_some
          set z := (if guard then 512 else 1024) + off
          set z' := Donor.rewind (512 * b + z) (if b < 2^k then 3 * 2^(k + 8) else 0)
          have hz'_lt : z' < 2049 := Nat.mod_lt _ (by decide)
          have hcid_some := List.all_eq_true.mp hcol_all _ (List.mem_map.mpr ⟨z', List.mem_range.mpr hz'_lt, rfl⟩)
          rcases hfz : forms.findIdx? (fun f => f == (columnsAt n).getD z' #[]) with _ | fj
          · simp [hfz] at hcid_some
          · obtain ⟨hfj_lt, hfj_eq⟩ := findIdx?_some_spec _ _ _ hfz
            have hform_eq : forms[fj]! = (columnsAt n).getD z' #[] := by
              simpa [beq_iff_eq] using hfj_eq
            set pi := (prevRows.getD (b % 2^k) #[]).getD off 0
            set maxPrev := edges.foldl (fun mx p => max mx p.1) 0
            set adj := (List.range edges.size).foldl (fun a idx =>
              let (pi, fj) := edges.getD idx (0, 0)
              a.set! pi ((fj, idx) :: a.getD pi [])) (Array.replicate (maxPrev + 1) [])
            have hmax : ∀ idx < edges.size, (edges.getD idx (0, 0)).1 ≤ maxPrev := by
              intro idx hidx
              have hfm := (foldl_max_ge (edges.map Prod.fst) 0).2 idx (by simpa using hidx)
              have hfold_eq : edges.foldl (fun mx p => max mx p.1) 0 = (edges.map Prod.fst).foldl max 0 := by
                rw [Array.foldl_eq_foldl_toList, Array.foldl_eq_foldl_toList, Array.toList_map, List.foldl_map]
              rw [hfold_eq]
              simpa [Array.getD, hidx, getElem!_pos (edges.map Prod.fst) idx (by simpa using hidx)] using hfm
            have hcid_eq : (((List.range 2049).map fun z =>
                (forms.findIdx? fun f => f == (columnsAt n).getD z #[]).getD 0).toArray).getD z' 0 = fj := by
              simp [Array.getD, hz'_lt, hfz]
            rw [hcid_eq] at hcell_some
            rcases hfe : (adj.getD pi []).find? (fun p => p.1 == fj) with _ | ⟨fj', eIdx⟩
            · simp [hfe] at hcell_some
            · have hmem_adj : (fj', eIdx) ∈ adj.getD pi [] := List.mem_of_find?_eq_some hfe
              have hfj'_eq : fj' = fj := by
                have := List.find?_some hfe
                simpa [beq_iff_eq] using this
              subst hfj'_eq
              obtain ⟨heIdx_lt, hedge_eq⟩ := adj_mem_edges edges maxPrev hmax pi fj eIdx hmem_adj
              have hidx_get : ((((List.range (2 * 2^k)).map fun b =>
                  (if _ : _ then some _ else none).getD #[]).toArray).getD b #[]).getD off 0 = eIdx := by
                simp only [Array.getD, List.size_toArray, List.length_map, List.length_range,
                  hb_lt, ↓reduceDIte, List.getElem_toArray, List.getElem_map, List.getElem_range]
                simp only [hrow_all, ↓reduceIte, Option.getD_some, List.size_toArray, List.length_map,
                  List.length_range, hw_lt, ↓reduceDIte, List.getElem_toArray, List.getElem_map,
                  List.getElem_range, hcid_eq, hfe, Option.map_some, Option.getD_some]
              have hih := ih prevRows hprev (b % 2^k) (Nat.mod_lt b (by positivity)) off hoff
              dsimp only
              rw [hidx_get]
              simp only [dagValsAt, layers, hL, Array.size_map, heIdx_lt, true_and]
              simp only [Array.getD, Array.size_map, heIdx_lt, ↓reduceDIte, Array.getElem_map]
              have hedge_get : edges[eIdx]'heIdx_lt = (pi, fj) := by
                simpa [Array.getD, heIdx_lt] using hedge_eq
              rw [hedge_get]
              simp only [Array.getD, Array.size_map, hfj_lt, ↓reduceDIte, Array.getElem_map]
              have hf_get : forms[fj]'hfj_lt = (columnsAt n).getD z' #[] := by
                rw [← getElem!_pos forms fj hfj_lt] at hform_eq
                exact hform_eq
              rw [hf_get, hih.2, hn_eq, show 10 + k = k + 10 by omega]
              rfl
        · simp at hrow_some

/-- Main transfer DAG soundness theorem: `Donor.suffixTable` is bounded by
`evalTransferDAG choices s guard / (2048 * 2^23)` for every `z` in the guard/plain strip
and every `b < 2^k` (`k = min (s - 9) 10`). -/
theorem suffixTable_le_evalTransferDAG (choices : Array (Array ℕ)) (s : ℕ) (hs : 9 ≤ s)
    (guard : Bool) (z b : ℕ)
    (hz_lo : (if guard then 512 else 1024) ≤ z) (hz_hi : z < (if guard then 2049 else 1537))
    (hb : b < 2 ^ (min (s - 9) 10)) :
    Donor.suffixTable (fun n r => Donor.markerJ (weightFn (choices.getD (s - n) #[])) n r)
      guard z (min (s - 9) 10) b ≤
      ((evalTransferDAG choices s guard : ℕ) : ℚ) / ((2048 * 2^23 : ℕ) : ℚ) := by
  have hz2049 : z < 2049 := by cases guard <;> simp at hz_hi <;> omega
  have hk_le : min (s - 9) 10 ≤ 10 := Nat.min_le_right _ _
  have hvalid : (buildLayerRows guard (min (s - 9) 10)).isSome = true := by
    have h10 : (buildLayerRows guard 10).isSome = true := by
      cases guard
      · exact plainDAG_valid
      · exact guardDAG_valid
    have hmono : ∀ m ≤ 10, (buildLayerRows guard 10).isSome = true →
        (buildLayerRows guard m).isSome = true := by
      intro m hm h
      have hstep : ∀ n, (buildLayerRows guard (n + 1)).isSome = true →
          (buildLayerRows guard n).isSome = true := by
        intro n hn
        unfold buildLayerRows at hn
        rcases hprev : buildLayerRows guard n with _ | _
        · simp [hprev] at hn
        · rfl
      have hdiff : ∀ d n, (buildLayerRows guard (n + d)).isSome = true →
          (buildLayerRows guard n).isSome = true := by
        intro d
        induction d with
        | zero => intro n hn; exact hn
        | succ d ih => intro n hn; exact ih n (hstep (n + d) (by simpa [Nat.add_assoc] using hn))
      have heq : m + (10 - m) = 10 := by omega
      exact hdiff (10 - m) m (by rwa [heq])
    exact hmono _ hk_le h10
  rcases hrows : buildLayerRows guard (min (s - 9) 10) with _ | rows
  · simp [hrows] at hvalid
  · let off := z - (if guard then 512 else 1024)
    have hoff : off < (if guard then 1537 else 513) := by
      cases guard <;> simp only [off] at * <;> omega
    have hz_eq : (if guard then 512 else 1024) + off = z := Nat.add_sub_of_le hz_lo
    obtain ⟨hidx_lt, hval_eq⟩ := buildLayerRows_sound choices s guard (min (s - 9) 10) rows hrows b hb off hoff
    rw [hz_eq] at hval_eq
    rw [suffixTable_eq_nat choices s guard z (min (s - 9) 10) b hz2049 hk_le,
        evalTransferDAG_eq_foldl choices s guard hs]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hle := (foldl_max_ge (dagValsAt choices s guard (min (s - 9) 10)) 0).2
      ((rows.getD b #[]).getD off 0) hidx_lt
    rw [getElem!_pos _ _ hidx_lt] at hle
    have hget_eq : (dagValsAt choices s guard (min (s - 9) 10)).getD ((rows.getD b #[]).getD off 0) 0 =
        (dagValsAt choices s guard (min (s - 9) 10))[(rows.getD b #[]).getD off 0]'hidx_lt := by
      simp [Array.getD, hidx_lt]
    rw [← hval_eq, hget_eq]
    exact_mod_cast hle

#print axioms columnsAt_eq_unitWeight
#print axioms plainDAG_valid
#print axioms guardDAG_valid
#print axioms layers_meta
#print axioms markerJ_eq_dot8
#print axioms foldl_max_ge
#print axioms evalTransferDAG_eq_foldl
#print axioms suffixTable_eq_nat
#print axioms buildLayerRows_sound
#print axioms suffixTable_le_evalTransferDAG
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransferSound
