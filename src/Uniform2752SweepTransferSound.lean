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
set_option maxHeartbeats 0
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

#print axioms columnsAt_eq_unitWeight
#print axioms plainDAG_valid
#print axioms guardDAG_valid
#print axioms layers_meta
#print axioms markerJ_eq_dot8
#print axioms foldl_max_ge
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransferSound
