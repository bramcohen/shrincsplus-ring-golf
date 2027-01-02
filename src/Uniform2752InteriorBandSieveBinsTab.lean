import Lean.ToExpr
import Mathlib.Data.List.Basic
import ImageStreamCodec2752
import Uniform2752InteriorBandSieveBinsPack

/-!
Literal `bins(i)` tables in the Python layout: per key `(M, eta)` a list of
`(low, series)` with `low` decreasing and `series` a list of `(col, count)`.
`binsLook rows M eta low col` reads one count. A table passes `good i rows`
when every packed column row agrees with `rowN` (and is well formed); then
it holds `bins i` (`bins_of_good`).
-/

namespace Uniform2752InteriorBandSieveBinsTab
open Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSievePacked
open Uniform2752InteriorBandSieveBinsPack Uniform2752InteriorBandSieveAggLookup

abbrev Rows := List (Nat × Nat × List (Nat × List (Nat × Nat)))

def keyRows : Rows → Nat → Nat → List (Nat × List (Nat × Nat))
  | [], _, _ => []
  | (M', e', r) :: R, M, e => if M' = M ∧ e' = e then r else keyRows R M e

def colRow (r : List (Nat × List (Nat × Nat))) (col : Nat) : List (Nat × Nat) :=
  r.map fun x => (x.1, look col x.2)

/-- The count of a table at `(M, eta)`, lower bound `low`, column `col`. -/
def binsLook (rows : Rows) (M eta' low col : Nat) : Nat := look low (colRow (keyRows rows M eta') col)

/-- The check for one `eta` and the sizes `M` with `M / 12 = part`. -/
def goodE (i : Nat) (rows : Rows) (eta' part : Nat) : Bool :=
  (List.range 34).all fun M => (M / 12 != part) || (List.range 21).all fun col =>
    Desc 129 (colRow (keyRows rows M eta') col) &&
    (colRow (keyRows rows M eta') col).all (fun x => decide (x.2 < 2 ^ 288)) &&
    (rowN i M eta' col == encW 288 (colRow (keyRows rows M eta') col))

def good (i : Nat) (rows : Rows) : Prop := ∀ eta' < 3, ∀ part < 3, goodE i rows eta' part = true

theorem good_spec (i : Nat) (rows : Rows) (h : good i rows) (M eta' col : Nat)
    (hM : M < 34) (heta : eta' < 3) (hcol : col < 21) :
    Desc 129 (colRow (keyRows rows M eta') col) = true ∧
    (colRow (keyRows rows M eta') col).all (fun x => decide (x.2 < 2 ^ 288)) = true ∧
    rowN i M eta' col = encW 288 (colRow (keyRows rows M eta') col) := by
  have h := h eta' heta (M / 12) (by omega)
  unfold goodE at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h M hM with h | h
  · simp at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h col hcol
  exact ⟨h1, List.all_eq_true.mpr h2, h3⟩

/-- A good table holds `bins i`. -/
theorem bins_of_good (i : Nat) (rows : Rows) (h : good i rows) (M eta' low col : Nat)
    (hi : i < 34) (hM : M < 34) (heta : eta' < 3) (hcol : col < 21) (hlow : low < 129) :
    bins i M eta' low col = binsLook rows M eta' low col := by
  obtain ⟨h1, h2, h3⟩ := good_spec i rows h M eta' col hM heta hcol
  rw [bins_row i M eta' low col hi hM heta hcol hlow, h3, W2_eq, encW_eq 288 129 _ h1,
    field 129 288 _ (fun t _ => look_lt t _ (Nat.pow_pos (by decide)) _ h2) low hlow]
  rfl

namespace FastLit
open Lean
scoped instance (priority := high) natToExpr : ToExpr Nat where
  toTypeExpr := .const ``Nat []
  toExpr n := mkRawNatLit n
end FastLit

def unpackBinsRows (metaBytes valBytes : Array Nat) : Rows := Id.run do
  let nRows := metaBytes.getD 0 0
  let mut mp := 1
  let mut vp := 0
  let mut rowsOut : Array (Nat × Nat × List (Nat × List (Nat × Nat))) := Array.mkEmpty nRows
  for _ in [:nRows] do
    let M := metaBytes.getD mp 0
    let eta := metaBytes.getD (mp + 1) 0
    let nGs := metaBytes.getD (mp + 2) 0
    mp := mp + 3
    let mut gsOut : Array (Nat × List (Nat × Nat)) := Array.mkEmpty nGs
    for _ in [:nGs] do
      let g := metaBytes.getD mp 0
      let nPairs := metaBytes.getD (mp + 1) 0
      mp := mp + 2
      let mut pairsOut : Array (Nat × Nat) := Array.mkEmpty nPairs
      for _ in [:nPairs] do
        let col := metaBytes.getD mp 0
        let vl := metaBytes.getD (mp + 1) 0
        mp := mp + 2
        let mut v := 0
        for j in [:vl] do
          v := v + (valBytes.getD (vp + j) 0 <<< (8 * j))
        vp := vp + vl
        pairsOut := pairsOut.push (col, v)
      gsOut := gsOut.push (g, pairsOut.toList)
    rowsOut := rowsOut.push (M, eta, gsOut.toList)
  return rowsOut.toList

private def encodeRows (columnRows : Nat → Nat → List Nat) : Rows :=
  (List.range 34).flatMap fun M =>
    (List.range 3).filterMap fun eta =>
      let cols := columnRows M eta
      let lows := (List.range 129).reverse.filterMap fun low =>
        let series := (List.range 21).filterMap fun col =>
          let v := (cols.getD col 0 >>> (288 * low)) % (2 ^ 288)
          if v == 0 then none else some (col, v)
        if series.isEmpty then none else some (low, series)
      if lows.isEmpty then none else some (M, eta, lows)

/-- Compute `bins(i)` rows directly from the reference. -/
def buildBinsRows (i : Nat) : Rows :=
  encodeRows fun M eta => (List.range 21).map (rowN i M eta)

/-- Precompute the aggregate for each column of one band. -/
def columns (eta : Nat) : List Nat :=
  (List.range 21).map (aggN eta)

/-- The row weights, including zeroes at indices where the reference skips work. -/
def weights (i : Nat) : List Nat :=
  (List.range 129).map fun g => if i ≤ g then wtN i g else 0

private def gapMask (M : Nat) (agg : List Nat) : List Nat :=
  let sum := (agg.map fun col => sliceN 72 col (M * 129) 129).sum
  (List.range 129).filter fun g => !(M == 3 && g == 0) && (fieldAt 72 sum g != 0)

private theorem gapMask_eq (M eta : Nat) :
    gapMask M (columns eta) = gapListN M eta := by
  simp only [gapMask, columns, List.map_map, Function.comp_def, gapListN, gsumN]

private def cachedSum (block : Nat) (ws : List Nat) : Nat :=
  ((List.range 129).map fun g => fieldAt 72 block g * ws.getD g 0).sum

private def cachedRow (i M : Nat) (agg ws gaps : List Nat) (col : Nat) : Nat :=
  if i ≤ M ∧ gaps.isEmpty = false then
    let block := sliceN 72 (agg.getD col 0) ((M - i) * 129) 129
    cachedSum block ws % 2 ^ (W2 * (gaps.foldl max 0 + 1))
  else 0

private theorem range_getD {α : Type} (n i : Nat) (hi : i < n)
    (f : Nat → α) (fallback : α) :
    ((List.range n).map f).getD i fallback = f i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

private theorem cachedRow_eq (i M eta col : Nat) (hcol : col < 21) :
    cachedRow i M (columns eta) (weights i) (gapMask M (columns eta)) col =
      rowN i M eta col := by
  unfold cachedRow rowN
  rw [gapMask_eq, columns, range_getD 21 col hcol]
  have sums : cachedSum (sliceN 72 (aggN eta col) ((M - i) * 129) 129) (weights i) =
      rowSum i M eta col := by
    unfold cachedSum rowSum
    refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
    rw [weights, range_getD 129 g (List.mem_range.mp hg)]
    by_cases h : i ≤ g
    · simp only [if_pos h, aval]
    · simp only [if_neg h, Nat.mul_zero]
  simp only [sums]

/-- Compute the same rows with the column aggregates and weights shared. -/
def buildBinsRowsCached (i : Nat) : Rows :=
  let ws := weights i
  let aggs := (List.range 3).map columns
  encodeRows fun M eta =>
    let agg := aggs.getD eta []
    let gaps := gapMask M agg
    (List.range 21).map fun col => cachedRow i M agg ws gaps col

theorem buildBinsRowsCached_eq (i : Nat) : buildBinsRowsCached i = buildBinsRows i := by
  unfold buildBinsRowsCached buildBinsRows encodeRows
  refine List.flatMap_congr fun M _ => ?_
  refine List.filterMap_congr fun eta heta => ?_
  dsimp only
  rw [range_getD 3 eta (List.mem_range.mp heta)]
  have cols : ((List.range 21).map
      (cachedRow i M (columns eta) (weights i) (gapMask M (columns eta)))) =
      (List.range 21).map (rowN i M eta) := by
    refine List.map_congr_left fun col hcol => ?_
    exact cachedRow_eq i M eta col (List.mem_range.mp hcol)
  rw [cols]

/-- Check a list of columns using precomputed aggregates and weights. -/
def cachedColumnsGood (i : Nat) (rows : Rows) (eta M : Nat) (cols : List Nat)
    (allCols : List (List Nat)) (ws : List Nat) : Bool :=
  let agg := allCols.getD eta []
  let gaps := gapMask M agg
  cols.all fun col =>
    let row := colRow (keyRows rows M eta) col
    let reference := if col < 21 then cachedRow i M agg ws gaps col else rowN i M eta col
    Desc 129 row && row.all (fun x => decide (x.2 < 2 ^ 288)) && (reference == encW 288 row)

private theorem cachedColumnsGood_eq (i : Nat) (rows : Rows) (eta M : Nat)
    (cols : List Nat) (heta : eta < 3) :
    cachedColumnsGood i rows eta M cols ((List.range 3).map columns) (weights i) =
      cols.all (fun col =>
        let row := colRow (keyRows rows M eta) col
        Desc 129 row && row.all (fun x => decide (x.2 < 2 ^ 288)) &&
          (rowN i M eta col == encW 288 row)) := by
  unfold cachedColumnsGood
  simp only [range_getD 3 eta heta]
  refine List.all_congr rfl fun col => ?_
  by_cases hcol : col < 21
  · simp only [if_pos hcol, cachedRow_eq i M eta col hcol]
  · simp only [if_neg hcol]

open scoped FastLit in
noncomputable def packedColumns : List (List Nat) := eval% (List.range 3).map columns

theorem packedColumns_eq : packedColumns = (List.range 3).map columns := by
  decide +kernel

theorem cachedColumnsGood_packed_eq (i : Nat) (rows : Rows) (eta M : Nat)
    (cols : List Nat) (heta : eta < 3) (ws : List Nat) (hweights : ws = weights i) :
    cachedColumnsGood i rows eta M cols packedColumns ws =
      cols.all (fun col =>
        let row := colRow (keyRows rows M eta) col
        Desc 129 row && row.all (fun x => decide (x.2 < 2 ^ 288)) &&
          (rowN i M eta col == encW 288 row)) := by
  rw [packedColumns_eq, hweights, cachedColumnsGood_eq i rows eta M cols heta]

/-- The original band and size-part check with shared column inputs. -/
noncomputable def cachedCheck (i : Nat) (rows : Rows) (eta part : Nat) (ws : List Nat) : Bool :=
  (List.range 34).all fun M =>
    (M / 12 != part) || cachedColumnsGood i rows eta M (List.range 21) packedColumns ws

theorem cachedCheck_packed_eq (i : Nat) (rows : Rows) (eta part : Nat)
    (heta : eta < 3) (ws : List Nat) (hweights : ws = weights i) :
    cachedCheck i rows eta part ws = goodE i rows eta part := by
  unfold cachedCheck goodE
  refine List.all_congr rfl fun M => ?_
  rw [cachedColumnsGood_packed_eq i rows eta M (List.range 21) heta ws hweights]

theorem good_of_9 (i : Nat) (rows : Rows)
    (h00 : goodE i rows 0 0 = true := by decide +kernel)
    (h01 : goodE i rows 0 1 = true := by decide +kernel)
    (h02 : goodE i rows 0 2 = true := by decide +kernel)
    (h10 : goodE i rows 1 0 = true := by decide +kernel)
    (h11 : goodE i rows 1 1 = true := by decide +kernel)
    (h12 : goodE i rows 1 2 = true := by decide +kernel)
    (h20 : goodE i rows 2 0 = true := by decide +kernel)
    (h21 : goodE i rows 2 1 = true := by decide +kernel)
    (h22 : goodE i rows 2 2 = true := by decide +kernel) :
    good i rows := by
  intro eta' he part hp
  match eta', part with
  | 0, 0 => exact h00
  | 0, 1 => exact h01
  | 0, 2 => exact h02
  | 1, 0 => exact h10
  | 1, 1 => exact h11
  | 1, 2 => exact h12
  | 2, 0 => exact h20
  | 2, 1 => exact h21
  | 2, 2 => exact h22
  | _ + 3, _ => omega
  | _, _ + 3 => omega

theorem good_cached_of_9 (i : Nat) (rows : Rows) (ws : List Nat)
    (hweights : ws = weights i := by decide +kernel)
    (h00 : cachedCheck i rows 0 0 ws = true := by decide +kernel)
    (h01 : cachedCheck i rows 0 1 ws = true := by decide +kernel)
    (h02 : cachedCheck i rows 0 2 ws = true := by decide +kernel)
    (h10 : cachedCheck i rows 1 0 ws = true := by decide +kernel)
    (h11 : cachedCheck i rows 1 1 ws = true := by decide +kernel)
    (h12 : cachedCheck i rows 1 2 ws = true := by decide +kernel)
    (h20 : cachedCheck i rows 2 0 ws = true := by decide +kernel)
    (h21 : cachedCheck i rows 2 1 ws = true := by decide +kernel)
    (h22 : cachedCheck i rows 2 2 ws = true := by decide +kernel) :
    good i rows := by
  refine good_of_9 i rows ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    rw [← cachedCheck_packed_eq i rows _ _ (by decide) ws hweights]
    assumption

end Uniform2752InteriorBandSieveBinsTab
