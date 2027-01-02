import Lean.ToExpr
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

/-- Compute `bins(i)` `Rows` directly from `rowN` for `eval%` materialization. -/
def buildBinsRows (i : Nat) : Rows :=
  (List.range 34).flatMap fun M =>
    (List.range 3).filterMap fun eta' =>
      let cols := (List.range 21).map fun col => rowN i M eta' col
      let lows := (List.range 129).reverse.filterMap fun low =>
        let series := (List.range 21).filterMap fun col =>
          let v := (cols.getD col 0 >>> (288 * low)) % (2 ^ 288)
          if v == 0 then none else some (col, v)
        if series.isEmpty then none else some (low, series)
      if lows.isEmpty then none else some (M, eta', lows)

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

end Uniform2752InteriorBandSieveBinsTab
