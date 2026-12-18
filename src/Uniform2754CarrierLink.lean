import Uniform2754CarrierStopTable
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-!
# D1 numeric link: `carrier_price_pin` to the booked 513,889,167 carrier-stop ticks

Skeleton, no `sorry`, no axioms.  Status for the gap sheet:
**arithmetic certified, numeric W input open.**

## What is proved

`carrier_link`: given
* `PinConclusion` -- the conclusion of `carrier_price_pin` / `carrier_price_pin_index`
  (`tested k n j hi m price`) at every cell not at `s = B`,
* `CarrierPriceLe` -- the named per-cell price hypothesis (parts (A) and (B) of NOTES.md),
* `Ledger` -- each CSV row is the sum over its cells of `min(ordered, tk)` (Bulk.py:141),
* `FeesPos` -- `0 < fees[u,q]` on the 129 rows,

the summed piece over all carrier cells, in ticks at the exact Bulk.py scale
`scale(u,q) = (2049/2048) * fees[u,q] * 1025 * 1024`, is at most 513,889,167.
The total itself is `Uniform2754.CarrierStopTable.table_sum` (`decide +kernel`).

## The cell split (primary's decision)

`CarrierPriceLe` has two fields, split on whether the cell's offered start equals its cut
(`s = B`, written `c.s = c.j`):
* `atB`: cells at `s = B`, whose center lanes `PinIndex` counts twice (the unused bit), are
  routed through the plain/ordered branch (B) **only**: `ordered ≤ tk` and
  `piece * scale ≤ ordered`.  No carrier bound is asked for them, tight or otherwise.
* `offB`: every other cell takes the carrier branch (A) (`tk ≤ ordered` and
  `price ≤ (tk - 1) / scale`) or the ordered branch (B).

## Abstract interface, and how the real closure plugs in

The real closure (`Uniform2754HighLoadCarrierPinClose`) is not built on this host: no olean
for it or for `Uniform2754ChainRepairPhysicalBill` / `...CarrierTapeBridge` /
`...CarrierPinPaid` exists in `.build`, and the last carrier build plan was 314 modules
(about 5,800 worker-seconds).  Following the Mathlib-only mock pattern used for
`Uniform2754HighLoadCarrierFits` / `...Close` / `...Depart`, the link is stated against
`PinInterface`, which has exactly the types the real objects have:

| field | real object (namespace `Short2755...Suffix.AnyCut`) | type |
|---|---|---|
| `piece` | `Forest.Physical.piece` (PhysicalClasses.lean:21) | `Fin 3 → ℕ → ℕ → Fin 9 → ℚ` |
| `matrix` | `Forest.Physical.matrix` (PhysicalBill.lean:19) | `(k : Fin 3) → (n j : ℕ) → j < 44 → Fin 9 → ℚ` |
| `matrixLe` | `fun k n j hi m lo => Forest.Physical.matrixLe (k := k) (n := n) lo hi m` | |
| `price k n j s` | `Forest.Physical.CarrierBridge.price k n n (fun _ => n*64^(n+1)) (fun i : PinIndex n j => CarrierTapePaid.rateOf' … (pinHot i) s (CarrierRolled.rolled fun d => (CarrierSupply.binTable n (W d)).step d))`, i.e. the price in `carrier_price_pin_index`'s conclusion, with `W` fixed | `Fin 3 → ℕ → ℕ → ℕ → ℚ` |

`CarrierLink.tested` below is `Forest.Physical.tested` with `matrix`/`piece` abstracted (same
disjunction, same argument order), so `PinConclusion` for the real instance is discharged cell
by cell by

    carrier_price_pin_index k m hn dates wave g M W bound

with `k = widthIndex u`, `n = q` (the CSV `q` is the Lean population `n`; the `q f` of
`WaveCap n q f` / `BinBound` are separate parameters), `j`, `s`, `m` the cell's fields,
`dates : PinDates j s` (`j ≤ 26`, `s % 4 = 0`, `s ≤ 36`, `j ≤ s`), `M = defaultPolicy q`,
`g = defaultBudget`.  The name clashes of the real closure (`normal`, `Joined`, `size`,
`massOf`, `Strip`, `markerPrice`, `markerPool`) never enter this file; when the plug-in is
written inside the real namespace, refer to them by `_root_.`-qualified full names, as
`carrier_price_pin` does for `markerPrice`.

## What stays open (hypotheses, never axioms)

1. `CarrierPriceLe.offB`, carrier branch: `price ≤ (tk - 1) / scale`.  Needs the numeric
   BinBound mass table `W` (Dan) to reduce `price` to a rational; then each cell is one
   `decide`/`norm_num` check.  This is the "numeric W input open" item.
2. `CarrierPriceLe.atB` and the ordered branch of `offB`: `piece * scale ≤ ordered`, the
   plain/ordered packing certificate per cell (not yet cited cell by cell).
3. `Ledger`, `FeesPos` and the per-cell `ordered`/`tk`/`s` values: data from the float
   generator Bulk.py.  CarrierStop.csv only has per-row sums, so a per-cell export is needed.
4. `PinConclusion`'s own inputs: `WaveCap` outside q 28..73 and `BinBound` (again `W`).
-/

namespace Uniform2754.CarrierLink

open _root_.Uniform2754.CarrierStopTable (Row table widthIndex)

/-! ### The abstract closure interface -/

/-- The objects `carrier_price_pin` speaks about, with their real types.  `price k n j s` is
the price in `carrier_price_pin_index`'s conclusion at width `k`, population `n`, cut `j`,
offered start `s`, for a fixed mass table `W` (it does not depend on the class `m`). -/
structure PinInterface where
  piece : Fin 3 → ℕ → ℕ → Fin 9 → ℚ
  matrix : (k : Fin 3) → (n j : ℕ) → j < 44 → Fin 9 → ℚ
  matrixLe : ∀ (k : Fin 3) (n j : ℕ) (hi : j < 44) (m : Fin 9),
    3 ≤ n → piece k n j m ≤ matrix k n j hi m
  price : Fin 3 → ℕ → ℕ → ℕ → ℚ

variable (I : PinInterface)

/-- Mirror of `Forest.Physical.tested` (Uniform2754ChainRepairPhysicalBill.lean:37). -/
def tested (k : Fin 3) (n j : ℕ) (hi : j < 44) (m : Fin 9) (q : ℚ) : Prop :=
  I.matrix k n j hi m ≤ q ∨ I.piece k n j m ≤ q

variable {I} in
/-- Mirror of `Forest.Physical.tested.le`, with the same proof. -/
theorem tested.le {k : Fin 3} {n j : ℕ} {hi : j < 44} {m : Fin 9} {q : ℚ}
    (t : tested I k n j hi m q) (lo : 3 ≤ n) : I.piece k n j m ≤ q :=
  t.elim ((I.matrixLe k n j hi m lo).trans ·) id

/-! ### Cells and the tick scale -/

/-- One (t, m) cell of a CSV row: cut `j` (Lean cut date), offered start `s`, class
`m : Fin 9` (Python m - 3), and the two Bulk.py numbers `ordered` (plain/ordered packing
cost, `10^50` where absent) and `tk = 1 + ceil(z * scale)`. -/
structure Cell where
  j : ℕ
  s : ℕ
  hj : j < 44
  m : Fin 9
  ordered : ℕ
  tk : ℕ

/-- The booked cell, Bulk.py:141: `exactMaxTicks = min(ordered, tk)`. -/
def booked (c : Cell) : ℕ := min c.ordered c.tk

/-- The exact tick scale of Bulk.py:140, `(2049/2048) * fees[u,q] * 1025 * 1024`. -/
def scale (fees : ℕ → ℕ → ℚ) (u q : ℕ) : ℚ := 2049 / 2048 * fees u q * 1025 * 1024

/-- The cell is at `s = B`, where `PinIndex` counts center lanes twice. -/
def AtB (c : Cell) : Prop := c.s = c.j

/-- Branch (A): the carrier tick is the booked one and the carrier price clears it. -/
def CarrierBranch (fees : ℕ → ℕ → ℚ) (r : Row) (c : Cell) : Prop :=
  c.tk ≤ c.ordered ∧ I.price (widthIndex r.u) r.q c.j c.s ≤ ((c.tk : ℚ) - 1) / scale fees r.u r.q

/-- Branch (B): the ordered/plain cost is the booked one and certifies the piece. -/
def OrderedBranch (fees : ℕ → ℕ → ℚ) (r : Row) (c : Cell) : Prop :=
  c.ordered ≤ c.tk ∧ I.piece (widthIndex r.u) r.q c.j c.m * scale fees r.u r.q ≤ c.ordered

/-! ### The named hypotheses -/

/-- **`CarrierPriceLe`**, parts (A) and (B) of NOTES.md, split by primary's decision:
cells at `s = B` (counted twice by `PinIndex`) go through branch (B) only; all other cells
take (A) or (B). -/
structure CarrierPriceLe (fees : ℕ → ℕ → ℚ) (cells : Row → List Cell) : Prop where
  atB : ∀ r ∈ table, ∀ c ∈ cells r, AtB c → OrderedBranch I fees r c
  offB : ∀ r ∈ table, ∀ c ∈ cells r, ¬ AtB c →
    CarrierBranch I fees r c ∨ OrderedBranch I fees r c

/-- The conclusion of `carrier_price_pin_index` at every cell off `s = B`. -/
def PinConclusion (cells : Row → List Cell) : Prop :=
  ∀ r ∈ table, ∀ c ∈ cells r, ¬ AtB c →
    tested I (widthIndex r.u) r.q c.j c.hj c.m (I.price (widthIndex r.u) r.q c.j c.s)

/-- Each CSV row is the sum of its booked cells (Bulk.py `res[k[:2]].update(alt)`). -/
def Ledger (cells : Row → List Cell) : Prop :=
  ∀ r ∈ table, ((cells r).map booked).sum = r.exactMaxTicks

/-- The Bulk.py fee factor is positive on the 129 rows. -/
def FeesPos (fees : ℕ → ℕ → ℚ) : Prop := ∀ r ∈ table, 0 < fees r.u r.q

/-! ### Arithmetic -/

theorem sum_map_le {α : Type} (l : List α) (f g : α → ℚ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem cast_sum_map {α : Type} (l : List α) (f : α → ℕ) :
    (((l.map f).sum : ℕ) : ℚ) = (l.map fun x => (f x : ℚ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; push_cast; rw [ih]

theorem scale_pos {fees : ℕ → ℕ → ℚ} {r : Row} (h : 0 < fees r.u r.q) :
    0 < scale fees r.u r.q := by
  unfold scale; positivity

/-- **Per cell.**  The piece, in ticks, is at most the booked cell. -/
theorem cell_le {fees : ℕ → ℕ → ℚ} {cells : Row → List Cell}
    (le : CarrierPriceLe I fees cells) (pin : PinConclusion I cells) (fp : FeesPos fees)
    {r : Row} (hr : r ∈ table) {c : Cell} (hc : c ∈ cells r) :
    I.piece (widthIndex r.u) r.q c.j c.m * scale fees r.u r.q ≤ (booked c : ℚ) := by
  have hs := scale_pos (fp r hr)
  have ordered_case : OrderedBranch I fees r c →
      I.piece (widthIndex r.u) r.q c.j c.m * scale fees r.u r.q ≤ (booked c : ℚ) := by
    rintro ⟨hle, hp⟩
    rw [booked, min_eq_left hle]; exact hp
  by_cases hB : AtB c
  · exact ordered_case (le.atB r hr c hc hB)
  · rcases le.offB r hr c hc hB with ⟨hle, hprice⟩ | ho
    · have hpiece := (pin r hr c hc hB).le (_root_.Uniform2754.CarrierStopTable.three_le_q r hr)
      have h1 : I.piece (widthIndex r.u) r.q c.j c.m ≤ ((c.tk : ℚ) - 1) / scale fees r.u r.q :=
        hpiece.trans hprice
      rw [le_div_iff₀ hs] at h1
      rw [booked, min_eq_right hle]
      linarith
    · exact ordered_case ho

/-- **The link.**  `CarrierPriceLe` with the conclusion of `carrier_price_pin` (and the
Bulk.py ledger and fee positivity) bounds the summed piece over the carrier cells, in ticks
at the exact Bulk.py scale, by the booked 513,889,167. -/
theorem carrier_link (fees : ℕ → ℕ → ℚ) (cells : Row → List Cell)
    (le : CarrierPriceLe I fees cells) (pin : PinConclusion I cells)
    (ledger : Ledger cells) (fp : FeesPos fees) :
    (table.map fun r => ((cells r).map fun c =>
      I.piece (widthIndex r.u) r.q c.j c.m * scale fees r.u r.q).sum).sum ≤ 513889167 := by
  calc (table.map fun r => ((cells r).map fun c =>
          I.piece (widthIndex r.u) r.q c.j c.m * scale fees r.u r.q).sum).sum
      ≤ (table.map fun r => ((cells r).map fun c => (booked c : ℚ)).sum).sum :=
        sum_map_le _ _ _ fun r hr =>
          sum_map_le _ _ _ fun c hc => cell_le I le pin fp hr hc
    _ = (table.map fun r => (r.exactMaxTicks : ℚ)).sum := by
        congr 1
        apply List.map_congr_left
        intro r hr
        rw [← ledger r hr, cast_sum_map]
    _ = 513889167 := by
        rw [← cast_sum_map table Row.exactMaxTicks,
          _root_.Uniform2754.CarrierStopTable.table_sum]
        norm_num

/-- The same bound in microG (1 tick = 2^-20 microG): about 490.0829 microG. -/
theorem carrier_link_microG (fees : ℕ → ℕ → ℚ) (cells : Row → List Cell)
    (le : CarrierPriceLe I fees cells) (pin : PinConclusion I cells)
    (ledger : Ledger cells) (fp : FeesPos fees) :
    (table.map fun r => ((cells r).map fun c =>
      I.piece (widthIndex r.u) r.q c.j c.m * scale fees r.u r.q).sum).sum / 2 ^ 20 ≤
      513889167 / 2 ^ 20 :=
  div_le_div_of_nonneg_right (carrier_link I fees cells le pin ledger fp) (by positivity)

/-! ### Non-vacuity

The four hypotheses are jointly satisfiable (one cell per row, zero cost, unit fees, every
cell booked through the ordered branch), so `carrier_link` is not vacuous. -/

/-- A trivial interface: zero piece, matrix and price. -/
def zeroInterface : PinInterface where
  piece _ _ _ _ := 0
  matrix _ _ _ _ _ := 0
  matrixLe _ _ _ _ _ _ := le_refl 0
  price _ _ _ _ := 0

/-- One cell per row, off `s = B`, booked at the row value. -/
def oneCell (r : Row) : List Cell := [⟨0, 4, by decide, 0, r.exactMaxTicks, r.exactMaxTicks⟩]

theorem hypotheses_satisfiable :
    CarrierPriceLe zeroInterface (fun _ _ => 1) oneCell ∧
    PinConclusion zeroInterface oneCell ∧ Ledger oneCell ∧ FeesPos (fun _ _ => 1) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro r _ c hc hB
    simp only [oneCell, List.mem_singleton] at hc
    subst hc
    exact absurd hB (by simp [AtB])
  · intro r _ c hc _
    simp only [oneCell, List.mem_singleton] at hc
    subst hc
    right
    exact ⟨le_refl _, by simp [zeroInterface]⟩
  · intro r _ c hc _
    simp only [oneCell, List.mem_singleton] at hc
    subst hc
    exact Or.inl (le_refl _)
  · intro r _
    simp [oneCell, booked]
  · intro _ _
    exact one_pos

end Uniform2754.CarrierLink

#print axioms Uniform2754.CarrierLink.tested.le
#print axioms Uniform2754.CarrierLink.cell_le
#print axioms Uniform2754.CarrierLink.carrier_link
#print axioms Uniform2754.CarrierLink.carrier_link_microG
#print axioms Uniform2754.CarrierLink.hypotheses_satisfiable
