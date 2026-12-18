import Uniform2754CarrierGuardContact

/-!
# D1 numeric link, class-aware and unit-corrected: carrier pieces ≤ 624,371,529 + 4,783 ticks

No `sorry`, no `native_decide`; data checks are `decide +kernel`.

293 ordered cells re-booked against the generator reference, +86,194,947 ticks (82.2019 µG):
30 book `ordered2 := reference` on the ordered branch, 263 move to the carrier branch at tk'
(Uniform2754CarrierSlackTable `table_rebooked_ref`, `table_rebooked_tk`).  The bounds move from
538,176,582 (+ 4,783) to 624,371,529 (+ 4,783); nothing else here changes (`Rebook` still holds:
ordered * 2049/2048 ≤ reference ≤ tk' on the 30).

6 class-8 z=0 cells re-booked at tk'=2 (pseudo-z 1/(11/10·scale)), +6 ticks.  The cells
(u, q, j, m) = (16,31,1,8), (16,32,1,8), (16,63,0,8), (16,64,0,8), (32,31,0,8), (32,32,0,8)
(Uniform2754CarrierSlackTable `table_rebooked`) leave the zero branch: their `z` is now the
pseudo-z `1 / (11/10 · scale)`, so `tk' = 2`, and with `ordered = 10^50` they take the carrier
branch (`tk' ≤ ordered`, `priceM ≤ 11/10 · z · cap k`), booking `min(ordered2, 2) = 2`.  The
bounds move from 538,176,576 (+ 4,783) to 538,176,582 (+ 4,783); the zero cells from 3,100 to
3,094 (2,922 carrier plus 172 ties).

`PinCellsM` (new): the pin conclusion at each cell's own start only, read at the 139 `(n, d)`
pairs of `pinPairs` (kernel-checked against the cells: `pinPairs_length`, `pinPairs_cover`,
`pinPairs_used`); `carrier_class_link_table_cells` is the main bound from it.

Change: ordered re-booked at ceil(ordered*2049/2048), +189,165 ticks, 0.180 µG; the packer
omitted 2049/2048 (Bulk.py:136 vs :140).  The bounds move from 537,987,411 (+ 4,783) to
538,176,576 (+ 4,783).  `OrderedBranchM` now reads `ordered < tk'` and
`piece * scaleU ≤ ordered * 2049/2048`; the booked cell is `min(ordered2, tk')` with
`ordered2 = ⌈ordered * 2049/2048⌉`, so `ordered2` enters the booked bound through `Rebook`
(`ordered * 2049/2048 ≤ ordered2`, and `ordered2 ≤ tk'` on the ordered branch, both
kernel-checked: `rebook_table`, `rebook_guard`).

## Why: the class

`PinInterface.price` (Uniform2754CarrierLink) takes (k, n, j, s) and no class, but each cell's
single-source float charge `z` is per class `m`, and within one (u, q, j, s) group `z` varies by up
to about 3·10^8 across `m` (Uniform2754CarrierSlackPlan.md §3).  So `CarrierBranch`
(`price k q j s ≤ 11/10 * z`) cannot hold for the real price at every class.  The project lead's
ruling:

* the price carries `m`: `priceM k n j s m`;
* the carrier branch is restated per (k, q, j, s, m) against that class's `z`;
* a third branch, `ZeroBranch` (`z = 0` and piece ≤ 0 in ticks), covers the 3,094 cells with
  `z = 0` (2,922 carrier cells plus 172 ties), where `tk' = 1` and `booked' = min(ordered2, 1)`;
* the booking does not change with the class: the same `tableFees`, `guardCells`, `tkSlack`,
  `bookedSlack`, and the same totals 624,371,529 (`tableCells`) and 624,371,529 + 4,783
  (`guardCells`).

## Why: the units (correction of the earlier statements)

`piece`, `matrix` and the Lean price already carry `Load.unitCap k` (e.g. `matrix = Load.unitCap k
* avg …`, ChainRepairPhysicalBill.lean:18), and the CSV fee is also `unitCap · commonPrice`.  The
earlier statements (Uniform2754CarrierLink, ...SlackLink, ...GuardCells, ...GuardContact)
multiplied `piece` by `scale = 2049/2048 · fee · 1025 · 1024`, a unitCap-inclusive scale, so
`piece * scale` counted unitCap twice, and `price ≤ 11/10 * z` compared a unitCap-inclusive
price with the unitCap-free float `z` (and `GuardContactPrice` likewise compared `piece` with the
unitCap-free fallback `zG`).  This file corrects that, without editing those files:

* `scaleU fees cap u q = 2049/2048 · (fee / cap k) · 1025 · 1024`, `k = widthIndex u`, counts
  unitCap once.  `cap : Fin 3 → ℚ` is a parameter standing for `Load.unitCap` (not importable in
  this Mathlib-only chain), with `CapPos cap : ∀ k, 0 < cap k`.
* the carrier branch is `priceM … m ≤ 11/10 · z · cap k`, which is
  `priceM · scaleU ≤ 11/10 · z · scale`, so the existing ceiling lemma `price_scale_le_tk`
  applies unchanged (to `priceM / cap k`);
* the ordered and zero branches, and the main bound, use `Σ piece · scaleU`;
* the guard fallback enters as `cap k · guardPrice u q` (in `withGuardM` and
  `GuardContactPriceM`).

Data check (offline, exact rationals, `unitCap` as in Uniform2754HighLoadEarlyProjectedCheck.py
from Alias29Slim.lean): on all 129 rows, `fee / unitCap(width)` is a dyadic rational, i.e. the fee
is `unitCap · commonPrice` with a dyadic `commonPrice`; no row fails.

## How `ClassInterface` relates to `PinInterface`

`ClassInterface` is standalone: the same `piece`, `matrix`, `matrixLe` (same types) and
`priceM : Fin 3 → ℕ → ℕ → ℕ → Fin 9 → ℚ`.

* `ClassInterface.atClass I m : PinInterface` freezes the class: price `priceM · · · · m`.  `tested`
  (and `tested.le`) of Uniform2754CarrierLink read only `piece` and `matrix`, so
  `tested (I.atClass m)` is the existing `tested`, reused as is.
* `PinInterface.toClass I : ClassInterface` is the embedding (`priceM` ignores `m`).  At
  `cap = 1` (where `scaleU = scale`) the old hypotheses imply the new ones (`slack_toClass_one`,
  `contact_toClass_one`); `pinConclusion_toClass` and `pinAll_toClass` hold for any cap.

## What is proved

* `cell_leM`, `carrier_class_link`: for any fees, positive caps and cells, `CarrierPriceSlackM`,
  `PinConclusionM`, the SlackLink `Ledger`, `Rebook` and `FeesPos` bound `Σ piece · scaleU` by
  624,371,529.  `carrier_class_link_slack_table`: the same on `tableCells` (`ledger_table`,
  `rebook_table`, `feesPos_table`).
* `carrier_class_link_table` (**main**): on the cells of `carrier_guard_contact_link_set`
  (`guardCells`), with the 129 guard cells left at s = 99 priced through the class-aware,
  unit-corrected `withGuardM`, the inputs `CarrierPriceSlackM (withGuardM I cap)`, `PinAllM I`
  and `GuardContactPriceM I cap` bound `Σ piece · scaleU` by 624,371,529 + 4,783.
  `carrier_class_link_table_pin` is the same from `PinConclusionM (withGuardM I cap) guardCells`.
* `carrier_class_link_table_cells`: the same from `PinCellsM I guardCells` (the pin conclusion at
  each cell's own start off s = 99) instead of `PinAllM I`; `pinCellsM_of_pinAllM` shows it is
  weaker.  `pinPairs` lists the 139 `(n, d)` pairs (load, block date) that those starts read the
  mass table at (n = 29..53 at d = 16..32, n = 54..60 at d = 28, 32); `pinPairs_cover` and
  `pinPairs_used` check by `decide +kernel` that the guard cells off s = 99 need exactly these,
  and `guard_pin_pairs` is the form the real `pinCellsM_classReal` uses.
* `tkSlack_of_z_zero`, `bookedSlack_of_z_zero`: `z = 0` gives `tk' = 1`, `booked' = min(ordered2, 1)`.
* `table_zero_cells`, `patched_zero_cells` (kernel): 3,094 cells have `zNum = 0`, 2,922 with
  `tk' < ordered` and 172 with `tk' = ordered`, each with `tk' = 1`; the same after re-pointing.
* `hypotheses_satisfiable`: for every positive cap, the three inputs of
  `carrier_class_link_table` hold together for `zeroClass`, so it is not vacuous.

## What stays open (hypotheses)

1. `CarrierBranchM`: the real class-aware price ≤ 11/10 · z(m) · unitCap k, per cell.
2. `OrderedBranchM` / `ZeroBranch`: `piece · scaleU ≤ ordered · 2049/2048` (on `ordered < tk'`;
   it implies `piece · scaleU ≤ ordered2`), resp. `piece · scaleU ≤ 0`.
3. `PinAllM` (class-aware `carrier_price_pin_index` at every PinDates start; or `PinCellsM`, at
   the cells' own starts only) and
   `GuardContactPriceM` (`unitCap k · zG` accepted by `tested` at cut 25, class 8).
4. `cap = Load.unitCap`: instantiate `cap` with the real `Load.unitCap` (positive) when plugging in.
-/

namespace Uniform2754.CarrierClassLink

open Uniform2754.CarrierLink (PinInterface tested scale sum_map_le cast_sum_map)
open Uniform2754.CarrierSlackTable (SRow SCell table)
open Uniform2754.CarrierSlackLink (SlackCell AtB tkSlack bookedSlack CarrierPriceSlack
  PinConclusion Ledger FeesPos price_scale_le_tk three_le_q scale_pos tableFees tableCells
  ledger_table feesPos_table toSlack_j cellOk_iff Rebook rebook_table bookedSlack_of_carrier
  bookedSlack_of_ordered cellOk_s_ne)
open Uniform2754.CarrierStopTable (widthIndex)
open Uniform2754.CarrierGuardCells (patchedCells guardCells PinAll DatesOk datesOk
  table_patch_dates rowBooked guard_booked_sum patch_cellOk rebook_guard)
open Uniform2754.CarrierGuardContact (guardPrices guardPrice GuardContactPrice widthOf
  widthOf_row guardPrice_eq guardPrice_nonneg guard_lookup guard_cell tested_mono)

/-! ### The unit-corrected tick scale -/

/-- Positive unit caps (stands for `Load.unitCap`). -/
def CapPos (cap : Fin 3 → ℚ) : Prop := ∀ k, 0 < cap k

/-- The tick scale with unitCap counted once:
`2049/2048 · (fee / unitCap k) · 1025 · 1024`, `k = widthIndex u`. -/
def scaleU (fees : ℕ → ℕ → ℚ) (cap : Fin 3 → ℚ) (u q : ℕ) : ℚ :=
  2049 / 2048 * (fees u q / cap (widthIndex u)) * 1025 * 1024

theorem scaleU_eq (fees : ℕ → ℕ → ℚ) (cap : Fin 3 → ℚ) (u q : ℕ) :
    scaleU fees cap u q = scale fees u q / cap (widthIndex u) := by
  unfold scaleU scale; ring

theorem scaleU_one (fees : ℕ → ℕ → ℚ) (u q : ℕ) :
    scaleU fees (fun _ => 1) u q = scale fees u q := by
  rw [scaleU_eq, div_one]

theorem scaleU_pos {fees : ℕ → ℕ → ℚ} {cap : Fin 3 → ℚ} (hc : CapPos cap) {r : SRow}
    (h : 0 < fees r.u r.q) : 0 < scaleU fees cap r.u r.q := by
  rw [scaleU_eq]; exact div_pos (scale_pos h) (hc _)

/-! ### The class-aware interface -/

/-- `PinInterface` with a class-aware price `priceM k n j s m`. -/
structure ClassInterface where
  piece : Fin 3 → ℕ → ℕ → Fin 9 → ℚ
  matrix : (k : Fin 3) → (n j : ℕ) → j < 44 → Fin 9 → ℚ
  matrixLe : ∀ (k : Fin 3) (n j : ℕ) (hi : j < 44) (m : Fin 9),
    3 ≤ n → piece k n j m ≤ matrix k n j hi m
  priceM : Fin 3 → ℕ → ℕ → ℕ → Fin 9 → ℚ

/-- The `PinInterface` of class `m`: same piece and matrix, price `priceM · · · · m`. -/
def ClassInterface.atClass (I : ClassInterface) (m : Fin 9) : PinInterface where
  piece := I.piece
  matrix := I.matrix
  matrixLe := I.matrixLe
  price k n j s := I.priceM k n j s m

/-- The embedding: a class-free price is a class-aware price that ignores `m`. -/
def _root_.Uniform2754.CarrierLink.PinInterface.toClass (I : PinInterface) : ClassInterface where
  piece := I.piece
  matrix := I.matrix
  matrixLe := I.matrixLe
  priceM k n j s _ := I.price k n j s

/-- The zero class interface. -/
def zeroClass : ClassInterface where
  piece _ _ _ _ := 0
  matrix _ _ _ _ _ := 0
  matrixLe _ _ _ _ _ _ := le_refl 0
  priceM _ _ _ _ _ := 0

variable (I : ClassInterface) (cap : Fin 3 → ℚ)

/-! ### The three branches and the named hypotheses -/

/-- **Carrier branch, per class, unitCap-inclusive**: `tk'` is booked and the class-`m` price is
within 10% of `z · unitCap k`, `z` the cell's own (class `c.m`) unitCap-free float charge. -/
def CarrierBranchM (fees : ℕ → ℕ → ℚ) (r : SRow) (c : SlackCell) : Prop :=
  tkSlack fees r c ≤ c.ordered ∧
    I.priceM (widthIndex r.u) r.q c.j c.s c.m ≤ 11 / 10 * c.z * cap (widthIndex r.u)

/-- Ordered branch: `ordered < tk'` (so `min(ordered2, tk')` is booked) and `ordered`, with the
2049/2048 factor of the scale, certifies the piece in ticks at `scaleU` (OrderedSound-early).
With `ordered2 ≥ ordered * 2049/2048` it gives `piece * scaleU ≤ ordered2`. -/
def OrderedBranchM (fees : ℕ → ℕ → ℚ) (r : SRow) (c : SlackCell) : Prop :=
  c.ordered < tkSlack fees r c ∧
    I.piece (widthIndex r.u) r.q c.j c.m * scaleU fees cap r.u r.q ≤ c.ordered * 2049 / 2048

/-- **Zero branch**: the cell has `z = 0` (so `tk' = 1` and `booked' = min(ordered2, 1)`) and its
piece is at most 0 in ticks. -/
def ZeroBranch (fees : ℕ → ℕ → ℚ) (r : SRow) (c : SlackCell) : Prop :=
  c.z = 0 ∧ I.piece (widthIndex r.u) r.q c.j c.m * scaleU fees cap r.u r.q ≤ 0

/-- **`CarrierPriceSlackM`**: cells at `s = B` take the ordered branch; every other cell takes the
per-class carrier branch, the ordered branch or the zero branch. -/
structure CarrierPriceSlackM (fees : ℕ → ℕ → ℚ) (cells : SRow → List SlackCell) : Prop where
  atB : ∀ r ∈ table, ∀ c ∈ cells r, AtB c → OrderedBranchM I cap fees r c
  offB : ∀ r ∈ table, ∀ c ∈ cells r, ¬ AtB c →
    CarrierBranchM I cap fees r c ∨ OrderedBranchM I cap fees r c ∨ ZeroBranch I cap fees r c

/-- **`PinConclusionM`**: the class-aware conclusion of `carrier_price_pin_index` at every cell
off `s = B`, at the cell's own class. -/
def PinConclusionM (cells : SRow → List SlackCell) : Prop :=
  ∀ r ∈ table, ∀ c ∈ cells r, ¬ AtB c →
    tested (I.atClass c.m) (widthIndex r.u) r.q c.j c.hj c.m
      (I.priceM (widthIndex r.u) r.q c.j c.s c.m)

/-- **`PinAllM`**: the class-aware conclusion at every PinDates start of every table row. -/
def PinAllM : Prop :=
  ∀ r ∈ table, ∀ (j : ℕ) (hj : j < 44) (m : Fin 9) (s : ℕ), DatesOk j s →
    tested (I.atClass m) (widthIndex r.u) r.q j hj m (I.priceM (widthIndex r.u) r.q j s m)

/-- **`PinCellsM`**: the class-aware conclusion of `carrier_price_pin_index` at each cell's own
start `(c.j, c.s)` and class `c.m`, for the cells off s = 99 (the cells at s = 99 are priced by
the guard fallback).  `PinAllM` restricted to the starts the cells use; it mirrors
`PinConclusionM`. -/
def PinCellsM (cells : SRow → List SlackCell) : Prop :=
  ∀ r ∈ table, ∀ c ∈ cells r, c.s ≠ 99 →
    tested (I.atClass c.m) (widthIndex r.u) r.q c.j c.hj c.m
      (I.priceM (widthIndex r.u) r.q c.j c.s c.m)

/-- **`GuardContactPriceM`**: at each of the 129 loads, the unitCap-inclusive fallback price
`unitCap k · zG` is accepted by `tested` at cut 25, class 8. -/
def GuardContactPriceM : Prop :=
  ∀ g ∈ guardPrices, tested (I.atClass 8) (widthIndex g.u) g.q 25 (by decide) 8
    (cap (widthIndex g.u) * guardPrice g.u g.q)

/-! ### The embedding -/

section toClass
variable (J : PinInterface)

/-- At `cap = 1` (`scaleU = scale`), the old `CarrierPriceSlack` gives the new one. -/
theorem slack_toClass_one {fees : ℕ → ℕ → ℚ} {cells : SRow → List SlackCell}
    (h : CarrierPriceSlack J fees cells) : CarrierPriceSlackM J.toClass (fun _ => 1) fees cells := by
  refine ⟨fun r hr c hc hB => ?_, fun r hr c hc hB => ?_⟩
  · obtain ⟨h1, h2⟩ := h.atB r hr c hc hB
    exact ⟨h1, by rw [scaleU_one]; exact h2⟩
  · rcases h.offB r hr c hc hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by rw [mul_one]; exact h2⟩
    · exact Or.inr (Or.inl ⟨h1, by rw [scaleU_one]; exact h2⟩)

theorem pinConclusion_toClass {cells : SRow → List SlackCell} (h : PinConclusion J cells) :
    PinConclusionM J.toClass cells := h

theorem pinAll_toClass (h : PinAll J) : PinAllM J.toClass := h

theorem contact_toClass_one (h : GuardContactPrice J) :
    GuardContactPriceM J.toClass (fun _ => 1) := by
  intro g hg
  exact tested_mono (h g hg) (le_of_eq (one_mul _).symm)

end toClass

/-! ### The zero branch -/

theorem tkSlack_of_z_zero {fees : ℕ → ℕ → ℚ} {r : SRow} {c : SlackCell} (h : c.z = 0) :
    tkSlack fees r c = 1 := by
  simp [tkSlack, h]

theorem bookedSlack_of_z_zero {fees : ℕ → ℕ → ℚ} {r : SRow} {c : SlackCell} (h : c.z = 0) :
    bookedSlack fees r c = min c.ordered2 1 := by
  rw [bookedSlack, tkSlack_of_z_zero h]

/-! ### The link -/

/-- **Per cell.**  The piece, in ticks at `scaleU`, is at most the booked cell `booked'`. -/
theorem cell_leM {fees : ℕ → ℕ → ℚ} {cells : SRow → List SlackCell} (hcap : CapPos cap)
    (le : CarrierPriceSlackM I cap fees cells) (pin : PinConclusionM I cells) (fp : FeesPos fees)
    (rb : Rebook fees cells) {r : SRow} (hr : r ∈ table) {c : SlackCell} (hc : c ∈ cells r) :
    I.piece (widthIndex r.u) r.q c.j c.m * scaleU fees cap r.u r.q ≤
      (bookedSlack fees r c : ℚ) := by
  have hs := scale_pos (fp r hr)
  have hsU := scaleU_pos hcap (fp r hr)
  have ordered_case : OrderedBranchM I cap fees r c →
      I.piece (widthIndex r.u) r.q c.j c.m * scaleU fees cap r.u r.q ≤
        (bookedSlack fees r c : ℚ) := by
    rintro ⟨hlt, hp⟩
    exact hp.trans (bookedSlack_of_ordered rb hr hc hlt)
  by_cases hB : AtB c
  · exact ordered_case (le.atB r hr c hc hB)
  · rcases le.offB r hr c hc hB with ⟨hle, hprice⟩ | ho | ⟨_, hz⟩
    · have hpiece : I.piece (widthIndex r.u) r.q c.j c.m ≤
          I.priceM (widthIndex r.u) r.q c.j c.s c.m := (pin r hr c hc hB).le (three_le_q hr)
      have hp' : I.priceM (widthIndex r.u) r.q c.j c.s c.m / cap (widthIndex r.u) ≤
          11 / 10 * c.z := by
        rw [div_le_iff₀ (hcap _)]; exact hprice
      have h1 := price_scale_le_tk (r := r) (c := c) hs hp'
      have h2 := mul_le_mul_of_nonneg_right hpiece hsU.le
      have e : I.priceM (widthIndex r.u) r.q c.j c.s c.m * scaleU fees cap r.u r.q =
          I.priceM (widthIndex r.u) r.q c.j c.s c.m / cap (widthIndex r.u) * scale fees r.u r.q := by
        rw [scaleU_eq]; ring
      rw [bookedSlack_of_carrier rb hr hc hle]
      linarith
    · exact ordered_case ho
    · exact hz.trans (Nat.cast_nonneg _)

/-- **The class-aware link**, for any fees, positive caps and cells with the SlackLink ledger and
re-booking facts. -/
theorem carrier_class_link (fees : ℕ → ℕ → ℚ) (cells : SRow → List SlackCell) (hcap : CapPos cap)
    (le : CarrierPriceSlackM I cap fees cells) (pin : PinConclusionM I cells)
    (ledger : Ledger fees cells) (rb : Rebook fees cells) (fp : FeesPos fees) :
    (table.map fun r => ((cells r).map fun c =>
      I.piece (widthIndex r.u) r.q c.j c.m * scaleU fees cap r.u r.q).sum).sum ≤ 624371529 := by
  calc (table.map fun r => ((cells r).map fun c =>
          I.piece (widthIndex r.u) r.q c.j c.m * scaleU fees cap r.u r.q).sum).sum
      ≤ (table.map fun r => ((cells r).map fun c => (bookedSlack fees r c : ℚ)).sum).sum :=
        sum_map_le _ _ _ fun r hr =>
          sum_map_le _ _ _ fun c hc => cell_leM I cap hcap le pin fp rb hr hc
    _ = (table.map fun r => (r.slackTicks : ℚ)).sum := by
        congr 1
        apply List.map_congr_left
        intro r hr
        rw [← ledger r hr, cast_sum_map]
    _ = 624371529 := by
        rw [← cast_sum_map table SRow.slackTicks, Uniform2754.CarrierSlackTable.table_sum]
        norm_num

/-- The class-aware link on the concrete slack table (`tableCells`, no guard re-pointing). -/
theorem carrier_class_link_slack_table (hcap : CapPos cap)
    (le : CarrierPriceSlackM I cap tableFees tableCells) (pin : PinConclusionM I tableCells) :
    (table.map fun r => ((tableCells r).map fun c =>
      I.piece (widthIndex r.u) r.q c.j c.m * scaleU tableFees cap r.u r.q).sum).sum ≤
      624371529 :=
  carrier_class_link I cap tableFees tableCells hcap le pin ledger_table rebook_table
    feesPos_table

/-- **The class-aware link on the guard cells**, from `PinConclusionM` directly. -/
theorem carrier_class_link_table_pin (hcap : CapPos cap)
    (le : CarrierPriceSlackM I cap tableFees guardCells) (pin : PinConclusionM I guardCells) :
    (table.map fun r => ((guardCells r).map fun c =>
      I.piece (widthIndex r.u) r.q c.j c.m * scaleU tableFees cap r.u r.q).sum).sum ≤
      624371529 + 4783 := by
  calc (table.map fun r => ((guardCells r).map fun c =>
          I.piece (widthIndex r.u) r.q c.j c.m * scaleU tableFees cap r.u r.q).sum).sum
      ≤ (table.map fun r => ((guardCells r).map fun c =>
          (bookedSlack tableFees r c : ℚ)).sum).sum :=
        sum_map_le _ _ _ fun r hr =>
          sum_map_le _ _ _ fun c hc => cell_leM I cap hcap le pin feesPos_table rebook_guard hr hc
    _ = (table.map fun r => (rowBooked r : ℚ)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro r _
        rw [rowBooked, cast_sum_map]
    _ = 624371529 + 4783 := by
        rw [← cast_sum_map table rowBooked, guard_booked_sum]
        norm_num

/-! ### The class-aware, unit-corrected guard price -/

/-- `I` with the class-8 price at (j, s) = (25, 99) set to the unitCap-inclusive fallback price
`cap k · guardPrice`. -/
def withGuardM : ClassInterface where
  piece := I.piece
  matrix := I.matrix
  matrixLe := I.matrixLe
  priceM k n j s m :=
    if j = 25 ∧ s = 99 ∧ m = 8 then cap k * guardPrice (widthOf k) n else I.priceM k n j s m

theorem withGuardM_guard (k : Fin 3) (n : ℕ) :
    (withGuardM I cap).priceM k n 25 99 8 = cap k * guardPrice (widthOf k) n := by
  dsimp only [withGuardM]
  exact if_pos ⟨rfl, rfl, rfl⟩

theorem withGuardM_of_ne {k : Fin 3} {n j s : ℕ} {m : Fin 9} (h : s ≠ 99) :
    (withGuardM I cap).priceM k n j s m = I.priceM k n j s m := by
  dsimp only [withGuardM]
  exact if_neg fun hh => h hh.2.1

/-- A patched cell off s = 99 has `DatesOk j s` (the fields of `PinDates`). -/
theorem guard_dates {r : SRow} (hr : r ∈ table) {c : SlackCell} (hc : c ∈ guardCells r)
    (hs : c.s ≠ 99) : DatesOk c.j c.s := by
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  have hd := List.all_eq_true.mp (List.all_eq_true.mp table_patch_dates r hr) c0 hc0
  have hs0 : c0.s ≠ 99 := hs
  simp only [hs0, datesOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    false_and, false_or] at hd
  obtain ⟨⟨⟨h26, h4⟩, hs36⟩, hB⟩ := hd
  have hj : c0.j % 44 ≤ c0.j := Nat.mod_le _ _
  exact ⟨by show c0.j % 44 ≤ 26; omega, h4, hs36, by show c0.j % 44 ≤ c0.s; omega⟩

/-- `PinAllM` gives `PinCellsM` on the patched cells: every start off s = 99 is `DatesOk`. -/
theorem pinCellsM_of_pinAllM (pin : PinAllM I) : PinCellsM I guardCells :=
  fun r hr c hc hs => pin r hr c.j c.hj c.m c.s (guard_dates hr hc hs)

/-- `PinCellsM` and `GuardContactPriceM` give `PinConclusionM` for `withGuardM I cap` on the
patched cells: the 129 cells at s = 99 through the fallback price, all others at their own start. -/
theorem pinConclusionM_withGuard_cells (pin : PinCellsM I guardCells)
    (contact : GuardContactPriceM I cap) : PinConclusionM (withGuardM I cap) guardCells := by
  intro r hr c hc _
  by_cases hs : c.s = 99
  · obtain ⟨g, hmem, hu, hq, hj, hm⟩ := guard_cell hr hc hs
    have t := contact g hmem
    rw [hu, hq] at t
    cases c with
    | mk j s hj' m z o o2 =>
      simp only at hj hm hs ⊢
      subst hj hm hs
      rw [withGuardM_guard, widthOf_row hr]
      exact t
  · rw [withGuardM_of_ne I cap hs]
    exact pin r hr c hc hs

/-- `PinAllM` and `GuardContactPriceM` give `PinConclusionM` for `withGuardM I cap` on the patched
cells: the 129 cells at s = 99 through the fallback price, all others through PinDates. -/
theorem pinConclusionM_withGuard (pin : PinAllM I) (contact : GuardContactPriceM I cap) :
    PinConclusionM (withGuardM I cap) guardCells :=
  pinConclusionM_withGuard_cells I cap (pinCellsM_of_pinAllM I pin) contact

/-- **`carrier_class_link_table`** (main).  On the cells of `carrier_guard_contact_link_set`,
`CarrierPriceSlackM` (for the interface with the class-8 s = 99 price set to the fallback price
`cap k · zG`), `PinAllM` and `GuardContactPriceM` bound `Σ piece · scaleU` (unitCap counted once)
of `I` by 624,371,529 + 4,783. -/
theorem carrier_class_link_table (hcap : CapPos cap)
    (le : CarrierPriceSlackM (withGuardM I cap) cap tableFees guardCells)
    (pin : PinAllM I) (contact : GuardContactPriceM I cap) :
    (table.map fun r => ((guardCells r).map fun c =>
      I.piece (widthIndex r.u) r.q c.j c.m * scaleU tableFees cap r.u r.q).sum).sum ≤
      624371529 + 4783 :=
  carrier_class_link_table_pin (withGuardM I cap) cap hcap le
    (pinConclusionM_withGuard I cap pin contact)

/-- **`carrier_class_link_table_cells`**: `carrier_class_link_table` from `PinCellsM` (the pin
conclusion at each guard cell's own start off s = 99) instead of `PinAllM`. -/
theorem carrier_class_link_table_cells (hcap : CapPos cap)
    (le : CarrierPriceSlackM (withGuardM I cap) cap tableFees guardCells)
    (pin : PinCellsM I guardCells) (contact : GuardContactPriceM I cap) :
    (table.map fun r => ((guardCells r).map fun c =>
      I.piece (widthIndex r.u) r.q c.j c.m * scaleU tableFees cap r.u r.q).sum).sum ≤
      624371529 + 4783 :=
  carrier_class_link_table_pin (withGuardM I cap) cap hcap le
    (pinConclusionM_withGuard_cells I cap pin contact)

/-! ### The `(n, d)` pairs at which the cells' own starts read `W` -/

/-- The aligned block dates `d ≤ 32` with `s ≤ d`: `CarrierPaid.datesFrom s` for `s % 4 = 0`,
`s ≤ 36` (`datesFromMem`: `s ≤ d`, `d + 4 ≤ 36`, `d % 4 = 0`). -/
def datesFromN (s : ℕ) : List ℕ := ((List.range 9).map (4 * ·)).filter fun d => decide (s ≤ d)

/-- **The 139 `(n, d)` pairs** (load `n = r.q`, block date `d`) at which the guard cells' own
starts read the mass table: a cell at `s < 36` reads `W n d` at `d ∈ datesFrom s` (`s, s+4, …,
32`); cells at s = 36 (no dates) and s = 99 (guard fallback) read none.  n = 29..53 at
d = 16, 20, 24, 28, 32 (125 pairs) and n = 54..60 at d = 28, 32 (14 pairs). -/
def pinPairs : List (ℕ × ℕ) := [
  (29, 16), (29, 20), (29, 24), (29, 28), (29, 32), (30, 16), (30, 20), (30, 24), (30, 28), (30, 32),
  (31, 16), (31, 20), (31, 24), (31, 28), (31, 32), (32, 16), (32, 20), (32, 24), (32, 28), (32, 32),
  (33, 16), (33, 20), (33, 24), (33, 28), (33, 32), (34, 16), (34, 20), (34, 24), (34, 28), (34, 32),
  (35, 16), (35, 20), (35, 24), (35, 28), (35, 32), (36, 16), (36, 20), (36, 24), (36, 28), (36, 32),
  (37, 16), (37, 20), (37, 24), (37, 28), (37, 32), (38, 16), (38, 20), (38, 24), (38, 28), (38, 32),
  (39, 16), (39, 20), (39, 24), (39, 28), (39, 32), (40, 16), (40, 20), (40, 24), (40, 28), (40, 32),
  (41, 16), (41, 20), (41, 24), (41, 28), (41, 32), (42, 16), (42, 20), (42, 24), (42, 28), (42, 32),
  (43, 16), (43, 20), (43, 24), (43, 28), (43, 32), (44, 16), (44, 20), (44, 24), (44, 28), (44, 32),
  (45, 16), (45, 20), (45, 24), (45, 28), (45, 32), (46, 16), (46, 20), (46, 24), (46, 28), (46, 32),
  (47, 16), (47, 20), (47, 24), (47, 28), (47, 32), (48, 16), (48, 20), (48, 24), (48, 28), (48, 32),
  (49, 16), (49, 20), (49, 24), (49, 28), (49, 32), (50, 16), (50, 20), (50, 24), (50, 28), (50, 32),
  (51, 16), (51, 20), (51, 24), (51, 28), (51, 32), (52, 16), (52, 20), (52, 24), (52, 28), (52, 32),
  (53, 16), (53, 20), (53, 24), (53, 28), (53, 32), (54, 28), (54, 32), (55, 28), (55, 32), (56, 28),
  (56, 32), (57, 28), (57, 32), (58, 28), (58, 32), (59, 28), (59, 32), (60, 28), (60, 32)]

/-- 139 distinct pairs, each at an aligned date `d ≤ 32`. -/
theorem pinPairs_length : pinPairs.length = 139 ∧ pinPairs.Nodup ∧
    pinPairs.all (fun p => p.2 % 4 == 0 && decide (p.2 ≤ 32)) = true := by
  decide +kernel

/-- **Cover**: every guard cell off s = 99 reads `W` only at pairs of `pinPairs`. -/
theorem pinPairs_cover : table.all (fun r => (patchedCells r).all fun c =>
    c.s == 99 || (datesFromN c.s).all fun d => decide ((r.q, d) ∈ pinPairs)) = true := by
  decide +kernel

/-- **Tight**: every pair of `pinPairs` is read by some guard cell off s = 99 (a cell of a row with
load `n` and start `s ≤ d`). -/
theorem pinPairs_used : pinPairs.all (fun p => table.any fun r => r.q == p.1 &&
    (patchedCells r).any fun c => c.s != 99 && decide (c.s ≤ p.2)) = true := by
  decide +kernel

theorem mem_datesFromN {s d : ℕ} (h1 : s ≤ d) (h2 : d + 4 ≤ 36) (h3 : d % 4 = 0) :
    d ∈ datesFromN s := by
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d / 4, List.mem_range.mpr (by omega), ?_⟩,
    decide_eq_true h1⟩
  show 4 * (d / 4) = d
  omega

/-- **`guard_pin_pairs`**: a guard cell off s = 99 at start `s` reads `W` at `(r.q, d)` only for
pairs of `pinPairs` (`d` an aligned date with `s ≤ d ≤ 32`, as `datesFromMem` gives). -/
theorem guard_pin_pairs {r : SRow} (hr : r ∈ table) {c : SlackCell} (hc : c ∈ guardCells r)
    (hs : c.s ≠ 99) {d : ℕ} (h1 : c.s ≤ d) (h2 : d + 4 ≤ 36) (h3 : d % 4 = 0) :
    (r.q, d) ∈ pinPairs := by
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  have h := List.all_eq_true.mp (List.all_eq_true.mp pinPairs_cover r hr) c0 hc0
  have hs0 : c0.s ≠ 99 := hs
  have hd : d ∈ datesFromN c0.s := mem_datesFromN h1 h2 h3
  simp only [Bool.or_eq_true, beq_iff_eq, hs0, false_or, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h d hd

/-! ### Zero-z cells: kernel data facts -/

/-- **The z = 0 cells of the slack table**: 3,094 cells have `zNum = 0` (3,100 before the 6
class-8 cells were re-booked at tk' = 2), 2,922 with `tk' < ordered` (carrier) and 172 with
`tk' = ordered` (tie), none with `ordered < tk'`; every one of them has `tk' = 1`. -/
theorem table_zero_cells :
    (table.map fun r => (r.cells.filter fun c => c.zNum == 0).length).sum = 3094 ∧
    (table.map fun r => (r.cells.filter fun c => c.zNum == 0 && decide (c.tk < c.ordered)).length).sum
      = 2922 ∧
    (table.map fun r => (r.cells.filter fun c => c.zNum == 0 && c.tk == c.ordered).length).sum
      = 172 ∧
    table.all (fun r => r.cells.all fun c => c.zNum != 0 || c.tk == 1) = true := by
  decide +kernel

/-- The same after the guard re-pointing: 3,094 cells with `zNum = 0`, each with `tk' = 1`. -/
theorem patched_zero_cells :
    (table.map fun r => ((patchedCells r).filter fun c => c.zNum == 0).length).sum = 3094 ∧
    table.all (fun r => (patchedCells r).all fun c => c.zNum != 0 || c.tk == 1) = true := by
  decide +kernel

/-! ### Non-vacuity -/

theorem z_nonneg {r : SRow} {c : SlackCell} (hc : c ∈ guardCells r) : 0 ≤ c.z := by
  obtain ⟨c0, -, rfl⟩ := List.mem_map.mp hc
  show (0 : ℚ) ≤ (c0.zNum : ℚ) / c0.zDen
  positivity

theorem slackM_withGuard_zero (hcap : CapPos cap) :
    CarrierPriceSlackM (withGuardM zeroClass cap) cap tableFees guardCells := by
  refine ⟨?_, ?_⟩
  · intro r hr c hc hB
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc0
    have hok := patch_cellOk hr hc1
    exact absurd (hB.trans (toSlack_j hok)) (cellOk_s_ne hok)
  · intro r hr c hc _
    have hk := hcap (widthIndex r.u)
    rcases (Nat.lt_or_ge c.ordered (tkSlack tableFees r c)).symm with h | h
    · left
      refine ⟨h, ?_⟩
      by_cases hs : c.s = 99
      · obtain ⟨_, _, _, _, hj, hm⟩ := guard_cell hr hc hs
        obtain ⟨g, hg, hz⟩ := guard_lookup hr hc hs
        rw [hj, hs, hm, withGuardM_guard, widthOf_row hr, guardPrice_eq hg, hz]
        have : (0 : ℚ) ≤ (g.num : ℚ) / g.den := by positivity
        nlinarith
      · rw [withGuardM_of_ne zeroClass cap hs]
        show (0 : ℚ) ≤ 11 / 10 * c.z * cap (widthIndex r.u)
        exact mul_nonneg (mul_nonneg (by norm_num) (z_nonneg hc)) hk.le
    · right; left
      refine ⟨h, ?_⟩
      show (0 : ℚ) * _ ≤ _
      rw [zero_mul]
      positivity

theorem pinAllM_zero : PinAllM zeroClass := fun _ _ _ _ _ _ _ => Or.inl (le_refl _)

theorem contactM_zero (hcap : CapPos cap) : GuardContactPriceM zeroClass cap :=
  fun g _ => Or.inl (show (0 : ℚ) ≤ cap (widthIndex g.u) * guardPrice g.u g.q from
    mul_nonneg (hcap _).le (guardPrice_nonneg _ _))

/-- **Non-vacuity**: for every positive cap, the three inputs of `carrier_class_link_table` hold
together for the zero class interface. -/
theorem hypotheses_satisfiable (hcap : CapPos cap) :
    CarrierPriceSlackM (withGuardM zeroClass cap) cap tableFees guardCells ∧
    PinAllM zeroClass ∧ GuardContactPriceM zeroClass cap :=
  ⟨slackM_withGuard_zero cap hcap, pinAllM_zero, contactM_zero cap hcap⟩

end Uniform2754.CarrierClassLink

#print axioms Uniform2754.CarrierClassLink.scaleU_eq
#print axioms Uniform2754.CarrierClassLink.slack_toClass_one
#print axioms Uniform2754.CarrierClassLink.pinConclusion_toClass
#print axioms Uniform2754.CarrierClassLink.pinAll_toClass
#print axioms Uniform2754.CarrierClassLink.contact_toClass_one
#print axioms Uniform2754.CarrierClassLink.tkSlack_of_z_zero
#print axioms Uniform2754.CarrierClassLink.bookedSlack_of_z_zero
#print axioms Uniform2754.CarrierClassLink.cell_leM
#print axioms Uniform2754.CarrierClassLink.carrier_class_link
#print axioms Uniform2754.CarrierClassLink.carrier_class_link_slack_table
#print axioms Uniform2754.CarrierClassLink.carrier_class_link_table_pin
#print axioms Uniform2754.CarrierClassLink.guard_dates
#print axioms Uniform2754.CarrierClassLink.pinConclusionM_withGuard
#print axioms Uniform2754.CarrierClassLink.carrier_class_link_table
#print axioms Uniform2754.CarrierClassLink.pinCellsM_of_pinAllM
#print axioms Uniform2754.CarrierClassLink.pinConclusionM_withGuard_cells
#print axioms Uniform2754.CarrierClassLink.carrier_class_link_table_cells
#print axioms Uniform2754.CarrierClassLink.pinPairs_length
#print axioms Uniform2754.CarrierClassLink.pinPairs_cover
#print axioms Uniform2754.CarrierClassLink.pinPairs_used
#print axioms Uniform2754.CarrierClassLink.guard_pin_pairs
#print axioms Uniform2754.CarrierClassLink.table_zero_cells
#print axioms Uniform2754.CarrierClassLink.patched_zero_cells
#print axioms Uniform2754.CarrierClassLink.hypotheses_satisfiable
