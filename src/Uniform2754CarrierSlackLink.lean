import Uniform2754CarrierLink
import Uniform2754CarrierSlackTable
import Mathlib.Data.Rat.Floor

/-!
# D1 numeric link, closed form with 10% slack: carrier pieces ≤ 624,371,529 ticks

No `sorry`, no axioms beyond the standard ones.

Change: ordered re-booked at ceil(ordered*2049/2048), +189,165 ticks, 0.180 µG; the packer
omitted 2049/2048 (Bulk.py:136 vs :140).  The total moves from 537,987,411 to 538,176,576.

6 class-8 z=0 cells re-booked at tk'=2 (pseudo-z 1/(11/10·scale)), +6 ticks.  The total moves
from 538,176,576 to 538,176,582 (Uniform2754CarrierSlackTable `table_rebooked`); nothing else
here changes.

293 ordered cells re-booked against the generator reference, +86,194,947 ticks, 82.2019 µG: 30
book `ordered2 := reference` on the ordered branch, 263 move to the carrier branch at tk'
(Uniform2754CarrierSlackTable `table_rebooked_ref`, `table_rebooked_tk`).  The total moves from
538,176,582 to 624,371,529.  `cellOk` now allows `ordered2 < tk'` in place of the upper ceiling
half (the 30 reference cells, `table_ceil_off`), so `ordered2_ceil` gives that disjunction as its
second half; only its first half (`Rebook.ge`) is used.

## The closed form (project lead's decisions)

* **Single-s pricing.**  Each cell uses one offered start `s`, its best single source, priced in
  floats at `zSingle` (`zBestSingle`, else `z`, in Uniform2754CarrierStopCells.csv).
* **Slack eps = 1/10.**  The booked cell is `booked' = min(ordered2, tk')` with
  `tk' = 1 + ⌈11/10 * zSingle * scale⌉`, `scale = 2049/2048 * fees[u,q] * 1025 * 1024` and
  `ordered2 = ⌈ordered * 2049/2048⌉`.
  The Lean price only has to satisfy `price ≤ 11/10 * zSingle`; no exact match to the float.
* **Branch rule.**  Ordered branch when `ordered < tk'` (booked `min(ordered2, tk')`, which is
  `ordered2` on the data: `Rebook.cap`); carrier branch otherwise, ties included (booked
  `tk' ≤ ordered ≤ ordered2`).

## What is proved

* `price_scale_le_tk` (generic, no table): `price ≤ 11/10 * z` and `0 < scale` give
  `price * scale ≤ tk' - 1`.  This is the ceiling property only.
* `carrier_slack_link`: for any fees and cells, `CarrierPriceSlack`, `PinConclusion`, `Ledger`
  (each row's `slackTicks` is the sum of its `booked'` cells), `Rebook` (`ordered2` is at least
  `ordered * 2049/2048`, and at most `tk'` on the ordered branch) and `FeesPos` bound the summed
  scaled piece over all carrier cells by 624,371,529 ticks.
* `carrier_slack_link_table`: the same for the concrete 30,186 cells and fees of
  Uniform2754CarrierSlackTable.  There `Ledger`, `Rebook` and `FeesPos` are **theorems**
  (`ledger_table`, `rebook_table`, `feesPos_table`), from the kernel-checked per-cell table: the
  ℚ ceiling `tk' = 1 + ⌈11/10 * zSingle * scale⌉` is derived from the table's integer
  inequalities (`tkSlack_toSlack`).  Only `CarrierPriceSlack` and `PinConclusion` remain
  hypotheses.
* `hypotheses_satisfiable`: all five hypotheses hold together for the concrete cells and fees
  with the zero interface, so the link is not vacuous.

## The cell split (as in Uniform2754CarrierLink)

* `atB` (`s = j`, center lanes counted twice by `PinIndex`): ordered branch only.  The export
  has no such cell (the table checks `s ≠ j` cell by cell), but the branch is kept.
* `offB`: carrier branch (`tk' ≤ ordered` and `price ≤ 11/10 * zSingle`) or ordered branch
  (`ordered < tk'` and `piece * scale ≤ ordered * 2049/2048`).  The side conditions
  `tk' ≤ ordered` / `ordered < tk'` say which value is booked; they are fixed by the data.
  Ties (`ordered = tk'`) take the carrier branch.

## What stays open (hypotheses, never axioms)

1. `CarrierPriceSlack.offB`, carrier branch: `price ≤ 11/10 * zSingle` for the real price
   (numeric mass table `W`), per cell.
2. The ordered branch: `piece * scale ≤ ordered * 2049/2048`, the plain/ordered certificate per
   cell (it implies `piece * scale ≤ ordered2`).
3. `PinConclusion` for the real interface (`carrier_price_pin_index`, with `WaveCap`/`BinBound`).
   Guard-contact cells (`sKind = G`, 213 cells) carry `s = 99`: they have no rolling start, so
   their price must come from the guard fallback, not from `PinDates`.
4. The data itself (`zSingle`, `fee`, `ordered`) is the float generator's export; the kernel
   checks only the arithmetic from it.
-/

namespace Uniform2754.CarrierSlackLink

open Uniform2754.CarrierLink (PinInterface tested scale sum_map_le cast_sum_map)
open Uniform2754.CarrierSlackTable (SRow SCell table cellOk rowOk cellSum cellSum_eq_sum
  rowOk_of_mem table_sum)
open Uniform2754.CarrierStopTable (widthIndex)

/-! ### Cells and the closed-form tick -/

/-- One (t, m) cell: cut `j`, single-source offered start `s`, class `m`, the single-source
float price `z = zSingle`, the plain/ordered cost `ordered` (packer value, without 2049/2048)
and its re-booking `ordered2 = ⌈ordered * 2049/2048⌉`. -/
structure SlackCell where
  j : ℕ
  s : ℕ
  hj : j < 44
  m : Fin 9
  z : ℚ
  ordered : ℕ
  ordered2 : ℕ

/-- The closed-form tick `tk' = 1 + ⌈11/10 * z * scale⌉`. -/
def tkSlack (fees : ℕ → ℕ → ℚ) (r : SRow) (c : SlackCell) : ℕ :=
  1 + (⌈(11 / 10 : ℚ) * c.z * scale fees r.u r.q⌉).toNat

/-- The booked cell `booked' = min(ordered2, tk')`. -/
def bookedSlack (fees : ℕ → ℕ → ℚ) (r : SRow) (c : SlackCell) : ℕ :=
  min c.ordered2 (tkSlack fees r c)

/-- The cell is at `s = B`. -/
def AtB (c : SlackCell) : Prop := c.s = c.j

variable (I : PinInterface)

/-- Carrier branch: `tk'` is booked and the price is within 10% of the single-source float. -/
def CarrierBranch (fees : ℕ → ℕ → ℚ) (r : SRow) (c : SlackCell) : Prop :=
  tkSlack fees r c ≤ c.ordered ∧ I.price (widthIndex r.u) r.q c.j c.s ≤ 11 / 10 * c.z

/-- Ordered branch: `ordered < tk'` (so `min(ordered2, tk')` is booked) and `ordered`, with the
2049/2048 factor of the scale, certifies the piece. -/
def OrderedBranch (fees : ℕ → ℕ → ℚ) (r : SRow) (c : SlackCell) : Prop :=
  c.ordered < tkSlack fees r c ∧
    I.piece (widthIndex r.u) r.q c.j c.m * scale fees r.u r.q ≤ c.ordered * 2049 / 2048

/-! ### The named hypotheses -/

/-- **`CarrierPriceSlack`**: per cell, the price is at most 11/10 of its single-source float
price, or the ordered branch holds; cells at `s = B` take the ordered branch only. -/
structure CarrierPriceSlack (fees : ℕ → ℕ → ℚ) (cells : SRow → List SlackCell) : Prop where
  atB : ∀ r ∈ table, ∀ c ∈ cells r, AtB c → OrderedBranch I fees r c
  offB : ∀ r ∈ table, ∀ c ∈ cells r, ¬ AtB c →
    CarrierBranch I fees r c ∨ OrderedBranch I fees r c

/-- The conclusion of `carrier_price_pin_index` at every cell off `s = B`. -/
def PinConclusion (cells : SRow → List SlackCell) : Prop :=
  ∀ r ∈ table, ∀ c ∈ cells r, ¬ AtB c →
    tested I (widthIndex r.u) r.q c.j c.hj c.m (I.price (widthIndex r.u) r.q c.j c.s)

/-- The new ledger: each row's `slackTicks` is the sum of its `booked'` cells. -/
def Ledger (fees : ℕ → ℕ → ℚ) (cells : SRow → List SlackCell) : Prop :=
  ∀ r ∈ table, ((cells r).map (bookedSlack fees r)).sum = r.slackTicks

/-- The re-booking: `ordered2` is at least `ordered * 2049/2048` (`ge`), and on the ordered
branch (`ordered < tk'`) the cap `tk'` does not cut it (`cap`).  A data fact, kernel-checked for
the concrete table (`rebook_table`). -/
structure Rebook (fees : ℕ → ℕ → ℚ) (cells : SRow → List SlackCell) : Prop where
  ge : ∀ r ∈ table, ∀ c ∈ cells r, (c.ordered : ℚ) * 2049 / 2048 ≤ c.ordered2
  cap : ∀ r ∈ table, ∀ c ∈ cells r, c.ordered < tkSlack fees r c → c.ordered2 ≤ tkSlack fees r c

/-- The fee factor is positive on the 129 rows. -/
def FeesPos (fees : ℕ → ℕ → ℚ) : Prop := ∀ r ∈ table, 0 < fees r.u r.q

/-! ### The ceiling lemma (no table) -/

/-- **Generic.**  `p ≤ 11/10 * z` and `0 < sc` give `p * sc ≤ ⌈11/10 * z * sc⌉.toNat`, i.e.
`p * sc ≤ tk' - 1`. -/
theorem mul_le_ceil {p z sc : ℚ} (hsc : 0 < sc) (h : p ≤ 11 / 10 * z) :
    p * sc ≤ ((⌈(11 / 10 : ℚ) * z * sc⌉).toNat : ℚ) := by
  have h1 : p * sc ≤ 11 / 10 * z * sc := mul_le_mul_of_nonneg_right h hsc.le
  have h2 : (11 / 10 : ℚ) * z * sc ≤ (⌈(11 / 10 : ℚ) * z * sc⌉ : ℚ) := Int.le_ceil _
  have h3 : (⌈(11 / 10 : ℚ) * z * sc⌉ : ℚ) ≤ ((⌈(11 / 10 : ℚ) * z * sc⌉.toNat : ℤ) : ℚ) := by
    exact_mod_cast Int.self_le_toNat _
  have h4 : ((⌈(11 / 10 : ℚ) * z * sc⌉.toNat : ℤ) : ℚ) =
      ((⌈(11 / 10 : ℚ) * z * sc⌉.toNat : ℕ) : ℚ) := by norm_cast
  linarith

/-- **Generic, per cell.**  `price ≤ 11/10 * z` implies `price * scale ≤ tk' - 1`. -/
theorem price_scale_le_tk {fees : ℕ → ℕ → ℚ} {r : SRow} {c : SlackCell} {p : ℚ}
    (hs : 0 < scale fees r.u r.q) (h : p ≤ 11 / 10 * c.z) :
    p * scale fees r.u r.q ≤ (tkSlack fees r c : ℚ) - 1 := by
  have := mul_le_ceil hs h
  rw [tkSlack, Nat.cast_add, Nat.cast_one]; linarith

/-! ### Every row has `3 ≤ q` -/

theorem table_q : table.all (fun r => decide (3 ≤ r.q)) = true := by decide +kernel

theorem three_le_q {r : SRow} (hr : r ∈ table) : 3 ≤ r.q := by
  have h := List.all_eq_true.mp table_q r hr
  simpa using h

/-! ### The link -/

theorem scale_pos {fees : ℕ → ℕ → ℚ} {r : SRow} (h : 0 < fees r.u r.q) :
    0 < scale fees r.u r.q := by
  unfold scale; positivity

/-- **Carrier side of the booking.**  `tk' ≤ ordered` books `tk'` (`ordered ≤ ordered2`). -/
theorem bookedSlack_of_carrier {fees : ℕ → ℕ → ℚ} {cells : SRow → List SlackCell}
    (rb : Rebook fees cells) {r : SRow} (hr : r ∈ table) {c : SlackCell} (hc : c ∈ cells r)
    (hle : tkSlack fees r c ≤ c.ordered) : bookedSlack fees r c = tkSlack fees r c := by
  have h1 := rb.ge r hr c hc
  have h0 : (0 : ℚ) ≤ c.ordered := Nat.cast_nonneg _
  have h2 : (c.ordered : ℚ) ≤ c.ordered2 := by linarith
  have h3 : c.ordered ≤ c.ordered2 := by exact_mod_cast h2
  rw [bookedSlack, min_eq_right (hle.trans h3)]

/-- **Ordered side of the booking.**  `ordered < tk'` books `ordered2 ≥ ordered * 2049/2048`. -/
theorem bookedSlack_of_ordered {fees : ℕ → ℕ → ℚ} {cells : SRow → List SlackCell}
    (rb : Rebook fees cells) {r : SRow} (hr : r ∈ table) {c : SlackCell} (hc : c ∈ cells r)
    (hlt : c.ordered < tkSlack fees r c) :
    (c.ordered : ℚ) * 2049 / 2048 ≤ (bookedSlack fees r c : ℚ) := by
  rw [bookedSlack, min_eq_left (rb.cap r hr c hc hlt)]
  exact rb.ge r hr c hc

/-- **Per cell.**  The piece, in ticks, is at most the booked cell `booked'`. -/
theorem cell_le {fees : ℕ → ℕ → ℚ} {cells : SRow → List SlackCell}
    (le : CarrierPriceSlack I fees cells) (pin : PinConclusion I cells) (fp : FeesPos fees)
    (rb : Rebook fees cells) {r : SRow} (hr : r ∈ table) {c : SlackCell} (hc : c ∈ cells r) :
    I.piece (widthIndex r.u) r.q c.j c.m * scale fees r.u r.q ≤ (bookedSlack fees r c : ℚ) := by
  have hs := scale_pos (fp r hr)
  have ordered_case : OrderedBranch I fees r c →
      I.piece (widthIndex r.u) r.q c.j c.m * scale fees r.u r.q ≤ (bookedSlack fees r c : ℚ) := by
    rintro ⟨hlt, hp⟩
    exact hp.trans (bookedSlack_of_ordered rb hr hc hlt)
  by_cases hB : AtB c
  · exact ordered_case (le.atB r hr c hc hB)
  · rcases le.offB r hr c hc hB with ⟨hle, hprice⟩ | ho
    · have hpiece := (pin r hr c hc hB).le (three_le_q hr)
      have h1 := price_scale_le_tk (r := r) (c := c) hs hprice
      have h2 := mul_le_mul_of_nonneg_right hpiece hs.le
      rw [bookedSlack_of_carrier rb hr hc hle]
      linarith
    · exact ordered_case ho

/-- **The slack link.**  `CarrierPriceSlack` with the conclusion of `carrier_price_pin`, the new
ledger, the re-booking facts and fee positivity bound the summed piece over the carrier cells, in
ticks at the exact Bulk.py scale, by 624,371,529. -/
theorem carrier_slack_link (fees : ℕ → ℕ → ℚ) (cells : SRow → List SlackCell)
    (le : CarrierPriceSlack I fees cells) (pin : PinConclusion I cells)
    (ledger : Ledger fees cells) (rb : Rebook fees cells) (fp : FeesPos fees) :
    (table.map fun r => ((cells r).map fun c =>
      I.piece (widthIndex r.u) r.q c.j c.m * scale fees r.u r.q).sum).sum ≤ 624371529 := by
  calc (table.map fun r => ((cells r).map fun c =>
          I.piece (widthIndex r.u) r.q c.j c.m * scale fees r.u r.q).sum).sum
      ≤ (table.map fun r => ((cells r).map fun c => (bookedSlack fees r c : ℚ)).sum).sum :=
        sum_map_le _ _ _ fun r hr =>
          sum_map_le _ _ _ fun c hc => cell_le I le pin fp rb hr hc
    _ = (table.map fun r => (r.slackTicks : ℚ)).sum := by
        congr 1
        apply List.map_congr_left
        intro r hr
        rw [← ledger r hr, cast_sum_map]
    _ = 624371529 := by
        rw [← cast_sum_map table SRow.slackTicks, table_sum]
        norm_num

/-- The same bound in microG (1 tick = 2^-20 microG): about 595.4471 microG. -/
theorem carrier_slack_link_microG (fees : ℕ → ℕ → ℚ) (cells : SRow → List SlackCell)
    (le : CarrierPriceSlack I fees cells) (pin : PinConclusion I cells)
    (ledger : Ledger fees cells) (rb : Rebook fees cells) (fp : FeesPos fees) :
    (table.map fun r => ((cells r).map fun c =>
      I.piece (widthIndex r.u) r.q c.j c.m * scale fees r.u r.q).sum).sum / 2 ^ 20 ≤
      624371529 / 2 ^ 20 :=
  div_le_div_of_nonneg_right (carrier_slack_link I fees cells le pin ledger rb fp) (by positivity)

/-! ### The concrete cells and fees of the kernel-checked table -/

/-- The fee `(feeNum, feeDen)` of row `(u, q)` (first match; `(1, 1)` off the table). -/
def feePair (u q : ℕ) : ℕ × ℕ :=
  match table.find? (fun r => r.u == u && r.q == q) with
  | some r => (r.feeNum, r.feeDen)
  | none => (1, 1)

/-- The table's fees as a function of `(u, q)`. -/
def tableFees (u q : ℕ) : ℚ := ((feePair u q).1 : ℚ) / (feePair u q).2

theorem feePair_table :
    table.all (fun r => (feePair r.u r.q).1 == r.feeNum && (feePair r.u r.q).2 == r.feeDen) =
      true := by decide +kernel

theorem tableFees_eq {r : SRow} (hr : r ∈ table) :
    tableFees r.u r.q = (r.feeNum : ℚ) / r.feeDen := by
  have h := List.all_eq_true.mp feePair_table r hr
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [tableFees, h.1, h.2]

/-- A table cell as a link cell (`j % 44` and `m % 9` are `j` and `m`: the table checks
`j < 44` and `m < 9`, see `toSlack_j`). -/
def toSlack (c : SCell) : SlackCell where
  j := c.j % 44
  s := c.s
  hj := Nat.mod_lt _ (by decide)
  m := ⟨c.m % 9, Nat.mod_lt _ (by decide)⟩
  z := (c.zNum : ℚ) / c.zDen
  ordered := c.ordered
  ordered2 := c.ordered2

/-- The concrete cells of a row. -/
def tableCells (r : SRow) : List SlackCell := r.cells.map toSlack

theorem cellOk_iff {fN fD : ℕ} {c : SCell} : cellOk fN fD c = true ↔
    0 < c.zDen ∧ 1 ≤ c.tk ∧ c.numA fN ≤ (c.tk - 1) * c.denB fD ∧
    (c.tk = 1 ∨ (c.tk - 2) * c.denB fD < c.numA fN) ∧ c.j < 44 ∧ c.m < 9 ∧ c.s ≠ c.j ∧
    2049 * c.ordered ≤ 2048 * c.ordered2 ∧
    (2048 * (c.ordered2 - 1) < 2049 * c.ordered ∨ c.ordered2 < c.tk) ∧
    (c.tk ≤ c.ordered ∨ c.ordered2 ≤ c.tk) := by
  simp only [cellOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, and_assoc]

/-- The `s ≠ j` field of a checked cell. -/
theorem cellOk_s_ne {fN fD : ℕ} {c : SCell} (h : cellOk fN fD c = true) : c.s ≠ c.j :=
  (cellOk_iff.mp h).2.2.2.2.2.2.1

/-- **`ordered2 = ⌈ordered * 2049/2048⌉` in ℚ** for a checked cell (both halves), except that a
cell booked at the reference has `ordered2 < tk` in place of the upper half. -/
theorem ordered2_ceil {fN fD : ℕ} {c : SCell} (h : cellOk fN fD c = true) :
    (c.ordered : ℚ) * 2049 / 2048 ≤ c.ordered2 ∧
      ((c.ordered2 : ℚ) - 1 < (c.ordered : ℚ) * 2049 / 2048 ∨ c.ordered2 < c.tk) := by
  obtain ⟨-, -, -, -, -, -, -, h1, h2, -⟩ := cellOk_iff.mp h
  have q1 : ((2049 * c.ordered : ℕ) : ℚ) ≤ ((2048 * c.ordered2 : ℕ) : ℚ) := by exact_mod_cast h1
  push_cast at q1
  refine ⟨by linarith, ?_⟩
  rcases h2 with h2 | h2
  · left
    have h2' : 2048 * c.ordered2 < 2049 * c.ordered + 2048 := by omega
    have q2 : ((2048 * c.ordered2 : ℕ) : ℚ) < ((2049 * c.ordered + 2048 : ℕ) : ℚ) := by
      exact_mod_cast h2'
    push_cast at q2
    linarith
  · exact Or.inr h2

theorem toSlack_j {fN fD : ℕ} {c : SCell} (h : cellOk fN fD c = true) : (toSlack c).j = c.j :=
  Nat.mod_eq_of_lt (cellOk_iff.mp h).2.2.2.2.1

/-- Integer form of the ceiling: `A ≤ (tk-1) B` and `(tk = 1 or (tk-2) B < A)` give
`1 + ⌈A / B⌉.toNat = tk`. -/
theorem ceil_of_ineq {A B tk : ℕ} (hB : 0 < B) (h1 : 1 ≤ tk) (hle : A ≤ (tk - 1) * B)
    (hlt : tk = 1 ∨ (tk - 2) * B < A) : 1 + (⌈(A : ℚ) / B⌉).toNat = tk := by
  obtain ⟨n, rfl⟩ : ∃ n, tk = n + 1 := ⟨tk - 1, by omega⟩
  have hBq : (0 : ℚ) < B := by exact_mod_cast hB
  have hc : ⌈(A : ℚ) / B⌉ = (n : ℤ) := by
    rw [Int.ceil_eq_iff]
    constructor
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have : (0 : ℚ) ≤ (A : ℚ) / B := by positivity
        push_cast; linarith
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have hk : k * B < A := by
          rcases hlt with h | h
          · omega
          · have e : k + 1 + 1 - 2 = k := by omega
            rwa [e] at h
        rw [lt_div_iff₀ hBq]
        push_cast
        have : ((k * B : ℕ) : ℚ) < A := by exact_mod_cast hk
        push_cast at this
        linarith
    · rw [div_le_iff₀ hBq]
      have e : n + 1 - 1 = n := by omega
      rw [e] at hle
      have : ((A : ℕ) : ℚ) ≤ ((n * B : ℕ) : ℚ) := by exact_mod_cast hle
      push_cast at this
      push_cast
      linarith
  rw [hc, Int.toNat_natCast]
  omega

/-- **The ℚ ceiling from the table.**  For a kernel-checked cell, the closed-form tick of the
link cell is the table's `tk'`: `1 + ⌈11/10 * zSingle * scale⌉ = tk'`. -/
theorem tkSlack_toSlack {r : SRow} (hr : r ∈ table) (hfD : 0 < r.feeDen) {c : SCell}
    (h : cellOk r.feeNum r.feeDen c = true) : tkSlack tableFees r (toSlack c) = c.tk := by
  obtain ⟨hz, h1, hle, hlt, -⟩ := cellOk_iff.mp h
  have hB : 0 < c.denB r.feeDen := by
    unfold Uniform2754.CarrierSlackTable.SCell.denB
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hz) hfD
  have hzq : (c.zDen : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  have hfq : (r.feeDen : ℚ) ≠ 0 := by exact_mod_cast hfD.ne'
  have hx : (11 / 10 : ℚ) * (toSlack c).z * scale tableFees r.u r.q =
      (c.numA r.feeNum : ℚ) / c.denB r.feeDen := by
    rw [scale, tableFees_eq hr]
    simp only [toSlack, Uniform2754.CarrierSlackTable.SCell.numA,
      Uniform2754.CarrierSlackTable.SCell.denB]
    push_cast
    field_simp
    ring
  rw [tkSlack, hx]
  exact ceil_of_ineq hB h1 hle hlt

theorem feesPos_table : FeesPos tableFees := by
  intro r hr
  have h := rowOk_of_mem hr
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [tableFees_eq hr]
  have h1 : (0 : ℚ) < r.feeNum := by exact_mod_cast h.1.1.1.1
  have h2 : (0 : ℚ) < r.feeDen := by exact_mod_cast h.1.1.1.2
  positivity

/-- **The ledger is a theorem for the concrete table.** -/
theorem ledger_table : Ledger tableFees tableCells := by
  intro r hr
  have h := rowOk_of_mem hr
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨_, hfD⟩, _⟩, hall⟩, hsum⟩ := h
  rw [← hsum, cellSum_eq_sum, tableCells, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  have hc' := List.all_eq_true.mp hall c hc
  show bookedSlack tableFees r (toSlack c) = c.booked
  rw [bookedSlack, tkSlack_toSlack hr hfD hc']
  rfl

/-- **The re-booking facts from the per-cell check**, for any cells that are `toSlack` of
checked cells of their row. -/
theorem rebook_of_cellOk (src : SRow → List SCell)
    (ok : ∀ r ∈ table, ∀ c ∈ src r, cellOk r.feeNum r.feeDen c = true) :
    Rebook tableFees (fun r => (src r).map toSlack) := by
  refine ⟨?_, ?_⟩
  · intro r hr c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact (ordered2_ceil (ok r hr c0 hc0)).1
  · intro r hr c hc hlt
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    have hok := ok r hr c0 hc0
    have h := rowOk_of_mem hr
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [tkSlack_toSlack hr h.1.1.1.2 hok] at hlt ⊢
    obtain ⟨-, -, -, -, -, -, -, -, -, h3⟩ := cellOk_iff.mp hok
    show c0.ordered2 ≤ c0.tk
    have hlt' : c0.ordered < c0.tk := hlt
    omega

/-- **The re-booking facts are a theorem for the concrete table.** -/
theorem rebook_table : Rebook tableFees tableCells :=
  rebook_of_cellOk (fun r => r.cells) fun r hr c hc => by
    have h := rowOk_of_mem hr
    simp only [rowOk, Bool.and_eq_true] at h
    exact List.all_eq_true.mp h.1.2 c hc

/-- **The slack link on the concrete table**: only `CarrierPriceSlack` and `PinConclusion`
remain as hypotheses. -/
theorem carrier_slack_link_table (le : CarrierPriceSlack I tableFees tableCells)
    (pin : PinConclusion I tableCells) :
    (table.map fun r => ((tableCells r).map fun c =>
      I.piece (widthIndex r.u) r.q c.j c.m * scale tableFees r.u r.q).sum).sum ≤ 624371529 :=
  carrier_slack_link I tableFees tableCells le pin ledger_table rebook_table feesPos_table

/-! ### Non-vacuity

All five hypotheses hold together for the concrete cells and fees with the zero interface
(zero piece, matrix and price): every cell takes the carrier branch when `tk' ≤ ordered`
(`0 ≤ 11/10 * zSingle`) and the ordered branch when `ordered < tk'`
(`0 ≤ ordered * 2049/2048`).  So `carrier_slack_link` is not vacuous. -/

open Uniform2754.CarrierLink (zeroInterface) in
theorem hypotheses_satisfiable :
    CarrierPriceSlack zeroInterface tableFees tableCells ∧
    PinConclusion zeroInterface tableCells ∧ Ledger tableFees tableCells ∧
    Rebook tableFees tableCells ∧ FeesPos tableFees := by
  refine ⟨⟨?_, ?_⟩, ?_, ledger_table, rebook_table, feesPos_table⟩
  · intro r hr c hc hB
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    have h := rowOk_of_mem hr
    simp only [rowOk, Bool.and_eq_true] at h
    have hok := List.all_eq_true.mp h.1.2 c0 hc0
    exact absurd (hB.trans (toSlack_j hok)) (cellOk_s_ne hok)
  · intro r _ c hc _
    obtain ⟨c0, -, rfl⟩ := List.mem_map.mp hc
    rcases (Nat.lt_or_ge (toSlack c0).ordered (tkSlack tableFees r (toSlack c0))).symm with h | h
    · left
      refine ⟨h, ?_⟩
      show (0 : ℚ) ≤ 11 / 10 * ((c0.zNum : ℚ) / c0.zDen)
      positivity
    · right
      refine ⟨h, ?_⟩
      show (0 : ℚ) * _ ≤ _
      rw [zero_mul]
      positivity
  · intro r _ c _ _
    exact Or.inl (le_refl _)

end Uniform2754.CarrierSlackLink

#print axioms Uniform2754.CarrierSlackLink.mul_le_ceil
#print axioms Uniform2754.CarrierSlackLink.price_scale_le_tk
#print axioms Uniform2754.CarrierSlackLink.bookedSlack_of_carrier
#print axioms Uniform2754.CarrierSlackLink.bookedSlack_of_ordered
#print axioms Uniform2754.CarrierSlackLink.cell_le
#print axioms Uniform2754.CarrierSlackLink.ordered2_ceil
#print axioms Uniform2754.CarrierSlackLink.rebook_table
#print axioms Uniform2754.CarrierSlackLink.carrier_slack_link
#print axioms Uniform2754.CarrierSlackLink.carrier_slack_link_microG
#print axioms Uniform2754.CarrierSlackLink.tkSlack_toSlack
#print axioms Uniform2754.CarrierSlackLink.ledger_table
#print axioms Uniform2754.CarrierSlackLink.feesPos_table
#print axioms Uniform2754.CarrierSlackLink.carrier_slack_link_table
#print axioms Uniform2754.CarrierSlackLink.hypotheses_satisfiable
