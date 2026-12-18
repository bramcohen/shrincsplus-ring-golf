import Uniform2754CarrierPinClassM
import Uniform2754CarrierClassLink

/-!
# D1 bridge: the real class-aware carrier price as a `ClassInterface`, and `PinAllM` for it

No `sorry`, no `native_decide`.  Not built locally (the real closure is only on the primary
host); checked against a Mathlib-only mock of both sides.

6 class-8 z=0 cells re-booked at tk'=2 (pseudo-z 1/(11/10·scale)), +6 ticks.  The bound of
`carrier_class_link_table_real` moves from 538,176,576 + 4,783 to 538,176,582 + 4,783
(Uniform2754CarrierClassLink).

293 ordered cells re-booked against the generator reference, +86,194,947 ticks: the bound of
`carrier_class_link_table_real` moves from 538,176,582 + 4,783 to 624,371,529 + 4,783
(Uniform2754CarrierClassLink, Uniform2754CarrierSlackTable).

Change: the mass table is keyed by the load, `W : ℕ → ℕ → Census → Shape → ℚ`, read `W n d`
(Uniform2754CarrierWRequest.md §4c): a row of load `n` prices with `W n`.  New:
`pinCellsM_classReal`, `PinCellsM` (Uniform2754CarrierClassLink) at the guard cells' own starts
from `WaveCap` and `BinBound` on the 139 `(n, d)` pairs of `pinPairs` only;
`carrier_class_link_table_real` now takes those hypotheses.  `pinAllM_classReal` is kept (all
rows, all `PinDates` starts, 405 pairs).

## The interface

`classReal W : ClassInterface` (Uniform2754CarrierClassLink) with, for a fixed mass table `W`
keyed by the load (`W n d p σ`),

| field | real object |
|---|---|
| `piece` | `Forest.Physical.piece` (ChainRepairPhysicalClasses.lean:21) |
| `matrix` | `Forest.Physical.matrix` (ChainRepairPhysicalBill.lean:18) |
| `matrixLe` | `Forest.Physical.matrixLe` (ChainRepairPhysicalBill.lean:25) |
| `priceM k n j s m` | `classPrice W k n j s m`: for `j ≤ 35`, the classImage price `priceOn k n n (fun _ => n*64^(n+1)) (pinRate n j s (W n)) (classImage k j s m _)` of Uniform2754CarrierPinClassM |

The field types match the real definitions exactly.  The one mismatch is a side condition:
`classImage` takes a proof of `j ≤ 35` (for `rolesOf`), while `priceM` is total in `j`.  So
`classPrice` is a `dite` on `j ≤ 35`; for `j > 35` it falls back to the class-free price
(`priceOn … univ`, which is `CarrierBridge.price`, `priceOn_le_price`).  That branch is never
reached by `PinAllM` or `PinCellsM`: `DatesOk j s` gives `j ≤ 26` (`classPrice_of_le`).

`CarrierLink.tested (I.atClass m)` unfolds to `Forest.Physical.tested` for this interface
(`tested_classReal`, `Iff.rfl`): same disjunction `matrix ≤ q ∨ piece ≤ q`, same arguments.

## `PinAllM`

`pinAllM_classReal`: for every table row `r` (`k = widthIndex r.u`, `n = r.q`), cut `j`, class
`m` and start `s` with `DatesOk j s`, the conclusion is `carrier_price_pin_index_image k m hn
dates wave g M W bound`, with `hn` from `three_le_q`, `dates` the fields of `DatesOk`.  The
remaining inputs of that theorem are explicit hypotheses, per row as in the carrier closes of
Uniform2754HighLoadCarrierPinClose (`q f` of `WaveCap n q f`, budget `g`, policy `M`):

* `wave : ∀ r ∈ table, WaveCap r.q (q r) (f r)`;
* `bound : ∀ r ∈ table, ∀ s, s % 4 = 0 → s ≤ 36 → ∀ d ∈ CarrierPaid.datesFrom s,
  BinBound (n := r.q) (g r) (q r) (f r) d (M r) (W r.q d)`.

That is 405 `(n, d)` obligations (n = 29..73, d = 0, 4, …, 32).

## `PinCellsM`

`pinCellsM_classReal`: the same conclusion only at each guard cell's own start `(c.j, c.s)` and
class `c.m` off s = 99 (`PinCellsM (classReal W) guardCells`).  Such a start has `DatesOk`
(`guard_dates`), and every date `d ∈ datesFrom c.s` gives a pair `(r.q, d) ∈ pinPairs`
(`datesFromMem`, `guard_pin_pairs`).  So `BinBound` is needed on the 139 pairs only:

* `bound : ∀ r ∈ table, ∀ d, (r.q, d) ∈ pinPairs →
  BinBound (n := r.q) (g r) (q r) (f r) d (M r) (W r.q d)`,

with `pinPairs` = n 29..53 at d = 16..32 and n 54..60 at d = 28, 32, kernel-checked against the
cells in Uniform2754CarrierClassLink (`pinPairs_length`, `pinPairs_cover`, `pinPairs_used`).
`wave` is still needed on every row (the pin theorem takes it at s = 36 too).

`carrier_class_link_table_real` plugs this into `carrier_class_link_table_cells`: the bound
624,371,529 + 4,783 on `Σ piece · scaleU` of the real piece, from `CapPos cap`,
`CarrierPriceSlackM (withGuardM (classReal W) cap) cap tableFees guardCells`, `wave`, `bound`
(on `pinPairs`) and `GuardContactPriceM (classReal W) cap`.  `cap` is still the parameter standing for
`Load.unitCap` (item 4 of Uniform2754CarrierClassLink).  The total restates the conclusion of
`carrier_class_link_table` (after the ordered re-booking); if that total moves, update it here.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierClose
open Rolling Colors CarrierTapePaid

/-! ### The class-aware price -/

/-- **The real class-aware carrier price**, with the load's mass table `W n`: the classImage
price of `carrier_price_pin_index_image` for `j ≤ 35`; the class-free price (all key indices) otherwise
(never used by `PinAllM`, where `j ≤ 26`). -/
def classPrice (W : ℕ → ℕ → Rolling.Census → CarrierAccept.Shape → ℚ) (k : Fin 3) (n j s : ℕ)
    (m : Fin 9) : ℚ :=
  if h : j ≤ 35 then
    Forest.Physical.CarrierBridge.priceOn k n n (fun _ => n*64^(n+1)) (pinRate n j s (W n))
      (classImage k j s m h)
  else
    Forest.Physical.CarrierBridge.priceOn k n n (fun _ => n*64^(n+1)) (pinRate n j s (W n))
      Finset.univ

theorem classPrice_of_le (W : ℕ → ℕ → Rolling.Census → CarrierAccept.Shape → ℚ) {k : Fin 3}
    {n j s : ℕ} {m : Fin 9} (h : j ≤ 35) :
    classPrice W k n j s m =
      Forest.Physical.CarrierBridge.priceOn k n n (fun _ => n*64^(n+1)) (pinRate n j s (W n))
        (classImage k j s m h) :=
  dif_pos h

/-! ### The interface -/

/-- **The real `ClassInterface`** for the mass table `W` (row of load `n` reads `W n`). -/
def classReal (W : ℕ → ℕ → Rolling.Census → CarrierAccept.Shape → ℚ) :
    _root_.Uniform2754.CarrierClassLink.ClassInterface where
  piece := Forest.Physical.piece
  matrix := Forest.Physical.matrix
  matrixLe k n j hi m lo := Forest.Physical.matrixLe (k := k) (n := n) (j := j) lo hi m
  priceM := classPrice W

/-- The interface's `tested` is the real `Forest.Physical.tested`. -/
theorem tested_classReal (W : ℕ → ℕ → Rolling.Census → CarrierAccept.Shape → ℚ) (m : Fin 9)
    {k : Fin 3} {n j : ℕ} {hj : j < 44} {m' : Fin 9} {q : ℚ} :
    _root_.Uniform2754.CarrierLink.tested ((classReal W).atClass m) k n j hj m' q ↔
      Forest.Physical.tested k n j hj m' q :=
  Iff.rfl

/-! ### `PinAllM` -/

/-- **`PinAllM` for the real interface**, from `carrier_price_pin_index_image` at every
`DatesOk` start of every table row.  Its remaining inputs (`WaveCap`, `BinBound` with the
budget `g`, policy `M` and the mass table `W r.q` of the row's load) are hypotheses, per row. -/
theorem pinAllM_classReal (W : ℕ → ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (q f g : _root_.Uniform2754.CarrierSlackTable.SRow → ℕ)
    (M : _root_.Uniform2754.CarrierSlackTable.SRow → Policies)
    (wave : ∀ r ∈ _root_.Uniform2754.CarrierSlackTable.table, WaveCap r.q (q r) (f r))
    (bound : ∀ r ∈ _root_.Uniform2754.CarrierSlackTable.table, ∀ s : ℕ, s % 4 = 0 → s ≤ 36 →
      ∀ d ∈ CarrierPaid.datesFrom s,
        CarrierSupply.BinBound (n := r.q) (g r) (q r) (f r) d (M r) (W r.q d)) :
    _root_.Uniform2754.CarrierClassLink.PinAllM (classReal W) := by
  intro r hr j hj m s d
  have dates : PinDates j s := ⟨d.h26, d.h4, d.hs, d.hB⟩
  have h35 : j ≤ 35 := by have := d.h26; omega
  have hn : 0 < r.q := by
    have := _root_.Uniform2754.CarrierSlackLink.three_le_q hr
    omega
  have t := carrier_price_pin_index_image (_root_.Uniform2754.CarrierStopTable.widthIndex r.u) m
    hn dates (wave r hr) (g r) (M r) (W r.q) (bound r hr s d.h4 d.hs)
  have e : (classReal W).priceM (_root_.Uniform2754.CarrierStopTable.widthIndex r.u) r.q j s m =
      Forest.Physical.CarrierBridge.priceOn (_root_.Uniform2754.CarrierStopTable.widthIndex r.u)
        r.q r.q (fun _ => r.q*64^(r.q+1)) (pinRate r.q j s (W r.q))
        (classImage (_root_.Uniform2754.CarrierStopTable.widthIndex r.u) j s m h35) :=
    classPrice_of_le W h35
  rw [e]
  exact t

/-! ### `PinCellsM` -/

/-- **`PinCellsM` for the real interface**, from `carrier_price_pin_index_image` at each guard
cell's own start off s = 99.  `BinBound` is needed only on the 139 `(n, d)` pairs of `pinPairs`
(the dates those starts read, `guard_pin_pairs`); `WaveCap` on every row. -/
theorem pinCellsM_classReal (W : ℕ → ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (q f g : _root_.Uniform2754.CarrierSlackTable.SRow → ℕ)
    (M : _root_.Uniform2754.CarrierSlackTable.SRow → Policies)
    (wave : ∀ r ∈ _root_.Uniform2754.CarrierSlackTable.table, WaveCap r.q (q r) (f r))
    (bound : ∀ r ∈ _root_.Uniform2754.CarrierSlackTable.table, ∀ d : ℕ,
      (r.q, d) ∈ _root_.Uniform2754.CarrierClassLink.pinPairs →
        CarrierSupply.BinBound (n := r.q) (g r) (q r) (f r) d (M r) (W r.q d)) :
    _root_.Uniform2754.CarrierClassLink.PinCellsM (classReal W)
      _root_.Uniform2754.CarrierGuardCells.guardCells := by
  intro r hr c hc hs
  have hd := _root_.Uniform2754.CarrierClassLink.guard_dates hr hc hs
  have dates : PinDates c.j c.s := ⟨hd.h26, hd.h4, hd.hs, hd.hB⟩
  have h35 : c.j ≤ 35 := by have := hd.h26; omega
  have hn : 0 < r.q := by
    have := _root_.Uniform2754.CarrierSlackLink.three_le_q hr
    omega
  have t := carrier_price_pin_index_image (_root_.Uniform2754.CarrierStopTable.widthIndex r.u) c.m
    hn dates (wave r hr) (g r) (M r) (W r.q) (fun e he => by
      obtain ⟨h1, h2, h3⟩ := CarrierPaid.datesFromMem hd.h4 hd.hs he
      exact bound r hr e (_root_.Uniform2754.CarrierClassLink.guard_pin_pairs hr hc hs h1 h2 h3))
  have e : (classReal W).priceM (_root_.Uniform2754.CarrierStopTable.widthIndex r.u) r.q c.j c.s
      c.m =
      Forest.Physical.CarrierBridge.priceOn (_root_.Uniform2754.CarrierStopTable.widthIndex r.u)
        r.q r.q (fun _ => r.q*64^(r.q+1)) (pinRate r.q c.j c.s (W r.q))
        (classImage (_root_.Uniform2754.CarrierStopTable.widthIndex r.u) c.j c.s c.m h35) :=
    classPrice_of_le W h35
  rw [e]
  exact t

/-! ### The plug-in -/

/-- **`carrier_class_link_table` for the real interface**: on the guard cells, the real
`Σ piece · scaleU` is at most 624,371,529 + 4,783, from the class-aware slack, `WaveCap` and
`BinBound` on the 139 pairs of `pinPairs` (for `PinCellsM`) and the guard contact price. -/
theorem carrier_class_link_table_real (W : ℕ → ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (cap : Fin 3 → ℚ) (hcap : _root_.Uniform2754.CarrierClassLink.CapPos cap)
    (le : _root_.Uniform2754.CarrierClassLink.CarrierPriceSlackM
      (_root_.Uniform2754.CarrierClassLink.withGuardM (classReal W) cap) cap
      _root_.Uniform2754.CarrierSlackLink.tableFees _root_.Uniform2754.CarrierGuardCells.guardCells)
    (q f g : _root_.Uniform2754.CarrierSlackTable.SRow → ℕ)
    (M : _root_.Uniform2754.CarrierSlackTable.SRow → Policies)
    (wave : ∀ r ∈ _root_.Uniform2754.CarrierSlackTable.table, WaveCap r.q (q r) (f r))
    (bound : ∀ r ∈ _root_.Uniform2754.CarrierSlackTable.table, ∀ d : ℕ,
      (r.q, d) ∈ _root_.Uniform2754.CarrierClassLink.pinPairs →
        CarrierSupply.BinBound (n := r.q) (g r) (q r) (f r) d (M r) (W r.q d))
    (contact : _root_.Uniform2754.CarrierClassLink.GuardContactPriceM (classReal W) cap) :
    (_root_.Uniform2754.CarrierSlackTable.table.map fun r =>
      ((_root_.Uniform2754.CarrierGuardCells.guardCells r).map fun c =>
        Forest.Physical.piece (_root_.Uniform2754.CarrierStopTable.widthIndex r.u) r.q c.j c.m *
          _root_.Uniform2754.CarrierClassLink.scaleU _root_.Uniform2754.CarrierSlackLink.tableFees
            cap r.u r.q).sum).sum ≤
      624371529 + 4783 :=
  _root_.Uniform2754.CarrierClassLink.carrier_class_link_table_cells (classReal W) cap hcap le
    (pinCellsM_classReal W q f g M wave bound) contact

#print axioms classPrice_of_le
#print axioms tested_classReal
#print axioms pinAllM_classReal
#print axioms pinCellsM_classReal
#print axioms carrier_class_link_table_real
end Coins.Account.CarrierClose
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
