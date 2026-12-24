# D1 gap sheet

The four D1 lines of [`CHAIN_PLAN.md`](../CHAIN_PLAN.md) ("Current mathematical forecast") against what is certified,
in ticks (1 µG = 2^20 ticks). Kept current from the contributors' pushes; regenerate
the per-component CSV with `python3 -I Uniform2754GapSheetD1.py`.

**Room before: 551.3850 µG / change this update: −85.9470 (293 ordered cells re-booked against the generator reference, +86,194,947 ticks = 82.2019 µG: 30 at the reference, 263 at tk'; plus the OrderedSoundLoad 1/128 allowance Δ = 3,927,030 ticks = 3.7451 µG) / room now: 465.4380 µG**

**Rules (Bram):** a line over forecast is reported, not reworked, while the pool room stays positive;
rework only if the room goes negative or a line is off by 10x. Every update starts with the three-part
line above (room before / change this item / room now, in µG), then the detail.

As of 17 December the four lines total 1,011.984820 µG in the forecast. With the FULL shift reading,
CarrierStopEnd comes in 6.818 µG over forecast; that is reported, not reworked, and the room stays
positive (574.5 µG). Nothing is off by 10x. About 24.5 µG is not yet certified by anyone:
13.62 µG of Late loads and 10.92 µG of Omissions.

## The four lines

"Certified" means a Lean check of a table sum or price formula under named hypotheses, unless
marked data.

### Early complete and last endpoints: 499.097791 µG = 523,341,965 ticks

| Component | Forecast | Certified | Diff | Status | Waits on |
|---|---:|---:|---:|---|---|
| Carrier stop, cut dates 1–26 | 513,889,167 | 513,889,167 | 0 | Data; `carrier_price'` proved as a formula, with no numeric link yet to this total | BinBound (Dan); WaveCap outside q 28..73; policy (pinned and accepted, d4022d66d); center pool refinement done in carrier_price_pin (pin-priced centers; PinRoles, PinFallback and PinPools proved on the key index; awaiting a real build on primary's host; known looseness: center lanes at s = B carry an unused bit in PinIndex, so those entries count twice in price); the numeric link |
| of which dates 1–3 | not separable | 13,848 | — | Lean, conditional (`Uniform2754HighLoadEarly*.lean`); replaces the projected 1–3 share | CensusMass (Dan); Large/Join/NarrowSound for 34 misfits; float-rounding check |
| CarrierStopEnd, 27–36 (Dan), FULL shift reading | 9,449,444 | 16,599,016 | +7,149,572 (+6.818 µG, over) | Shift reading settled on FULL; slippage recorded, no rework | Dan's physical bounds |
| Prefix rounding reserve (129 × 26) | 3,354 | — | — | Likely paid, not certified, kept: RepairPhysicalBulk.py:140 prices every stopped-carrier cell 1 + ceil at t = 1..26, so it is most likely inside the 513,889,167 | None (ruling: keep, no work) |

### Early gaps: 482.148838 µG = 505,569,700 ticks

| Component | Forecast | Certified | Diff | Status | Waits on |
|---|---:|---:|---:|---|---|
| 129 gap16 CompactRows | 505,569,700 | 505,569,700 | 0 | Lean table sum only (GapPlan.lean:142); physical GapCover is an unbuilt draft | Physical gap certificate; geometric inputs for the 129 rows |

### Late loads: 18.018398 µG = 18,893,660 ticks

| Component | Forecast | Certified | Diff | Status | Waits on |
|---|---:|---:|---:|---|---|
| 34–36 sizes 7+, class 8 at 34–40, gap at 34 | 4,611,065 | 4,595,983.655 | −15,081.345 (under) | Lean, conditional (OldShare columns 0+1, OldGap); approximate, since the pricing models differ cell by cell | OldProjectedSound; OldGapRunSound |
| 27–33 incomplete | 10,714,076 | — | — | Not certified | — |
| 37–44 guard | 3,568,519 | 3,566,679 (Dan) | — | Dan's `guardTotal` | Dan |

### Omissions, pruning and cushions: 12.719793 µG

| Component | Forecast | Certified | Diff | Status | Waits on |
|---|---:|---:|---:|---|---|
| Carrier exception ticks | 4,114,210 | — | — | Not certified | Bound at population 77 |
| End reserves (Dan) | 1,886,773 | 1,886,773 | 0 | Lean table sum `reserveTotal` | — |
| Pruning (19,828 ticks) and fixed corrections | 0.054809 µG | — | — | Not certified | — |
| Late cushion | 6.942 µG | — | — | Not certified | — |

## Notes

- **Dates 1–3** are treated as replacing the projected 1–3 share already inside the carrier's
  1–26 total. Adding them on top would cost +0.013206 µG.
- **Double-count warning:** Dan's 20,434,767-tick endpoint ledger keeps old columns that this
  forecast replaced (e.g. his 27–33 gap is 286,401 ticks where the forecast has 10,714,076).
  Booking those kept columns on top of Late loads would count the cells twice.
- **Sources:** CHAIN_PLAN.md:48,56; workbook Current C9–C12; RimPostLagInputs.md:10–16;
  Carrier.md:64,70; RimPostLagHigh.md:3,40; uniform2754_chain_room.py:397,400.
