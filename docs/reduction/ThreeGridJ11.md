# Date 11 at width 16

**With the original opening prices, row 10 is open.** The booking is 4.406728745 μG from [tripleWord](../../scripts/three_rows_estimate.py). The comparison below reads that entry directly. Under the proposed prices the restricted estimate is 2.241139 μG and the upper calculation is 11.963433 μG. The actual proof price could be far above the booking.

Run `python3 -I -B docs/reduction/scripts/three_grid_j11.py` with the [Pairs](ThreeGridPairs.md) toolchain. The default is row 10. Pass row numbers 0 through 10 to select other rows. Use `--directed` separately for the row 10 degree-ten calculation.

### Optional first-use prices

Run `python3 -I -B docs/reduction/scripts/three_grid_j11.py --first-use` for row 10, or append row numbers from 0 through 10. This runs the [first-use checker](Uniform2754WorkerThreeFirstUse.md) with the date-11 matrices and suffix tables. Following the checks it prints the row, booking, conservative and refined charges, then both differences from booking, in ticks of 2⁻³² μG.

Both conditional prices fit all eleven rows. Row 10 uses 18,370,352,733 ticks conservatively or 18,138,091,452 with the last-outer refinement against 18,926,755,840 booked. This requires the new opening inequality and the joint target average before `byGrid`. The original comparison below keeps its original opening rule.

### Original prices

| Prices | Directed μG | Upper calculation μG |
|---|---:|---:|
| Historical Six | 5.951196389 | |
| Include grade-zero far 2/1024 | 6.651508246 | 35.406436903 |
| Also single-site far and middle | 3.366945606 | 17.907588247 |
| Also half near | 2.241138786 | 11.963433086 |

The directed column recomputes [Six](ThreeGridSix.md) with the displayed active prices on its original restricted direct histories. This is a comparison of proof charges. The upper calculation assumes the seven changes, [single-site prices](ThreeGridSlots.md) and [near credit](ThreeGridNearCredit.md) with the aligned date translated from 27 to 11. It uses the same relative lags, a longer terminal horizon and a date below the sleep threshold. This is a paper estimate conditional on those comparisons. No Lean implementation is claimed.

## Where to look

The following runs modify just the indicated lane choice in the last upper calculation. They overlap. They are diagnostic omissions without an argument for deleting any of these paths.

| Omission | Remaining μG |
|---|---:|
| D from unused different owners only | 2.274307327 |
| D from named roles only | 4.730690642 |
| D from all labels | 0.347392962 |

The first experiment is the `unused D` branch in [price](scripts/three_grid_j11.py). Let p(v)=prim(v) in Pairs. For each remaining unused different owner, include idle at one and an active option in each lane at

    p(12) + (p(7)+…+p(11))/512.

The first term is 31/61440. This is a fresh peak with no D discount. The rest allows the last outer and retains the full 1/512 before any discount. Selected outers use the separate insertion charge. In particular the unused class refers to labels without a retained ordinary activation. It can include labels charged for selected outers.

## Recurrence

Use the three words starting at 0, 4 and 8. The last slot is a miss, the carrier is centered at 12 and all shapes have only the zero restart. Use the [Reserved](ThreeGridReserved.md) sign half and coarse multiplier four throughout, with thirteen outer options even on smaller rows. Do not apply the untouched idle correction or track an outer here. No exceptional singleton return is possible by site 11.

* At 4 sample the three names. A live label is too close to reach a marker. Pay p(12) for an initially different owner, also covering p(13). For departures at 1 through 4 use factors 1, 2, 2, 0 in units of 1/2048, the translated unit-release entries in Pairs. All first-word departures are unit releases. Divide by the number of unordered triples, then multiply by the ordered count once in settlement.
* Only different owners enter at word 4. Word 8 also allows first-word departures at twice the base. A unit departure needs at least ten turns. Later releases cannot return. Price the remaining first-word departures by 2054/2²⁰ in A and 1030/2²⁰ elsewhere, the young bounds from Reserved with D enlarged to C.
* For releases at 5 through 7 charge 1/512 in A and B, 1/1536 in C and D. For releases at 8 through 12 deny A and charge 1/512 in B and C and 1/1536 in D. The lane start dates are 12, 16, 20 and 24. Retain the idle option.
* The named roles allow B, C and D with the D discount. Multiply lane factorials once. Roll the scale 1/2 policy at degree row+5 through the entire suffix. At 12 require at least as many late marks as named B assignments. All mesh rounding in the upper recurrence is upward.
