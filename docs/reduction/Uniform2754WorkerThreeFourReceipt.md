# The four retained layers in the common receipt

> **Walk update.** The terminal input T used below has been superseded. The
> resulting numerical four-layer total needs a new comparison.
> See [Refined Walk bills](Uniform2754WorkerThreeWalkBill2752.md).

**Paper bound on the repaired rate.** Take `ChainRim.guide` and
**F = 1,062.628088447 µG**, before the 0.123 fee. The argument uses the
26 direct witnesses and the paper terminal inequalities below. The
combined Lean build and certification of the terminal rows remain open.
This gives no bound on the posted table with the old no-ticket rule.

## One set of definitions

Use [the repaired sources](https://github.com/bramcohen/shrincsplus-ring-golf/tree/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src)
with `Uniform2754ChainRimWarmSelected` and `Uniform2754ChainWarmProofCompleteWarm`.
Bring in three modules from the 26 December main snapshot,
[BandsPosted](https://github.com/bramcohen/shrincsplus-ring-golf/blob/83e7a517acff156c436bdad75bdaef77724641b4/src/Uniform2754ChainBandsPosted.lean),
[ChainWarmFour](https://github.com/bramcohen/shrincsplus-ring-golf/blob/83e7a517acff156c436bdad75bdaef77724641b4/src/Uniform2752ChainWarmFour.lean)
and [Receipt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/83e7a517acff156c436bdad75bdaef77724641b4/src/Uniform2752Receipt.lean).
The seven direct imports outside these three files match byte for byte
between the snapshots. Rebuild against the repaired definitions, including
the generated dependencies.

**Supply `now` by `Temperature.selected`.** In
[DrawPrecise](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src/Uniform2754OrdinaryHistoryDrawPrecise.lean#L16-L37)
the `none,none` branch of `pairRate` returns `Warm.basicWeight v 1`.
Thus `Current` has the proof `fun _ _ _ => rfl`. The [history proof](Uniform2754WorkerThreeWarm.md#physical-proof)
justifies using that rule before forming the ledger. In particular
`onlyLate` applies `Warm.basic` to the restricted history, and
`Warm.basicLaw` covers the signed point requirement. On the old sources
`.released 6 1 1 false` gives 8 against 4 in units of 1/2048.
Changing only the final quote would leave that discrepancy.

## Direct part

Work in `Adjusted.Tight`. Write `i = q−1` and let `P i` be zero for
loads 1 and 2, then the right side of the following
`Witness (2^500) i` declarations.

| q | Proof |
|---|---|
| 3, 4 | `Bulk.loadThree`, `FourPool.loadFour` |
| 5, 6, 7, 8 | `FiveTightPool.loadFiveTight`, `SixPool.loadSix`, `SevenPool.Packed.loadSeven`, `EightMenu.loadEight` |
| 9 | `Forward.RoundedRates.Direct.Inverse.Frames.AnyLoad.Small.L9.load9` |
| 10–28 | `Bulk.WarmTail.allRemaining i hi` at `proposal i`, or each `Lq.loadq` directly |

Take `delta i = P i − Bulk.groupedCaps i`. The first three entries
vanish. For every q ≥ 4, cancellation gives the exact type required by
`ok` in `Bulk.four_total_of_delta_at`. In billionths of a µG,

```text
Σ P       = 6,334,534,243 + 952,579,650,540 = 958,914,184,783
Σ delta   = 958,914,184,783 − 931,674,851,055 = 27,239,333,728.
```

`Tight.glue` takes the witness for load q at that load in a single policy.
Then `covers`, `planLimit` and `total` give the direct sum in
`direct_le_grouped`. The price uses `Temperature.joint sharedRaw.expand`.
For its physical comparison, `jointValid` uses `selected` and `sharedReady`
on the first three bands, and `naturalChecked` gives `Due` on the rest.
`posted_le_adjusted` and `combinedPrice` give `four_at_natural` with
the 0.123 on both sides of the latter inequality cancelled.

## Terminal part and conclusion

Use [the natural-deck inequalities](Uniform2754WorkerThreeLastWalk.md)
`dutyPrice (naturalDeck gridUnit) ≤ Σ measured ≤ Σ joined` from
`measuredBound` and `joinedBound`. The first two entries vanish. Sum
eight upward-rounded stage prices per width and three widths per load.

| Loads | 3–9 | 10–12 | 13–19 | 20–28 |
|---|---:|---:|---:|---:|
| Billionths of a µG | 36,608,571 | 833,798,375 | 29,230,677,762 | 73,612,818,956 |

For the resulting terminal proof `hT`, apply
`Bulk.four_total_of_delta_at Temperature.selected delta zero ok slack hT`
with `S = 27239333728/10^9` and `T = 103713903664/10^9`.
Multiplying by the positive 10⁶ gives exactly `ReceiptCut.table`.
`ReceiptCut.small` adds 0.123 once, giving **1,062.751088447 µG**
for the retained line. The other five receipt fields remain separate.

For the alternative using `paidJoinedThree`, `paidJoinedFourOnce`
and `paidJoinedFive`, here is the substitution in the first band.
All entries are billionths of a µG. The three width columns are
the [Walk subtotals](Uniform2754WorkerThreeWalk.md).

| Load | Width 16 | Width 32 | Width 64 | Walk sum | Paid bound |
|---|---:|---:|---:|---:|---:|
| 3 | 8 | 6 | 6 | 20 | 350,957,700 |
| 4 | 587 | 36 | 7 | 630 | 54,626,071 |
| 5 | 15,269 | 877 | 10 | 16,156 | 976,935,797 |

The Walk sums for 6–9 are 191,612, 1,393,237, 7,129,420 and
27,877,496. Thus 36,608,571 = 16,806 + 36,591,765.
Replace only 16,806 by 1,382,519,568. The paper terminal
inequalities for loads 6–28 and the full direct argument above
are still required.
This gives T = 105.096406426 and F = **1,064.010591209 µG**.
Both choices fit 951.624 + 117.578906 without asserting 951.624 for
the direct part.

## Replay

From `docs/reduction` with both public commits available locally,
use a fresh directory for the two stage transcripts. The full check
compares all 624 stages with the width totals.

```sh
d=$(mktemp -d)
python3 -IB scripts/Uniform2754WorkerThreeWalk.py $(seq 3 12) > "$d/walk"
python3 -IB scripts/Uniform2754WorkerThreeHighWalk.py $(seq 13 28) > "$d/high"
python3 -IB scripts/Uniform2754WorkerThreeFourReceipt.py --rows "$d/walk" "$d/high"
```

Omit both output paths on the last line for the source-only run.
Each numeric row lists q, P, delta and the two terminal prices.
The script checks declarations and arithmetic. It does not check Lean proofs.
