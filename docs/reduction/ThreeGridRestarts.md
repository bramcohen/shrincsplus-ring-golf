# Positive restarts at the cut at 8

All 32 unaligned cells that exceeded booking in [Screen](ThreeGridScreen.md) are included here. The other 16 are aligned at date 7. Each row below covers all eight unaligned cells at dates 4, 5 and 6, including every eligible restart length and extra marker. Units are μG. **These estimates do not close the early rows.** They include more histories than Screen and do not imply that a booking increase is necessary.

Run `python3 -I -B docs/reduction/scripts/three_grid_restarts.py` with the [Pairs](ThreeGridPairs.md) toolchain. Default row 6. Pass row numbers 0 through 10 to select other rows. Columns give row, date, width, booking, before, after and the successive subtotals of after for e=0 up to 7−date.

Before uses grade-zero far 2/1024, generation-one far and middle 6/1024, and the original encoded near price. After uses the [single-site](ThreeGridSlots.md) and [half near](ThreeGridNearCredit.md) proposals. The middle two price columns below partition the last column.

| Row | Booked | Before | After, e=0 | After, e>0 | After, total |
|---:|---:|---:|---:|---:|---:|
| 0 | 7.6293945e-06 | 1.0213488e-05 | 1.9148644e-06 | 1.2580692e-07 | 2.0406713e-06 |
| 1 | 3.6239624e-05 | 0.00047083929 | 8.1972978e-05 | 1.745785e-05 | 9.9430829e-05 |
| 2 | 0.0004119873 | 0.0068644991 | 0.0011467954 | 0.00036350418 | 0.0015102996 |
| 3 | 0.0030126572 | 0.055868735 | 0.0090223421 | 0.0037078267 | 0.012730169 |
| 4 | 0.015275002 | 0.3079985 | 0.048208216 | 0.024193949 | 0.072402165 |
| 5 | 0.058436394 | 1.2711927 | 0.19309179 | 0.11402083 | 0.30711262 |
| 6 | 0.17972565 | 4.1614667 | 0.61314092 | 0.41717998 | 1.0303209 |
| 7 | 0.45518494 | 11.255818 | 1.6078488 | 1.2403704 | 2.8482192 |
| 8 | 0.98981094 | 25.848644 | 3.5794701 | 3.0881001 | 6.6675702 |
| 9 | 1.8711414 | 51.572236 | 6.901458 | 6.620219 | 13.521677 |
| 10 | 3.1646109 | 91.35469 | 11.757705 | 12.489094 | 24.246799 |

The largest two individual excesses in Screen are row 6 at width 32. Date 6 gives 0.03851023 plus 0.01872779 at e=1, against 0.01259804. Date 5 gives 0.02813735 plus 0.01755356 and 0.00823700 at e=1 and 2, against 0.00833893. Even the e=0 term of this calculation exceeds booking in both cases.

## Conditional upper calculation

Use the [seven changes](ThreeGridChanges.md) and the same account comparisons as [date 11](ThreeGridJ11.md), translated to the actual marker date. The Stored later bounds depend on gaps from that date. The final Window premise starts at date 26 and does not apply here. Retain B for every named role, since this cut is unaligned. Use the scale 1/2 policy at the full degree row+5.

Set t=j+1, w=16·2^k and F=7−k. Choose the three named roles at the start. A marker lands at t or t+1, within eight steps of origin. An equal owner cannot reach it. The eligible generations give w·2^h ≥ 2048 at each marker site h. A uniform owner and h-bit prefix give at most 1/2048 per site. Use the [marker geometry](ThreeGridUpper.md) before the miss and the projected records afterwards. No three-role label supplies a required original pass. The ordered multiplicity is (row+4)(row+3)(row+2).

The carrier starts centered at t. The grant divided by its prescribed-prefix denominator is two for both near generations, since 8−t≥1. The forced near turn costs a half for idle. At generation g the encoded mass at t instead costs up to 2^g times the marker site mass, giving 2^(g+1)/512 before and 2^g/512 after the price change. Average the visible carrier turn over the independent target turn at t after taking uniform marker bounds. All inner sign relations involve target bits strictly before t.

Word zero requires four direct passes. There is no alignment from a different owner or outer contact before F≥5. An exit in that word cannot reactivate by 8. In word four take a direct miss at j, and if e>0 another at j+e. Demand direct service between the two and skip the remaining tests. For e=0 demand direct service throughout the restart. Before j use the positive expansion of [Pairs](ThreeGridPairs.md) with fee 13·4/(2·1920) per selected inner. All aliases are within this word, so no deferred tests remain. Include the carrier as a single separate linear factor in the rank average. Keep the complete joint word law, including on the two misses.

For initially different labels use p(v)=ceil(w·2^v/2049)/((w−1)·2^v) from F onward. At settlement distinguish three cold classes.

| Class | Ordinary active rates |
|---|---|
| Unused different owner | p(8) plus the sum of p(v)/512 from F through 7 in each lane |
| Word-zero exit | 1/512 in A and B, 1/1536 in C and D |
| Word-four exit | zero in A, 1/512 in B and C, 1/1536 in D |

Use idle one throughout. The first class enlarges the last-outer range. Earlier exits can use the copied departure suffix of Reserved, since the cut is at most seven turns later. Keeping A at release 4 is an enlargement.

## Pricing the extra once

Every positive e here requires an extra. Select one cold label by its class multiplicity and remove it from ordinary settlement. Even counting the carrier enlarges this sum. For generation a the extra site is h=t+e+a. Use [the extra geometry](ThreeGridPooledPrices.md). It is cold at 8, cannot supply further direct activity after its marker and needs at least nine turns from any preceding release. For an unused different owner take p(h). For a first-word exit allow h≥10 and for a last-word exit h≥14, using 1/512 for either. Multiply the site bound by the atom fraction for idle and additionally by 3·2^a/1024 for an active lane. This covers grade zero and a possible grade one below generation. Divide D by three since the extra date is at most 7. No A deletion is imposed on this label. A selected outer only increases a subsequent appointment by at most four, already included above.

Finally split the named roles among idle, B, C and D. Divide D by three, pay the final lane factorials once, and use the unrestricted table at 8. Mesh operations on the positive sums round upward. These are paper estimates conditional on the physical comparisons, with no Lean certification.
