# D1 interval replay bottleneck

Trim prices the history at **1,798.639720 μG**. Sharing 16 consecutive starts and rounding previous endpoints up to the end of a group of eight gives a conditional alternative at **1,840.406493 μG**. Relative to the same baseline the projected room is **477.678282 μG**. The latter still looks too expensive to check directly.

## Computation

For each of the 510 long and 216 short parameter sets, split possible starts on each side into consecutive groups of 16. Start zero uses the empty path. Within a group, let m be the final start on that side, g be length minus one for the earlier side or length for the later side. For each endpoint s from 1 through m, exactly one tile ends there, with left endpoint a = max(0, s − 2 lowbit(s)). Its price p(s) is the maximum over the group's starts of the physical price in GapPoolGrid.gridFee. The four exponent cases and six prices can use separate arrays. The right side uses reflected coordinates.

Define b = max(0,a−g), k = 8 ceil(b/8). Begin with C(0,0)=1. For each s keep C(s,d) at d=s and at positive multiples of eight below s. Values for d≤b are zero. The cumulative test for the remaining entries is

    C(s,d) ≥ p(s) × sum over b ≤ r < d of C(r, min(r,k)).

Use one running sum through the row. The required side result at endpoint s is C(s,s). Multiply the earlier-side result at y by the later-side result at 2048−length−y, then multiply by the grid base and sum over all y. The Lean proofs for this recurrence run through GapSparseArrival, GapSparseUnique, GapSparseTarget, GapSparseTables and GapSparseOctets. GapSparseGrid.bundle connects the two sides. The executable recurrence and physical tile prices still need validation.

| Starts per group | Directional replays | Tile weights | Running-sum updates | Stored row results with octets |
|---:|---:|---:|---:|---:|
| 1 | 2,944,836 | 2,987,961,588 | 84,235,042,434 | 13,107,741,720 |
| 16 | 184,704 | 189,445,956 | 5,354,046,738 | 832,626,300 |
| 32 | 92,544 | 95,842,116 | 2,719,933,710 | 422,647,974 |
| 64 | 46,464 | 49,037,124 | 1,405,140,492 | 217,939,326 |

These are counts for the entire proposed menu with separate left and right passes. Compute the last column by accumulating 1 + floor((s−1)/8) − floor(b/8) over endpoints. The 832.6M count includes 685.5M for long gaps and 147.1M for short ones. With 16 starts and groups of 16 previous endpoints the count falls to 509.5M. With 32 it falls to 348.1M. The effect of those changes on the total needs measuring. The table excludes the prefix over age classes and production of p(s).

## Kernel measurement

Run in a clean directory after generating the Trim archive. The first command shares starts and rounds endpoints. The second replays the forecast, and the last two emit stand-alone Lean test files for the real length-seven rate 0.014, tilt 4.5, price zero, earlier side through 1024.

```sh
python3 -B Uniform2754ChainRepairCluster.py /tmp/ageRound16 /tmp/ageTrim 16 --round8
python3 -B Uniform2754ChainRepairTrim.py apply /tmp/ageRound16 /tmp/ageMix/lossfull /tmp/ageRound16Cost
python3 -B Uniform2754ChainRepairMixBudget.py /tmp/ageRound16Cost/menuvisit5_28_32_36_40.csv Uniform2754ChainRepairGapRoundPlan.lean --round8
python3 -B Uniform2754ChainRepairOctetPilot.py /tmp/ageRound16 128
python3 -B Uniform2754ChainRepairOctetPilot.py /tmp/ageRound16 1024
```

The two pilots use packed 112-bit input records, 80 fractional bits in tile prices and 448 fractional bits in cumulative prices. Both passed decide +kernel with no axioms. These are throughput tests. Floating input accuracy and the correspondence of the executable with the physical interval theorem are outside the tests.

| Endpoints | Updates | Outputs incl root | Wall seconds | CPU seconds | Peak RSS GiB | Source bytes |
|---:|---:|---:|---:|---:|---:|---:|
| 128 | 1,602 | 308 | 2.572 | 1.236 | 0.449 | 4,565 |
| 1,024 | 16,304 | 2,929 | 4.693 | 4.015 | 0.898 | 29,656 |

Subtracting the smaller control gives roughly 189 μs per update. Applying this to all 5.35B updates projects roughly 281 CPU-hours. A full machine replay has not been measured. Even the optimistic target of all 20 CPU-hours requires under 13.45 μs per update. A 2 CPU-hour allocation requires 1.35 μs, about 140× faster. The tests import only Init. Budget for shared imports, safety checks, and physical weight generation separately.

At 28 hex characters per literal record, storing 189,445,956 inputs would require 5.30 GB of source. Storing every result at even 448 bits would require 46.6 GB before formatting. Process groups independently and derive coefficients in Lean. A format limited to six 256-bit constants per parameter set plus one 512-bit aggregate per set would require about 0.37 MB in hexadecimal. This is an engineering target rather than a measured full source size.

## Promising alternatives

1. Compute upper bounds on short lengths 3 through 6 with the existing paired method where possible. Select which lengths and tilt options really need geometric prices before replay. Delete x options that never minimize a retained suffix. Several of the six prices can drop out if the final census uses degree zero. This is a reduction in parameter sets, independent of all other options.
2. Increase both group sizes adaptively. The key lengths are 7, 8, 9 and 10. On length seven alone, nearby groups of 32 inflate representative grids by 21–24%, but groups of 64 inflate them 1.8–3.6× and groups of 128 can be catastrophic. Try 32 first and grow more aggressively on unimportant lengths. Combine this with previous-endpoint bins of 16. Use the same upward-rounding proof as in GapSparseOctets with the constant changed.
3. Exploit that each tile has one price for every d in a row. Form the whole vector of cumulative unweighted sums first. Multiply a packed vector by the single tile price with guard bits, then use lane-wise ceiling and shifts. Avoid repeated List traversal and per-input divisions by powers of two. Savings in forming sums will matter more than multiplication alone.
4. The largest structural opportunity is the price mask. A tile's correction to its base rate depends on the overlap of a translated interval with the selected slots. Most corrections vanish. Compute a common lower-resolution pass with corrections bounded by a spatial envelope, then retain exceptional regions where a local update is essential. A universal maximum for every position is far too loose. Measure this on lengths 7 to 10 before implementing a proof.
5. A larger mathematical change could bypass these full histories. Use the inequality with a coarse grid envelope only where the weighted contribution is small, and the sharper finite calculation on the few expensive length and rate combinations. Any bypass must still bound all starting positions, the two sides, and the residual path sum. The largest unknown cost outside the pilot is deriving tile prices including their physical overlaps.

No measured optimization currently demonstrates that the full D1 recurrence fits the competition time budget.
