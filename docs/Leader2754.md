# Moving the target to 2,753 bytes

**Current recommendation.** The [unchanged-FTS pilot](Uniform2753Frozen.md) supersedes the changed final block below. The earlier figures document the search.

[Last 2,755 claim](https://github.com/Layr-Labs/shrincs.golf/blob/e8a9b9f2/submission/claim.json) · [First 2,754 claim](https://github.com/Layr-Labs/shrincs.golf/blob/1070f52b/submission/claim.json) · [Current claim](https://github.com/Layr-Labs/shrincs.golf/blob/7f158394/submission/claim.json) · [Parameters](https://github.com/Layr-Labs/shrincs.golf/blob/7f158394/submission/ShrincsGolfCandidate/Match/SkelParams.lean#L511-L535)

The first 2,754 entry is 1070f52b. The next accepted entry, 7f158394, keeps the wire parameters and lowers the program count A from 969,064 to 378,568. The prior 2,755 entry is e8a9b9f2. The 2,753 target allows 2,258 verification calls and 550,600 cycles. Continue checking the shared lower-block work. The 2,754 workbook remains the baseline until a replacement passes all the price calculations.

## Where the byte came from

| Change versus e8a9b9f2 | Bits saved |
|---|---:|
| Path stream and node remainders together | 6.290969 |
| Salt length from 92 to 91 | 1.000000 |
| Fifth nonce radix from 5 to 3 | 0.736966 |
| Top remainder from 524 to 510 | 0.039070 |
| Four changed high carry digits | −0.067859 |
| Total | 7.999145 |

The old layout uses 20,792 fixed bits plus a 1,248-bit tail. The new one uses 20,829 fixed bits plus a 1,203-bit tail. The five intermediate bits moved into the chain fields. Counting these as a separate gain would double count them. Odd factors in the [matching moduli](https://github.com/Layr-Labs/shrincs.golf/blob/7f158394/submission/ShrincsGolfCandidate/Match/SkelParams.lean#L58-L94) reduce the path's high digits by 39.290969 bits, paying for a 33-bit longer stream. [Four permutations](https://github.com/Layr-Labs/shrincs.golf/blob/7f158394/submission/ShrincsGolfCandidate/Match/SkelCodec.lean#L245-L309) share one set of radices. The 91-bit salt also changes traversal to a variable stride modulo 2^91 − 45. Shortening the salt alone does not establish the corresponding bound.

The [three-tier folding schedule](https://github.com/Layr-Labs/shrincs.golf/blob/7f158394/submission/ShrincsGolfCandidate/S54F/Fold.lean#L18-L100) and selective width reductions improve the count of usable words. The first four cut counts are 1,2,1,0. The four sums add to 1,682, which would be 21 too many with our lower construction.

## First adaptation

Keep the 12 blocks, K=4379, T=98791, the 92-bit salt, owner and fourth tree. Lower only the HT2 sum from 435 to 434 for the verification count. Its carry becomes 55713 and high digit 78. The DP table with maximum 435 contains the full subrange through 434. For each upper layer fold the leaf into the search in HT0 through HT2. Keep the old four-bit shallow compensation. The initial moduli are

| Layer | Moduli from top | Nonce |
|---|---|---:|
| 0 | 72 512 256 128 64 32 16 16 | 8 |
| 1 | 90 512 256 128 54 32 16 16 1 | 3 |
| 2 | 80 512 256 128 60 32 16 16 | 9 |

This fits the integer product with 0.010305 bits free. The first signing screen misses by 10,808 calls with both leaf calls charged. Adapting the three-tier count at sums 435,396,434,396 and keeping the same moduli reduces the modeled deficit to 7,693. The one-call sensitivity misses by 82 but cannot be used without another argument. The 119-bit leaf range in our construction relies on two calls. Most odd factors do not divide 131. The wire uses ceiling division for every quotient. The price model still assumes uniform residues and needs a correction for unequal classes. None of these variants is a validated submission.

Run python3 -B on [uniform2753.py](uniform2753.py) for exact capacities, [uniform2753_tiers.py](uniform2753_tiers.py) for independent inclusion-exclusion checks against every published word count, [uniform2753_screen.py](uniform2753_screen.py) for the first screen and [uniform2753_opt.py](uniform2753_opt.py) for tiered profiles. The 2,754 cost witnesses, pricing bounds and size projections cannot be carried into these variants without checking their assumptions.

## Matching strength at the byte boundary

On the leader's own layout there is just 0.00544 bit left. Our baseline needs 7.712451 bits saved. Our first promising model retains 92 salt bits, the 119-bit doubled leaf carriers, all eleven initial blocks, the owner parameters and the fourth matching schedule. It changes the final caps and total to (11,13,20;21), uses the three-tier counts at sums 436,396,436,396 and charges both leaf calls. This saves 4,098 calls in the last block. The verification count is 2,259 − 3 + 2 = 2,258.

With first three nonce counts 8,3,8 and remaining counts 12,5, use these moduli in order.

| Layer | Moduli |
|---|---|
| 0 | 120 512 256 128 64 32 16 16 |
| 1 | 72 512 256 128 68 32 16 16 1 |
| 2 | 90 512 256 128 60 32 16 8 |

| First three root moduli | Bits left including 104-bit strips | Estimated signing calls left | Minimum list space left in bytes |
|---|---:|---:|---:|
| 128 72 90 | 0.100329 | 903 | 4608 |
| 120 72 90 | 0.007209 | 1208 | 4608 |
| 119 72 90 | −0.004860 | 1247 | 4608 |
| 126 72 86 | 0.012011 | 1167 | 14784 |

The first two rows isolate the trade. The third misses the byte. The fourth invests 41 calls for another 10,176 list bytes. The earlier 108 90 80 version overflows the second list by 125,184 bytes. Do not use it with the existing memory map.

Run `python3 -B uniform2753_check.py uniform2753_input.json` for integer product, mixed-radix round trips for all four shallow flags, search inequalities and storage limits. Run `python3 -B uniform2753_tone.py uniform2753_input.json` and use the original caps column, which keeps all four previous retry limits. The input contains the original search seed. Both scripts replace the seed moduli. Projected charges use a uniform residue model. The 305-call improvement is a budget delta, not a wall-clock measurement.

The 2,753-byte model still needs a residue correction, matching proof, cycle accounting and a full recalculation of the changed final block. Its first projected increases are 20.388 μG warm and 12.992 μG late ordered. The retained row is still under review. The exception moves from (9,13,0) to (8,13,0). Recompute header counts and exclude any triple with final digit above 20. The spreadsheet tracks this scenario separately.
