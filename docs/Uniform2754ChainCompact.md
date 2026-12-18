# Compact chain arithmetic

This is an arithmetic feasibility study with checked components. No forecast in this note is a verified end-to-end bound.

## Forecast and storage

The direct comparison uses the provisional 13,451.842705 ceiling from [the chain comparison](Uniform2754Chain.md), holding the unsplit R2 forecast fixed. Lower costs are better. The separate mean ceiling is 31,078.74. The first two rows depend on justifying W = 12. All rows also assume the profile-11 history estimates.

| State cap S | Terminal H, W | Mean | Direct cost | Direct room | Dense payload | Packed edges |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 48, 12 | 26,570.624 | 13,063.555 | 388.288 | 10.446 MiB | 12,017,177 |
| 9 | 48, 12 | 26,175.691 | 12,686.919 | 764.924 | 13.060 MiB | 20,795,257 |
| 9 | 48, 48 | 27,019.713 | 13,299.120 | 152.723 | 13.248 MiB | 20,795,257 |

[Archive replay](Uniform2754ChainCompactArchive.csv) gives actual hex byte counts, including newlines. The counts exclude source wrappers, chunk selection, row data, scalar tails, terminal calculations and all other proof files. Each of the tag and shape streams fits individually within the 8 MiB file cap. The full project must fit 32 MiB and 1,000 entries. The old file layout cannot just be appended. With roles 0, 1, 2, 5, 6 and at most four arrivals, the raw file has 13,807 potentially relevant rows. All their fields fit 150 bits. Thirteen 160-bit fields per row would cost 6.85 MiB in hex before metadata. A proven generator could instead compute them from smaller inputs.

The [frontier scan](Uniform2754ChainCompactFront.csv) changes caps without rounding. [Template scan](Uniform2754ChainCompactTemplate.csv) changes precision and tolerance. Archive replay adds a relative 2⁻³⁰ reserve before choosing each nonroot template. It checks every decoded price against its unrounded double input with at least 2⁻³¹ reserve, including the clipped lanes. Double arithmetic still needs the exact inequalities checked. The greedy shape library can choose different prototypes when the reserve changes, so direct costs can move either way.

## Computation

- Use 28 loads, three widths, profile 11, ordinary multiplier 1, H guard 48, activation cap 8, at most four arrivals, λ = 1.11² and scalar terminal guard 48. W = 12 applies only to detailed terminal states. Clip lane indices above 48 after taking the maximum over lanes 48 through 65. The terminal prices decrease by construction.
- The next population is k + t + x + y + h. New active count is k + t + l. Terms above either cap or the arrival cap use a scalar continuation. [Front](Uniform2754ChainCompactFront.lean) checks the population identity, factorization for a supplied continuation envelope, and the scalar replacement inequality. These lemmas require a separate proof of the envelope and route majorant.
- For each block and follower count, share shapes across widths, loads and all remaining coordinates. Fit a minimum offset and nonnegative slope to cover all lanes. Tolerance is min(0.75, 0.004 × 2^max(0, population − 3)). New shapes are normalized by the range and rounded upward to multiples of 2⁻²⁰. Each scalar is a 12-bit mantissa times 2^(shift − 224), with an 8-bit shift. One tag has offset, slope, a 12-bit local prototype index and an occupancy bit. A flat value can ignore the index. Prices decode to integers in units of 2⁻²⁴⁴.
- Dense order is load, width, block, k, x, y, h, w. Use all tuples of total at most min(S, load), omitting h and w at block 1 and w at block 2. Blocks 5–10 are stored at width 16 and reused for other widths. A missing entry needs a reachability proof before it may be ignored. The archive checks all generated keys fit the dense layout, reads back every packed field and verifies nonzero slopes have a corresponding prototype. The auxiliary binary files and sparse stream are diagnostics only.
- [Template](../src/Uniform2754ChainCompactTemplate.lean) proves per-coordinate decoding and carry-free dot products on 480-bit lanes, allowing up to 24 shape fractional bits and kernel coefficients below 2^170. [Fields](../src/Uniform2754ChainCompactFields.lean) verifies shift extraction, shape clipping and the recursive expander. Keep the old integer-lane dependencies for now. Trim the imported graph for submission.

## What Lean checked

[Cell](../src/Uniform2754ChainCompactCell.lean) proves a generic implication from integer checks to all 66 scalar comparisons, including the mean and all 65 shifted prices. It checks at most 65,536 entries with per-entry mass less than 2^170. The response bound below 2^293 then prevents carries at 480 bits. Three short products followed by masks expand the first 48 template fields and the last field repeats through lane 65. The checker compares this accelerated expansion with the proved recursive decoder for each supplied prototype.

[Pilot](../src/Uniform2754ChainCompactPilot.lean) verifies all 105 supplied outcomes for one ordinary state. Its inputs are load 7, block 5, three followers and no other occupied counts. All arrival counts 0–4 are retained. The 1445-normalization gives a common denominator 2048·1445·(16·1445)³·(32768·1445)⁴. Each local numerator is multiplied by choose(4,t)·(32768·1445)^(4−t). The tightest scalar ratio is 0.999899 according to the independent integer evaluator. Lean checks the inequalities directly. It does not rely on that ratio.

[Panel generator](Uniform2754ChainCompactPanel.py) repeats this check for all 87 stored states at blocks 5–7 with four free companions, k ≤ 3, h = w = 0, and load ≤ 8. Successor H is the old x. [Table](Uniform2754ChainCompactTable.lean) separates each prototype check from state verification. The [table generator](Uniform2754ChainCompactTable.py) repacks the 87-state panel into 854 distinct prototypes, shared row words, and local 64-bit tags. It uses twelve spare bits in each tag to select a prototype. These tags are per-edge for the timing test. The full project must derive indices from the successor counts and the dense per-state representation instead.

The tables use actual rows and actual successors selected by external generators. The generator still has to be justified in Lean, including the mapping from state to row, all required outcomes, correct weights and all successor references. The panel covers no mixed H/W profiles, terminals, spill, scalar envelope or game comparison. Its proof cannot be used as a price for those cases.

## Performance

[Metrics](Uniform2754ChainCompactMetrics.jsonl) records local Darwin arm64 wait4 CPU and peak resident memory under an 11 GiB guard. These are Lean module builds, not measurements of Linux exports or independent kernel replay.

The Bench, Packed and Fast timing generators replay actual local rows in an artificial order. Their checks compare with a separate Python scalar sum. Bench uses artificial continuation ramps. Packed and Fast use actual tags and shapes with no claim that each successor matches the row. All three verify the arithmetic identity for the supplied numbers by kernel reduction. Incremental rates subtract the 1,024-edge CPU from the 4,096-edge CPU then divide by 3,072.

| Inner arithmetic | CPU ms per edge | Peak GiB at 4,096 |
|---|---:|---:|
| Packed product, synthetic ramp | 0.695 | 1.40 |
| Recursive template expansion | 3.057 | 4.44 |
| Three products and masks | 0.699 | 1.68 |

The fast inner rate projects 2.33 CPU-hours for S = 8, or 4.04 for S = 9. This is only the hot arithmetic. Do not treat it as a full verification estimate. Literal row-by-row panel proofs passed 945, 2,295 and 4,275 edges at 6.50, 8.00 and 10.18 GiB. Their CPU grew from 11.18 to 18.89 to 29.30 seconds, around 5.4 ms per additional edge. Replicating this source and runtime would exceed practical limits.

The repacked panel passed a separate 854-shape certification (12.31 CPU seconds, 6.10 GiB) and all three exact panels. The 87-state source uses 346,597 bytes of shared data and 88,514 bytes of checks and selectors. Saturation of the arithmetic kernel is still unproven.

| Number of ordinary states | Edges | CPU seconds including imports | Peak GiB |
|---:|---:|---:|---:|
| 9 | 945 | 9.73 | 5.93 |
| 27 | 2,295 | 10.12 | 6.46 |
| 87 | 4,275 | 14.33 | 7.44 |

Subtracting the nine-state run gives 1.38 ms per extra edge. Subtracting the 27-state run gives 2.13 ms. At these rates the ordinary work alone would take roughly 4.6–7.1 CPU-hours for S = 8 or 8.0–12.3 for S = 9. These projections exclude imports and vary with OS paging. These states have no recent cohorts or spill and have many edges per state. Do not assume this rate for the more complicated cases. Budget for all other proofs, exports, and independent replay before choosing a cap.

Next checks in priority order:

1. Prove a shared dense lookup from successor counts and bind each row to the route definition. Keep one proof of each prototype shared across all occurrences.
2. Add a representative state with H and W, including the correlated maximum, and one with frontier fallback. Verify all successors without generating a tag per edge.
3. Time several distinct checks per module. Start at roughly 4,000 edges per theorem, grouping many separate theorems into one module to amortize imports without keeping a huge reduction live. Measure memory as well as elapsed time under the competition harness. A single module per 4,000 edges would exceed the file count.
4. Recheck source size including generated routes, dependencies, code and wrappers. Keep the independent comparison against the original numerical replay and withhold any ledger change until all substitutions are justified.

## Reproduction

Run from this directory with the old Alias29 integer dependencies built and the original chain inputs. The C++ overlay is pinned to SHA-256 47dd597af08727a56ec751b5f830617fafe1a23ca3b0742de796ede52b0915e2. The row file used here has digest 292e783f4488a87295e36148fa666e2c05d9b3aff695592d7052f6cafccf0b3f. If either changes, recheck the overlay and rerun the numbers. The archive generator takes a fresh directory and keeps the binary and hex diagnostics only if given an explicit destination.

```sh
set -eu
tmp=$(mktemp -d)
G=$(brew --prefix gmp)
c++ -O3 -std=c++17 -isystem "$G/include" -L"$G/lib" uniform2754_chain_rows.cpp -lgmpxx -lgmp -o "$tmp/rows"
python3 -B uniform2754_chain_profiles.py | "$tmp/rows" >"$tmp/raw"
python3 -B Uniform2754ChainCompactFront.py "$tmp/raw"
python3 -B Uniform2754ChainCompactTemplate.py "$tmp/raw"
python3 -B Uniform2754ChainCompactArchive.py "$tmp/raw" "$tmp/archive"
for script in Pilot Panel Fast
do
  python3 -B "Uniform2754ChainCompact$script.py" "$tmp/raw" "$tmp/archive"
done
python3 -B Uniform2754ChainCompactTable.py
for module in Front Template Fields Cell Pilot Panel9 Panel27 Panel87 Table TableData Table9 Table27 Table87 Bench Bench128 Bench1024 Bench4096 Packed Packed1024 Packed4096 Fast Fast1024 Fast4096
do
  LEAN_RSS_LIMIT_KIB=11534336 bash alias29_test.sh "Uniform2754ChainCompact$module"
done
```

On a system with GMP in the default search path omit the Homebrew lookup and search flags. The standalone pilot is checked in. The other numerical examples can be reproduced from their generators. These noninteractive scripts overwrite their own generated examples and result CSVs.
