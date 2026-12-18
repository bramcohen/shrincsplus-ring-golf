# S9 whole archive and endpoint arithmetic

The exact native replay covered 338,272 endpoints across 28 loads and three widths. It visited 14,891,129 charged row entries and compared 22,325,952 lane prices. Every comparison passed. The largest observed bill divided by its allowance was about 0.999999999. This is a very small tolerance per entry. All tests use integers with a common denominator. The displayed ratio is diagnostic only.

| Weighted metric | Price | Provisional limit | Remaining |
|---|---:|---:|---:|
| Mean | 26,119.892198 | 31,078.74 | 4,958.847802 |
| Direct | 12,628.380398 | 13,451.842705 | 823.462307 |

Lower prices are better. The limits still assume the other components of the shared calculation. These margins are projections until the entire receipt has been checked. [Per load](Uniform2754ChainCompactWholeLoads.csv) and [per width and load](Uniform2754ChainCompactWhole.csv) include capped values from the minimum of detailed and scalar at the root. The second file retains integer root numerators and denominators. [Root fees](Uniform2754ChainCompactWholeRoot.tsv) are ordered by width, load, incoming followers, direct price in units of 2⁻²⁴⁴. The direct lane is 16, the mean lane is 0.

## Reproduction

Run from this directory. The output archive directory must be new. The last three generation steps rewrite the corresponding generated files here. The small scalar solver and chain profiles depend on other files in this workspace.

```sh
tmp=$(mktemp -d)
G=$(brew --prefix gmp)
c++ -O3 -std=c++17 -isystem "$G/include" -L"$G/lib" uniform2754_chain_rows.cpp -lgmpxx -lgmp -o "$tmp/rows"
python3 -B uniform2754_chain_profiles.py | "$tmp/rows" > "$tmp/raw"
python3 -B Uniform2754ChainCompactWhole.py "$tmp/raw" "$tmp/archive"
bash Uniform2754ChainCompactWhole.sh "$tmp/raw" "$tmp/archive" > "$tmp/scan"
python3 -B Uniform2754ChainCompactWholeReport.py "$tmp/scan"
python3 -B Uniform2754ChainCompactWholeRoot.py "$tmp/archive"
python3 -B Uniform2754ChainCompactRows.py "$tmp/raw"
python3 -B Uniform2754ChainCompactStore.py "$tmp/archive"
```

The replay compiles with GMP. On systems with standard GMP paths, omit the Homebrew command and both its include and library options. The input generators use floating point to propose a feasible archive. Regeneration on another machine can yield different tables. The exact comparisons apply only to the table actually tested.

## What the proofs cover

- CompactStoreRoot and CompactStore1 through CompactStore10 plus CompactStore define the table directory. Its Lean source is 11,596,199 bytes, with 1,624,236 bytes in the largest file. These twelve modules took a combined 153.3 CPU seconds to import and define their data. Peak RSS was 6.38 GiB. The aggregate gives the same block-zero price as the root-only file.
- CompactRows0 through CompactRows5 plus CompactRows define 358 compressed role matrices. Their Lean source is 2,424,225 bytes, with 964,156 bytes in the largest file. These seven modules took 65.7 CPU seconds and at most 5.72 GiB RSS. These timings include process startup and imports. They exclude mathematical validation of every row and price.
- CompactFull defines the direct integer arithmetic. CompactFullBill proves each role charge exactly equals the corresponding normalized matrix bill, including terminal destinations and filtered zero entries. CompactSelect proves the coefficient sums, including the signed singleton adjustment.
- Root aggregation and physical coverage of each row use separate proofs. Loading definitions does not certify any of the 22 million inequalities. The complete Lean replay, row generation identities, sparse successor support for positive entries and final composition are distinct obligations.

For build telemetry use `LEAN_RSS_LIMIT_KIB=11534336 bash alias29_test.sh Uniform2754ChainCompactFullBill` and inspect the matching source hash in `alias29_lean.jsonl`.

## Accounting

The endpoint source omits the older count, which is evaluated at zero or at the maximum remaining capacity. Convexity bounds all intermediate counts. Within a row, the two-block and one-block counters are stored in that order. They become the second and first indices of the bill matrix respectively. A synthetic offer uses role 1 and leaves the successor's older count equal to the current fresh count. For mixed roles the maximum is taken at each endpoint before interpolation. The interpolation factor 2,520 is divisible by all nonzero widths through nine. No intermediate rounding is needed.

For a block alphabet N and k incoming followers, each role's denominator at m arrivals is 2048 N (16 N)^k (32768 N)^m. Detailed prices use m at most four and k+m at most eight. A common multiplier 4 × 2520 × 2048 N (16 N)^k (32768 N)^4 × 100^27 aligns all terms with d = 111/100. The first factor four clears the mixed role normalization. Scalar terms additionally use the radius rounded up at 2⁻²⁴⁴. The high-load term covers all arrivals with k+m above eight and discounts none of the fresh offers. The selection denominator for a rate p/d in the native code uses d^q throughout. The Lean comparison divides both sides by the redundant factor d^k.

## Checked incremental milestones

| Lean module suffix | Scope | CPU seconds | Peak GiB |
|---|---|---:|---:|
| FullPilot | Actual root, middle, mixed and terminal lane-16 tests | 12.92 | 6.99 |
| FullMixed | Both endpoints and all 66 lanes at q=8, block 5, k=2, h=2, interpolated at w=1 | 15.70 | 8.35 |
| FullFirst | Paid for every width and block at q=1, including all required positive destination entries | 19.52 | 6.61 |
| FullHeavy | All 66 lanes at the q=28, block 5, k=2, h=2, w=5 upper endpoint | 29.01 | 10.28 |

Times include the Lean process and imports. They are local wait4 measurements on Darwin arm64 with the 11 GiB guard. The original unbatched mixed attempt crossed the guard after 22.18 CPU seconds. FullBatch proves the faster contractions equal the direct sums. These samples span the range of loads, but the first complete load covers only 39 of the 338,272 unique endpoints. A literal repetition of the high-load proof would take far too long.

The path to a full calculation goes through FullSweep. Its theorem Full.paid takes an equality for a sweep of one load, width and block, then produces ChainDetailed.Paid. Full.byPair is the equivalent interface for combining separate proofs for each supported (k,x,y,h). FullEndpoints proves that zero and upper checks suffice at intermediate w. This also holds for the sparse support checks. For a one-arrival row, the low endpoint supplies the ordinary role and the high endpoint supplies the marked role if it is required. FullSupply works only with positive entries of a row. An unconditional requirement for every triangular cell would ask for many unallocated tags. FullQuote uses the scalar and detailed selection coefficients, the signed singleton correction and convex interpolation, including states with only a single eligible endpoint.

To run the first complete case after building the dependencies, use `LEAN_RSS_LIMIT_KIB=11534336 bash alias29_test.sh Uniform2754ChainCompactFullFirst`. The output theorem is Full.First.paid_all. Paid still requires the separate role-matrix certification to become a physical bound. The project-level assembly remains separate.

### Packed arithmetic refinements

FullClip and FullSplit separate the fixed spill and clip the inner variable sums to four arrivals and the remaining survivor capacity. The q=28 heavy sample then took 25.93 CPU seconds and 9.64 GiB. Lower CPU cost and RSS are better. Per-lane splitting alone still leaves substantial work.

FullBounds bounds a raw role by 2⁴⁶⁴ and each mixed amount by 2⁴⁸⁸. FullMask selects the larger value in all 66 positions at once using a guard bit in each 1,536-bit field. FullSpike adds a common offset before computing the four-branch maximum so every intermediate is nonnegative and fields cannot borrow from one another. FullNoGuard proves the mass and length limits and uses the universal lift identity, eliminating those per-edge tests. FullVector combines these components. FullWidened replaces the 66 separate field reads with a proved sequence of masks and shifts.

To reproduce the mixed-role timing fixtures, run the commands below after generating the raw file and archive. Both fixtures compare eight independently generated integer vectors exactly. The second replays a direct 160-bit field representation as well as the compressed version. These benchmark modules contain large literals and need not ship with the candidate proof.

```sh
python3 -B Uniform2754ChainCompactFullVectorProbe.py "$tmp/raw" "$tmp/archive"
python3 -B Uniform2754ChainCompactFullDirectProbe.py "$tmp/raw"
for m in FullVectorProbe FullDirectProbe; do
  LEAN_RSS_LIMIT_KIB=11534336 bash alias29_test.sh "Uniform2754ChainCompact$m"
done
python3 -B Uniform2754ChainCompactWholeMetrics.py
```

FullVectorProbe visited 528 mixed-role entries. Kernel profiling measured about 1.46 seconds. For FullDirectProbe, the same widened calculation on compressed rows took about 1.84 seconds and a repeat on direct literals took an additional 1.17 seconds. The per-declaration timing in the Lean profiler is cumulative for type checking. OS load varies, and neither sample measures the full selection and proof overhead. [Successful builds for current source hashes](Uniform2754ChainCompactWholeMetrics.jsonl) include the peak resident memory and separate user and system times.

### Reusing decoded sparse rows

The production directory is `Full.Prepared.db` in FullPreparedAll. Each entry stores the two outgoing counts, total weight, flat weight and reversed polynomial. FullPrepared0 through FullPrepared5 contain 358 explicit tables. The generated values come from Lean's compile-time evaluator. Each one is checked against the original blob by a kernel proof. Undefined table keys compute the reference specification directly. The theorem `Full.Prepared.good` certifies all keys, including these fallbacks. The generated Lean files and aggregator add 67,624 bytes of source, 108.48 local CPU seconds including imports and at most 8.21 GiB RSS. These figures exclude the much larger compiled module files and are incremental to the original archive.

`Full.Prepared.amount_eq` connects the table to the exact amount before the selector sum. `Full.Address.addr_eq` verifies the small table of offsets for all possible coordinates. `Full.Canonical.run_eq` then replaces `Full.Prepared.run` by a version that normalizes the two coordinates and destination tag for repeated computations. The memo version additionally normalizes the destination follower count and avoids binding the number of arrivals in the packed response.

```sh
python3 -B Uniform2754ChainCompactFullPrepared.py
python3 -B Uniform2754ChainCompactFullPrepared.py pilot
python3 -B Uniform2754ChainCompactFullAddressProbe.py
python3 -B Uniform2754ChainCompactFullMemoProbe.py
```

The three fixture generators require FullVectorProbe.lean from the earlier commands. The production directory itself requires only the six CompactRows source pages. Build FullPrepared, then FullPrepared0 through FullPrepared5 and FullPreparedAll. Build FullAddress, FullAddressRun, FullCanonical and FullMemo in that order before the final comparison. The older separate-endpoint probe reported 557 ms for the prepared contractions, 519 ms with precomputed address offsets, and an additional 211 ms for the canonicalized version. Those timings concern 528 mixed-role entries only. They exclude the terminal block, support, scalar costs and final selection.
