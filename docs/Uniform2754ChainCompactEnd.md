# Endpoint arithmetic and compressed rows

## Checked result

[EndReceipt](Uniform2754ChainCompactEndReceipt.lean) verifies one mixed block at load 8, block index 5, with 2 followers, no blocked counts, 2 fresh H and 4 eligible companions divided between free and older W. All five possible W counts and all 66 lanes are covered. The 730 detailed edge contractions use both destination endpoints where needed. Three larger arrival cells, (t,l) equal to (4,1), (3,2), (4,2), use the scalar tail. Tail inputs are the nine integers at block 6 from uniform2754_small_exact.solve(8,16), in units of 2⁻²⁴⁴.

Pilot.all_lanes gives the Small.quote bound. Pilot.diagonal_paid gives the grouped bill. Both use the supplied numerical data unconditionally. Pilot.receipt bounds profile when given the compressed physical row evidence, symmetry and nonnegativity. Pilot.ready checks occupancy and carry bounds at every referenced detailed endpoint. Pilot.collapsed establishes exact agreement with all seven supplied scalar survivor histograms at k=2, m=0–6. These histograms were assembled independently from the total column of the original row file.

The independent rational evaluator measures cost divided by available price. Lower is better. The bound is one. These are local ratios and do not measure project headroom.

| W | Highest ratio | Lane |
|---:|---:|---:|
| 0 | 0.99980970 | 48 |
| 1 | 0.99947201 | 0 |
| 2 | 0.99938782 | 0 |
| 3 | 0.99953855 | 0 |
| 4 | 0.99992293 | 0 |

## Reusable arguments

- [EndBlend](../src/Uniform2754ChainCompactEndBlend.lean) proves the natural-number interpolation formula with common multiplier 2,520. Every positive width through nine divides that multiplier. The zero-width case uses the low price. Intermediate W values incur no extra rounding. A successor has width cap−k−x−y−t−l and W equal to h−l, independent of the survival or duration outcome. The low page stores tuples (k,x,y,h) of sum at most cap, and the high page omits zero-width tuples by using cap−1. End.address_lt verifies the resulting address range.
- [EndQuote](../src/Uniform2754ChainCompactEndQuote.lean) handles arbitrary eligible population and H count with ordinary rate one and zero external overflow term. Each endpoint uses its own binomial sum. The potentially negative singleton correction is checked by moving the negative term across the inequality. Convexity fills in all intermediate inputs. Source interpolation and destination interpolation are different steps.
- [EndRows](../src/Uniform2754ChainCompactEndRows.lean) proves the triangular addresses distinct. [EndLayout](../src/Uniform2754ChainCompactEndLayout.lean) decodes each column using byte offsets. Each descriptor stores 14 one-byte boundaries. Widths may be zero. End.direct_read proves direct access agrees with expansion into 160-bit fields. Column zero is flat and columns 1–12 are duration bins. The compressed pilot reran every numerical check using this decoder.
- [EndGrid](../src/Uniform2754ChainCompactEndGrid.lean) and [EndContract](../src/Uniform2754ChainCompactEndContract.lean) relate packed rows to ChainActive.bill. Raw a means two blocks out and raw b means one. ChainActive.Matrix takes them in the opposite order. End.move proves the update agrees with Group.advance and End.matrix performs the transpose. End.pilot_bill includes the factor 2⁻²⁴⁴ and the block denominator.
- [EndUnits](../src/Uniform2754ChainCompactEndUnits.lean) identifies the normalized regular, W and H charges. [EndSpill](../src/Uniform2754ChainCompactEndSpill.lean) gives the expression using Small.factor with d = 111/100. [EndLine](../src/Uniform2754ChainCompactEndLine.lean) proves the blended contraction formula for every matrix in this state. H may pick a different maximizing profile at each endpoint. [EndActive](Uniform2754ChainCompactEndActive.lean) moves the result to activeRow. No unverified rounding assumption is used.
- [EndJoin](Uniform2754ChainCompactEndJoin.lean) connects the pilot to the [physical role lemmas](../src/Uniform2754ChainActivePilot.lean). Pilot.hot_checked, warm_checked and plain_checked require the relevant matrices to satisfy Checked and the input to have the advertised counts. They yield activeRow bounds for the actual interpolated destination. The scalar spill and the representative physical row checks must still be supplied. This is a local proof, not the complete 28-load calculation.

## Storage and arithmetic forecast

The [measured page sizes](Uniform2754ChainCompactEndStorage.csv) use S9, H48, W12, lane 48, 12-bit significands, 20 fractional shape bits, tolerance .004, and the 2⁻³⁰ template reserve. The dense pages include unloaded entries as zero occupancy. Each block directory supplies the start and length of its page, each local shape dictionary has its own start and length, and row descriptors identify the boundaries of consecutive columns. The storage script checks each occupied tag maps to a real prototype if its slope is nonzero, that all generated tags occur in the dense layout, and that every variable-width cell expands to the exact original integer fields.

| Serialized component | Count | Bytes |
|---|---:|---:|
| Endpoint address pages | 376,776 | 4,998,170 |
| Prototypes | 24,918 | 6,410,546 |
| Compressed row slots | 15,903 | 4,667,412 |
| Directories | | 20,774 |
| Total | | 16,096,902 |

Total 15.351 MiB before Lean source wrappers, other certificates, terminals, and prover code. The same rows occupied 8,269,809 bytes with 160-bit fields throughout. The full numerical model projects 26,115.204 for the mean and 12,626.114 direct, leaving 825.729 of provisional direct room. These are floating-point projections across 28 loads. The endpoint pilot is exact and much narrower in scope. No end-to-end slippage or ledger update follows from it.

The [verification log](Uniform2754ChainCompactEndMetrics.jsonl) records hashes, local CPU and peak memory. The mixed pilot checks with the variable-width decoder took 16.77 CPU seconds including imports, peaking at 6.87 GiB. The separate histogram and guard audit took 9.75 CPU seconds. The pilot intentionally repeats some decoding between the proofs. No full wall-time projection is justified by that sample.

## Reproduction

Build the [compact](Uniform2754ChainCompact.md) and [mixed](Uniform2754ChainCompactMix.md) dependencies, Uniform2754ChainActiveBill, Uniform2754ChainActivePilot and Uniform2754ChainHistoryGroupCompressed. Use the same raw rows and a fresh directory. The archive uses uniform2754_small_mix.build with mode 1. Omitting the final 28 generates just loads 1–8 for the numerical pilot. The storage experiment requires all 28. The pilot generator uses only the first eight loads and overwrites EndData.lean.

```sh
set -eu
python3 -B Uniform2754ChainCompactEndArchive.py "$tmp/raw" "$tmp/end" 28
python3 -B Uniform2754ChainCompactEndStorage.py "$tmp/raw" "$tmp/end"
python3 -B Uniform2754ChainCompactEndPilot.py "$tmp/raw" "$tmp/end"
for module in Rows Layout Blend Quote State Bridge Grid Contract Units Spill Line Active Data Audit Pilot Receipt Join
do
  LEAN_RSS_LIMIT_KIB=11534336 bash alias29_test.sh "Uniform2754ChainCompactEnd$module"
done
```

The next integration steps are to provide the checked role matrices, identify the scalar tail vector with the certified bank, and reuse the same data at adjacent blocks. For other block shapes the proof needs their actual denominators and start rates. Arrivals above the active cap also require the Z input of Small.quote.
