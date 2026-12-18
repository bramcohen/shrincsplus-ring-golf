# Sixteen simultaneous history calculations

[PackedResult.guarded_spec](Uniform2754ChainRepairPackedResult.lean) proves that every digit of a successful checksum is the corresponding scalar total from the logical scan, for at most 2048 rows and the specified group of 16 lanes. The guard rejects oversized weights and accumulators. Each product rounds up at scale 2^80. The checksum proof bounds each lane by 2048 times 2^496, so carrying into another lane is impossible.

PackedKernel contains the executable definitions. The proof imports those same definitions. Keeping the benchmark independent of the proof imports let both long jobs pass the 11 GiB planning threshold. The seven successful checks are in [LightMetrics](Uniform2754ChainRepairLightMetrics.jsonl). They test selected inputs against independently computed integer totals. They do not certify the input weights or the whole schedule.

To reproduce one measured job from an Integer.py output directory containing input.txt, run from this directory with the same C++ toolchain as Integer.py.

```sh
python3 Uniform2754ChainRepairLightTest.py "$archive" 115 48
LEAN_RSS_LIMIT_KIB=11534336 bash alias29_test.sh Uniform2754ChainRepairLightTest115B48
```

Other measured pairs are (101,48), (0,48) and (16,b) for b in 0,16,32,48. The generated LightTest files are benchmark fixtures. Omit them from the submission. Keep PackedKernel and its correctness proofs.

## From the scan to the table

[Checked](Uniform2754ChainRepairPackedChecked.lean) recovers a common sequence of rows with a root, a transition for each row, and a final total for each lane. [Endpoint](Uniform2754ChainRepairPackedEndpoint.lean) proves that the reverse list stores each required prefix at the requested offset. [Bridge](Uniform2754ChainRepairPackedBridge.lean) turns upward integer rounding into the rational step, including the clipped index of the preceding row.

[BandInputs.toShared](Uniform2754ChainRepairPackedBand.lean) supplies SharedBand from a checked run, the usual domain facts, aligned headers, and upper bounds on each input weight. [BandInputs.total](Uniform2754ChainRepairPackedTotal.lean) bounds the sum over any subset of the lane by the decoded output divided by 2^448. The remaining concrete obligations include furnishing those inputs and adding the lanes for the schedule.

## Individual endpoints

The final convolution needs individual entries. PackedCapped.capped_spec returns an upper bound for every required endpoint using a list of 48-bit caps in reverse order. Each cap has a 39-bit mantissa and a 9-bit shift. CapTest.py checks the same initial fixtures as LightTest.py with that output interface. The two measured batches passed. Job 115 batch 48 took 42.59 CPU seconds and peaked at 10.47 GiB.

CompactEndpoints.py takes the total bit width and output binary path. Run Integer.py with that binary and FoldPrice.py on the resulting directory. For the 116 jobs and 268 products, rounding up to 48 bits left all 129 final charges identical to the integer run. The following are separate trials. Only the 48-bit comparison has Lean pilot checks.

| Endpoint bits | Total ticks | Additional μG |
|---:|---:|---:|
| Exact | 2084348476 | 0 |
| 48 | 2084348476 | 0 |
| 24 | 2084362720 | 0.013584 |
| 20 | 2084586960 | 0.227436 |
| 16 | 2088163899 | 3.638671 |

The fixture sources contain full input literals. Do not submit them. The first direct Lean generator matched eight rows but hit the soft guard at 64. The generator requires a different execution strategy. Separate.py replaces the maximum of the sum by the sum of the maxima. It increased cost by 62.406 μG and is excluded from the forecast.

Profiles.cpp reads Integer.py input.txt on stdin. It characterizes the support of a more compact approach. A profile has two entries per level, the interior count and the interior plus boundary count. When the interior rate is at least the nonnegative boundary rate, increasing both counts cannot reduce the weighted charge or its rounded value. The enumeration retains undominated profiles. Across both sides where required, 11,115,028 cells reduce to 670,196 distinct window keys and 118,548 distinct sets of undominated profiles, counted separately by job and side. These counts are diagnostics. No saving from this experiment is assumed.

## Rolling input generation

PackedSweep calculates all 2049 window starts side by side. The starts function uses 2048 congruent to −1 modulo 2049. The packed comparison uses bit 127 as a guard. The repeated maximum doubles the covered width and a final overlap handles a width between two powers of two. Four sample banks match independent scalar enumerations, each below 0.5 GiB. Reproduce with SweepTest.py followed by the archive directory, job and span, for example 115 and 2.

PackedBuild generates rows from the bank and a small parameter record. Building and retaining the full integer exceeded the memory target. PackedOnline instead feeds one row at a time. PackedTranscript.fast_eq proves that a successful run agrees with replaying its transcript, including the identity of each supplied frame. The 1993-row pilot at job 115, group 48 took 48.33 CPU seconds and 12.41 GiB. Schedule it with a smaller job. The 512-row pilot at job 16, group 0 used 4.39 CPU seconds and 1.60 GiB. Reproduce with OnlineTest.py followed by the archive directory and the three numbers. See [metrics](Uniform2754ChainRepairSweepMetrics.jsonl).

The pilots are executable tests. PackedSelected.selected_ok now proves coverage by the chosen window for every valid displacement, given the rate ranges and span hypotheses. It uses the packed coordinate, rounding, rotation and maximum proofs. Connecting the rates to the model, checking the generated inputs, the other group sizes and the full convolution remain separate obligations. The diagnostic fixtures are excluded from the submission.

## Current verified interface

[PackedDelivered](Uniform2754ChainRepairPackedDelivered.lean) takes a successful verify run and bounds the mathematical output at each selected endpoint, conditional on BandInputs. The 16, 24 and 32 start group sizes use a common interface. The row writer checks the individual 84-bit bounds before inserting each field. Moving that check inside the writer allowed the 1,993-row pilot to pass at 12.60 GiB and 54.72 CPU seconds. A separate validation pass exceeded the memory guard. [Measured fixtures](Uniform2754ChainRepairEmitMetrics.jsonl) distinguish these paths.

Generate a pilot with the following command, where input.txt is the Integer.py archive. The final argument chooses the first or second calculation. Only lengths 7–9 have a separate second calculation.

```sh
python3 Uniform2754ChainRepairEmitTest.py "$archive" 115 48 0
LEAN_RSS_LIMIT_KIB=14000000 bash alias29_test.sh Uniform2754ChainRepairEmitTest115B48S0
```

Additional passing fixtures include (16,0,1), (52,0,0), (64,0,0) and (0,0,0). These are pilots. Concrete rate inputs, the link to the domain of tiles, and replay of all products remain necessary. Omit all numbered EmitTest and CertifyTest fixtures from submission.

## Compact endpoint replay

The 16-bit schedule stores an upward-rounded cap with a seven-bit mantissa and a nine-bit shift. The integer replay checked all 268 products. Across 129 rows the added cost is 3.638671 μG. The resulting conditional forecast leaves 497.679 μG before any ordered history credit.

Lean checks each plan, each group of starts and each product separately. Jobs 16 and 115 passed. The largest peak of these two was 12.60 GiB, so schedule it with a smaller job. The full queue is in progress. The generic piece, inflation and convolution lemmas have passed. Supplying their concrete geometric assumptions and joining all jobs to the final calculation remain open.
