# Six completed minifier probe pairs

W21.209 updates the probe measurements in ReaderMinCoverage2752.md
at 3194bc918. These six exhaust the possible fresh successful probe
pairs for the two recorded attempts as of 20:21 UTC on 31 December.
The original run ended without a fresh success for Alias29WaveGaps,
Uniform2752FinalPProductCell17_16Data and Uniform2754FinalPStrong.
The second run failed on Alias29Blocks.

| Probe | Original B | Pruned B | CPU s before | CPU s after | Real s before | Real s after |
|---|---:|---:|---:|---:|---:|---:|
| Alias29Fees | 17474 | 918 | 5.05 | 3.49 | 17.90 | 16.04 |
| Alias29Images | 75764 | 66148 | 14.53 | 3.51 | 31.87 | 13.09 |
| Alias29Sections | 124279 | 18716 | 5.93 | 3.57 | 21.29 | 14.59 |
| Match_CodeWBase | 32233 | 7344 | 15.86 | 2.15 | 28.99 | 8.88 |
| Short2755 | 11714 | 1102 | 5.07 | 1.69 | 9.75 | 7.43 |
| Uniform2754PairedLowVector | 1157 | 358 | 0.62 | 0.65 | 4.32 | 3.37 |
| Sum | 262621 | 94586 | 47.06 | 15.06 | 114.12 | 63.40 |

Compare P-20261231T075148-primary-minctl1 (959def9a34) with
P-20261231T165407-primary-minctl2 (8b728652e4). Require a fresh
successful process log with timing, source SHA256 equal to its own
manifest, matching trace receipt and olean in each run. CPU is user
plus system. Summed real times can overlap.

Match_CodeWBase and Alias29Images account for 24.73 of the 32.00 CPU
seconds saved. LowVector takes 0.03 CPU seconds more despite shrinking.
The runs have different dependency closures and system loads. In a
20:20 snapshot even 36 paired src dependencies with identical text
changed from 378.90 to 367.85 CPU seconds and from 591.25 to 443.97
summed real seconds. The queue results include pruning and do not isolate
whitespace removal. Neither the sample ratio nor its absolute savings
are charged to the deployment forecast.
