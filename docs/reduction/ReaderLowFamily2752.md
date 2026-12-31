# Low-row modules over 10 GiB or without recorded builds

Use fd13c5db294859004516858d6d87b8c34d423b2a. At 20:09 UTC on
31 December collect modules containing PairedLow or WidthRun in the
Int3m, Int3n and Sheet1 manifests, this checkout and retained queue
logs. Take the largest recorded maximum resident set size over all
attempts by name, including unsuccessful attempts. The threshold
is strictly greater than 10 × 2^30 bytes. For the separate unbuilt
test require both broadOK and fits0 in the current file. Count a
cached manifest entry or a successful trace and olean only for the
current source SHA256. An earlier same-name peak can refer to a
different version. Missing evidence does not prove a job never ran.

## Recorded peaks

| Module after Uniform2754PairedLow | Peak B | Job label | Action |
|---|---:|---|---|
| Q6Prefix | 16781295616 | exact7 | already split |
| Q6S6 | 16182886400 | int3m | split mask check |
| Run28B2At64 | 13487751168 | minctl1 | scalar outside the three manifests, referred for review |
| WidthRun10B4Closed2752 | 16793534464 | int3m | already split |
| WidthRun10B5Closed2752 | 15232794624 | int3m | split rows |
| WidthRun10B6Closed2752 | 13242220544 | int3m | split rows |
| WidthRun11B5Closed2752 | 16780771328 | int3m | already split |
| WidthRun11B6Closed2752 | 14536605696 | int3m | split rows |
| WidthRun11B7Closed2752 | 11794219008 | int3m | split rows |
| WidthRun12B5Closed2752 | 16799956992 | int3m | already split |
| WidthRun12B6Closed2752 | 16196648960 | int3m | split rows |
| WidthRun12B7Closed2752 | 13426950144 | int3m | split rows |
| WidthRun13B7Closed2752 | 13362429952 | int3m | split rows |
| WidthRun14B7Closed2752 | 13856849920 | int3m | split rows |
| WidthRun26B7Closed2752 | 17839587328 | int3k | already split |
| WidthRun26B8Closed2752 | 15511322624 | int3k | split rows |

## Further row splits

Each entry below names a module Uniform2754PairedLowWidthRun
followed by the width, B, the block number and Closed2752.
There are 167 files, nine with high peaks and 158 with no matching
build evidence. The groups are disjoint at this snapshot.

| Width | Blocks over threshold | Blocks without matching builds |
|---:|---|---|
| 7 | — | 2, 3, 4, 5, 6, 7, 8, 9, 10 |
| 8 | — | 2, 3, 4, 5, 6, 7, 8, 9, 10 |
| 9 | — | 2, 3, 4, 5, 6, 7, 8 |
| 10 | 5, 6 | 2, 3 |
| 11 | 6, 7 | 2, 3, 4 |
| 12 | 6, 7 | 2, 3, 4 |
| 13 | 7 | 2, 3, 4, 5, 6 |
| 14 | 7 | 2, 3, 4, 5, 6 |
| 15 | — | 2, 3, 4, 5, 6, 7, 8 |
| 16 | — | 2, 3, 4, 5, 6, 7, 8, 9, 10 |
| 17 | — | 2, 3, 4, 5, 6, 7, 8, 9, 10 |
| 18 | — | 2, 3, 4, 5, 6, 7, 8, 9, 10 |
| 19 | — | 2, 3, 4, 5, 6, 7, 8, 9, 10 |
| 20 | — | 2, 3, 4, 5, 6, 7, 8, 9, 10 |
| 21 | — | 2, 3, 4, 5, 6, 7, 8, 9, 10 |
| 22 | — | 2, 3, 4, 5, 6, 7, 8, 9, 10 |
| 23 | — | 2, 3, 4, 5, 6, 7, 8, 9, 10 |
| 24 | — | 2, 3, 4, 5, 6, 7, 8, 9, 10 |
| 25 | — | 2, 3, 4, 5, 6, 7, 8, 9, 10 |
| 26 | 8 | — |
| 27 | — | 2, 3, 4, 5, 6, 7, 8, 9, 10 |
| 28 | — | 2, 3, 4, 5, 6, 7, 8, 9, 10 |

## Proof by interval composition

Apply the existing [row argument](ReaderLowRows2752.md) independently
to each original fitsSlice mask raw lo n check. For the interval
[9*lo,9*(lo+n)) use triples. For blocks B2 through B5 subdivide the
first 18 rows into singletons. Every slice endpoint is a multiple of
nine, so no triple crosses an endpoint. Each part proves exactly
MaskColumns.fitsRows mask raw r s = true for its decimal endpoints.
Compose adjacent proofs using rows_join followed by slice_of_rows.
Keep wideFits and broadOK separate and preserve every original part
and digits proof. The new checks never change the mask or the rates.

For Uniform2754PairedLowQ6S6 the single checked statement is
test base cols 0 9 = true. Use the same partition as B5, substituting
Q6M3.commonMask for mask and base for raw. Join the 81 rows into
MaskColumns.fitsSlice Q6M3.commonMask base 0 9 = true. Supply that
proof to the existing slice_of_fits application in place of its closed
decision. Leave the small arithmetic side condition unchanged.

The 8 GiB per-part target still requires queue measurements. The
new checks preserve the original propositions and take no time credit.
