# Follow-up profiles for WSR283

Freeze main at `694d149eae4f29ead38bd86b076c416da6baa681`.
Use scripts/WholeBatch2752.py --plan with python3 -I -B at the root.
The script pins all four SHA256 values before writing sources. Queue
WholeBatch followed by each suffix separately, identical one-worker
driver to the first pilots. Preserve the full cumulative profiler footer.

## Predictions before queueing

| Suffix | Original members | Screen B | Body CPU s | Probes |
|---|---|---:|---:|---:|
| Contract | Product Cell11_16StepA | 9856716800 | 143.55 | 3 |
| Guard | Product Cell17_32Defs and StepG | 8942870528 | 505.21 | 4 |
| Shape | Product FullLowShape2 | 8817254400 | 248.77 | 2 |
| Walk | WarmProofFour RootRates and RearChecks | 9683263488 | 59.70 | 22 |

Use the WholeSerial screen at 3c1ff281c. Base 7 GiB once, then
per member add positive excess of its historical peak over base,
32 MiB and 12288 times its resident units. Each is strictly below
10,000,000,000 bytes, including Contract with only 143283200 bytes
slack. This is a selection screen, not an RSS guarantee. Prerequisites
remain separate. Excluded generated tables stay outside Git. Static
source traversal stops at the 270 listed tables for each Product
probe and 365 for Walk. Only the queue can validate the complete graph.

Use original CPU minus 9.40 per member, with a single 9.40 added for
predicting process CPU. In all six cases both startup coordinates
are below the observations. ProductTimes.tsv as in WholeSpan gives
152.95, 43.11, 480.90 and 258.17. For the two Walk sources use
componentwise module medians of total CPU across three matching
December 29 jobs w12warmfront, w12shiftpack and w12demand. The sorted
samples are (28.96,29.39,30.13) and (43.29,49.11,49.48).
Total predicted body 957.23 s and total process 994.83 s. For a
falsifiable baseline test K/body = 0.5 on each. Compare absolute
errors to 0 and 1 as well. Preserve ratios above one for diagnosis.
These jobs measure original declarations. They cannot time proposed
replacements. Report compiler failures and screen misses separately.

## Weights and what four measurements can establish

Use WholeProfileWeights2752 at 3c1ff281c, flat WSR283 with 60640.995204
body seconds. The prior 8685.10 ordinary seconds are already an
extrapolation. No pilot directly measures a whole class. Assign one
independent ratio to each of four additional classes as follows.

* Contract represents the non-G Step price 13347.965 s, including
  those Step members previously counted among mandatory singletons.
  StepA checks three blocks. Transfer to split blocks and revised
  contracts is conditional.
* Guard represents StepG at 3199.815 plus cell definitions at
  1974.12 × 158687/191459 = 1636.210261 s, the donor share of
  other-cell CPU. The single footer identifies their joint ratio only.
  The original guard's CPU share exceeds its discounted model share.
  Drop the definitions credit if that mix is unrepresentative.
* Shape represents the six FullLowShape checks, 2178.65 s. Use
  shape 2 since the larger shape 3 is a proposed deletion and 4–5
  fail the screen. No transfer to ScalarCells or failed C and E.
* Walk tests tabulated forward rates and rear masks. At most assign
  the G4 proxy 1927.738418 s if the planned paired rate and direct
  rear calculations have comparable checking fractions. This is a
  donor test, with no claim that these are the final implementations.

The 24211.115204 unplaced charge decomposes by budget, not filenames.
Use NonceTimeRank and NonceTimeDonors at 532cb5907 with LowBillClock
at 6b42a351c. Heavy H221 after T1 is 11623−2600 = 9023, adapters
3000, verifier batch 332.46716 and the four section-six costs
1927.738418 + 2419.383650 + 4709.552500 + 2798.973476.
This sums exactly. Only the first section-six term is assigned here.
In particular Heavy H221 is distinct from mandatory large processes.
There is no priced H221 implementation in this sample.

Together the weights give 30975.478679 s or 51.08% under all transfers.
Without Walk use 47.90%, without the definitions share 48.38%, and
without either 45.20%. Retain all other fractions as unknown. A
measurement of an original StepA cannot certify a changed StepA.

For this four-class design a footer supplies one linear observation
of checking time. With three observations the four independent
fractions are underdetermined even for mixtures, by rank. With
one class per job, omitting even the smallest leaves 29047.740261 s,
below 30320.497602 s. Four is minimal under this design only.
Combining classes with a shared assumed ratio changes the question.
No finite number of these donor jobs establishes 50% direct coverage
of work that has yet to be implemented.

## Scope correction before submission

Both Walk originals implicitly close FourPool, a noncomputable
section and the outer namespace at EOF. The first wrapper supplied
only a single end. The generator now closes all three explicitly
before closing the wrapper, so the second member starts at root.
Use Walk SHA256
`2a3b30b213122648635558feffd18af3fd6c7755c5b4d11b8e9ab68da942cb3f`.
Membership, screening inputs and all predictions stay fixed.
