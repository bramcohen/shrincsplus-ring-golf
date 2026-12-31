# Return on proposed changes after milestone C

The [census](StepCensus2752.md) reached C at cd0c3acf1. These
tables use the candidates there plus the separately priced options
below. All are scenarios for review. No margin has been spent.
The [ledger](ResourceLedger2752.md) has 119 open measurements
in the census. No proposed saving counts toward a passed gate.

## Decisions to prioritize

1. **Keep the heavy split and test deletion of endpoint 20.**
   This leads both priced rankings. It saves an estimated
   268230 B and 1170 s at three ticks. The table uses the
   conservative 0.000003 μG. Deleting 13 instead costs more,
   saves fewer bytes and has the same time estimate. Deleting
   both requires a different bracket. With the split, deletion
   of 20 and 287 sweep brackets, the common heavy quote is

       109 · 4002 / 4379 + (5335126 + 388974387 + 9278169 + 3 + 236771465) / 1048576
       < 710.310 μG < 713.58 μG.

   This requires the revised summed endpoint comparisons. The
   287 option saves 580 s beyond 565 with the same interpreter
   allowance. The 435 option saves 271 s beyond 565 for less
   than 0.001 μG. These incremental figures compare alternatives.
   The rankings below use 624 as the common baseline.
2. **Prioritize source compression even at zero extra μG.**
   The ten S proposals after the window change would reduce
   52504112 B by 8203072 B to 44301040 B. That is 10746608 B
   above the gate, so a further 10746609 B is needed for strict
   passage before additional suppliers. This is the main
   unresolved size problem. A new manifest is needed before
   combining with signer, heavy or low estimates. Start with
   shared step proofs and rawRad indexing. Check small batches
   against the peak target before changing all cells.
3. **Evaluate the joint Walk option against its own baseline.**
   The W7 projection combines disjoint broad and terminal loops.
   Its broad cost alone after the change is 1208.41632 s,
   above the G4.2 target of 1100 s. The modeled 63687.34255 s
   reduction is relative to dense loops. It cannot be subtracted
   from the projected clean run. Use the separate direct change
   6.1.2 with W7 only under the joint budget check below.
4. **Measure repeated imports and batching independently.**
   On G8.3 compare the original, narrow import, nine batches,
   and both changes at equal dependency versions. For each
   record user, system, wall, replay and group peak. A ratio of
   CPU seconds saved to price says nothing about idle time.

## Reading the tables

Savings have the opposite sign to the deltas in the census.
A negative value is a cost. A dash means no estimate. CPU,
serial and model seconds are ordered by their nominal values
for screening only. Ratios use decimal division before display
rounding. An option with zero price has no finite ratio.
Run [the script](scripts/TradeRanks2752.py) with
`python3 -I -B docs/reduction/scripts/TradeRanks2752.py` to
regenerate the following three tables.

### Savings in s per μG

| Row | Candidate | μG | Saved s | Saved B | s/μG |
|---|---|---:|---:|---:|---:|
| 3.2.3.1 | merge (13,33] in both rows, omit rates 50/52/53 | 0.000003 | 1,170 | 268,230 | 390,000,000.00 |
| H435 | 435 sweep brackets | 0.000990 | 394 | -4,096 | 397,979.80 |
| W7 | Joint rank, hot cap and panel 7 | 0.924123373 | 63,687.34255 | -120,000 | 68,916.49 |
| H345 | 345 sweep brackets | 0.009853 | 582 | -4,096 | 59,068.30 |
| H13 | Drop endpoint 13 | 0.0349884033203125 | 1,170 | 265,119 | 33,439.65 |
| 6.1.3 | broad rank envelope and one late entrant | 2 | 63,244 | -95,000 | 31,622.00 |
| 3.1.3 | 287 sweep brackets, alternatives in HeavyTrades | 0.048457 | 703 | -4,096 | 14,507.71 |
| H265 | 265 sweep brackets | 0.097353 | 748 | -4,096 | 7,683.38 |
| 6.1.2 | open ranks from six entrants | 0.028091 | 168 | -20,000 | 5,980.56 |
| 6.1.3.2 | terminal panel pooling at seven | 0.14 | 443 | -25,000 | 3,164.29 |
| H221 | 221 sweep brackets | 0.493100 | 840 | -4,096 | 1,703.51 |
| H194 | 194 sweep brackets | 1.786750 | 896 | -4,096 | 501.47 |
| 10.7.6.2 | D8→16 model | 27.15 | 5,040 | 0 | 185.64 |
| 3.4.4 | raise four projected cuts by two | 0.708087 | 48 | 0 | 67.79 |
| 3.2.4 | drop split including middle, compare to tight split | 1.476013 | 60 | 0 | 40.65 |
| 6.2 | strict binary profile | 47 | 42 | 15,000 | 0.89 |

### Savings in B per μG

| Row | Candidate | μG | Saved s | Saved B | B/μG |
|---|---|---:|---:|---:|---:|
| 3.2.3.1 | merge (13,33] in both rows, omit rates 50/52/53 | 0.000003 | 1,170 | 268,230 | 89,410,000,000.00 |
| H13 | Drop endpoint 13 | 0.0349884033203125 | 1,170 | 265,119 | 7,577,339.20 |
| 6.2 | strict binary profile | 47 | 42 | 15,000 | 319.15 |
| 3.2.4 | drop split including middle, compare to tight split | 1.476013 | 60 | 0 | 0.00 |
| 3.4.4 | raise four projected cuts by two | 0.708087 | 48 | 0 | 0.00 |
| 10.7.6.2 | D8→16 model | 27.15 | 5,040 | 0 | 0.00 |
| H194 | 194 sweep brackets | 1.786750 | 896 | -4,096 | -2,292.43 |
| H221 | 221 sweep brackets | 0.493100 | 840 | -4,096 | -8,306.63 |
| H265 | 265 sweep brackets | 0.097353 | 748 | -4,096 | -42,073.69 |
| 6.1.3 | broad rank envelope and one late entrant | 2 | 63,244 | -95,000 | -47,500.00 |
| 3.1.3 | 287 sweep brackets, alternatives in HeavyTrades | 0.048457 | 703 | -4,096 | -84,528.55 |
| W7 | Joint rank, hot cap and panel 7 | 0.924123373 | 63,687.34255 | -120,000 | -129,852.79 |
| 6.1.3.2 | terminal panel pooling at seven | 0.14 | 443 | -25,000 | -178,571.43 |
| H345 | 345 sweep brackets | 0.009853 | 582 | -4,096 | -415,710.95 |
| 6.1.2 | open ranks from six entrants | 0.028091 | 168 | -20,000 | -711,971.81 |
| H435 | 435 sweep brackets | 0.000990 | 394 | -4,096 | -4,137,373.74 |

### Zero additional μG, ordered by saved bytes

| Row | Candidate | Saved B | Saved s |
|---|---|---:|---:|
| 7.8.5.5 | exact row runs and endpoint checks, scenario at 3e8401093 | 2,144,396 | 39 |
| 3.2.3.2.5 | selection term dictionary | 2,024,184 | 0 |
| S1 G1.1/2 | Share step proof combinators | 1,803,139 | — |
| S2 G1.1 | Indexed rawRad | 1,406,363 | — |
| S3 G0 | Trim standalone narrative in submission copy | 1,200,000 | — |
| S4 G9.8 | Share Eval and CachedRows constants | 1,192,231 | — |
| 6.3.1.1 | lossless exponent predictor on shared banks | 808,473 | -13 |
| 3.2.3.2 | donor dictionary by date | 713,310 | 0 |
| S5 G1.6 | Rebuild FullLow | 653,039 | — |
| S6 G9.3 | Compact EndExact78 | 640,097 | — |
| 10.7 | window bundling | 538,254 | — |
| S7 G0 | Shorten repeated bundle scopes | 500,000 | — |
| S8 G9.3 | Compact FusionEarly34Data | 409,411 | — |
| S9 G9.3 | Compact EndIntervalFresh28 | 218,553 | — |
| S10 G1.6 | Rebuild EBank edges | 180,239 | — |
| 6.3.1.1.2 | nine stored mantissa bits after prediction | 162,088 | 0 |
| 5.10.2.3 | direct rows and shared setup | 81,671 | 319.49 |
| 4 | common AtPair receipt | 80,722 | 429.80 |
| 2.4.3 | reuse traversal with two tip rules | 24,000 | 66 |
| 3.4 | 2 GiB fallback vs aligned fours | 1,024 | 62 |
| 6.2.3.2 | drop splits instead of binary profile | 0 | 14 |
| V1 | 81 files in 1 batches | 0 | 460.8 |
| V3 | 81 files in 3 batches | 0 | 449.28 |
| V9 | 81 files in 9 batches | 0 | 414.72 |
| V27 | 81 files in 27 batches | 0 | 311.04 |
| Vcopy | Narrow CopyHigh | 0 | 120.11 |
| Vrow | Closed form for Forward.unpack_row | 0 | 3.61 |
| H565 | 565 sweep brackets | -4,096 | 123 |

By positive time estimate, the zero-cost order is V1 (460.8 s), V3 (449.28 s), 4 (429.80 s), V9 (414.72 s), 5.10.2.3 (319.49 s), V27 (311.04 s), H565 (123 s), Vcopy (120.11 s), 2.4.3 (66 s), 3.4 (62 s), 7.8.5.5 (39 s), 6.2.3.2 (14 s), Vrow (3.61 s).

## Alternatives and audit trail

* **H** uses HeavyTrades2752 on bramcohen/astra-w20-census
  at b2173cee2. H13 is the alternative to 3.2.3.1. The other
  H numbers are bracket counts, mutually exclusive with 3.1.3
  and each other. Each reserves 4096 B. The price of dropping
  the split in 3.2.4 is relative to the tighter split bill.
  The 3.4 fallback only compares two fallbacks. It earns zero
  against the preferred nine-leaf design.
* **S** uses SizeTrades2752 at that same revision. The proposals
  exclude local imports, which are charged once at 10.7. Retain
  required comments, directives, private boundaries, all numeric
  checks and independent replay. Keep 10.7.1.1 and 10.7.1.4
  unranked until timed. Do not count any repeated setup or
  lookup code again under 4 and 5.10.2.3. The two-rule traversal
  at 2.4.3 is an alternate route. If the final design already
  omits it, it offers no further saving.
* **W7** uses WalkPooledSweep2752 at 8d89e7cef on
  bramcohen/astra-w17-census with the two separate source
  allowances from 6.1.3 and 6.1.3.2. Replace both provisional
  prices by the single joint increment. The added terminal
  saving is (78347969 − 34013714) · 0.000010 s. After 6.1.2
  the joint charge is 1016.601808 + 114.388820784 +
  1.382519568 = 1132.373148352 μG. This leaves 3.626851648
  before the unchanged correction under the 1136 allocation.
  A proof of the shared comparison remains required. The
  rejected age variant 6.1.3.1 earns zero.
* **Other low options** share the conditional balance in the
  ledger. For 6.3.1.1.2 use LateMantissaTrials2752 at bd627b3c5.
  Its nine-bit replay reports zero failed comparisons at the
  original individual limits. Thus the census uses zero extra
  μG and 162088 incremental B, superseding the preliminary
  nine μG allowance and 162077 B proxy. This still requires
  checked reconstruction. The lossless predictor plus this
  option saves 970561 B together. Do not add 6.2.3.2 to the
  strict binary alternative. For 10.7.6.2, D16 may in fact
  save zero seconds. Require matched data before spending.
* **V** is the G8.3 audit of NonceVerifierTime2752 at d8c23abb6
  on bramcohen/astra-w22-nonce. The 81 matched outputs in the
  reported D sample cost 317.92 + 480.44 = 798.36 CPU seconds.
  The import model saves a quarter of 480.44. For n batches
  the saving is (81 − n) · 7.2 · 0.8. At n = 9 this leaves
  383.64 CPU seconds before unsampled work and replay. Only
  120.11 · 9/81 ≈ 13.35 additional seconds remain in the
  linear import model. Choose a single batch count. The
  3.61 s field-read proposal is half of 9.32 − 2.10.
  Reject the uniform tail bound. Dividing the alignment
  congruence by eight gives 1 + 5i ≡ 0 mod 8, so five of
  36 tails save eight cycles each. The uniform replacement
  costs 40 extra cycles. This audits the arithmetic and
  assumptions, without remeasuring the queue sample.
