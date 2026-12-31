# Return on proposed changes after milestone C

The [census](StepCensus2752.md) reached C at cd0c3acf1. These
tables use the candidates there plus the separately priced options
below. All are scenarios for review. No margin has been spent.
The [ledger](ResourceLedger2752.md) has 119 open measurements
in the census. No proposed saving counts toward a passed gate.

## Decisions to prioritize

1. **Keep the heavy split and test deletion of endpoint 20.**
   From the tight 624 baseline use [implicit 239](ImplicitSweep2752.md)
   with this deletion. Together they buy 10891 ticks, save 1973 s
   and release 264134 B. With endpoint 20 already gone at 287,
   move to implicit 235 alone for 10395 ticks and 108 s saved.
   The two starting points are alternatives.

   Deletion alone leads both priced rankings. It saves an estimated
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
   above the inclusive 32 MiB gate. Pruning seven unused Product
   cases would leave 10177472 B still to save before additional
   suppliers. This is the main
   unresolved size problem. A new manifest is needed before
   combining with signer, heavy or low estimates. Start with
   shared step proofs and rawRad indexing. Check small batches
   against the peak target before changing all cells.
3. **Evaluate the joint Walk option against its own baseline.**
   The W7 projection combines disjoint broad and terminal loops.
   Its broad cost alone after the change is 1208.41632 s,
   above the G4.2 target of 1100 s. The modeled 63687.27423 s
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
regenerate the following tables.

## Buying margin to finance a different change

The two directions compare alternative proofs of the same bound.
The split purchase starts with both endpoints present and **no
split**. Its exact gain is 390492639 + 9286386 + 21242 − 388974387
− 9278169 = 1547711 ticks. The ledger already uses the split.
Tightening that entry alone yields only 1526469 ticks. The four
reverse sweep purchases start at **287 brackets**, both endpoints and the
split retained. Subtract the new cap from 5335126 and the new time
saving from 703. All but H624 keep the same 4096 B interpreter allowance.
H624 also removes the interpreter if it has no other user.
None of these reversals buys anything against 624. These are alternative starting
points, never additive credits. H345 and H565 denote the destination
in the buy table. See NonceTradesAudit2752 at f00f24615.

For each buy the script tests independent positive spends in its own
bill. The split can fund a changed sweep, an endpoint or projected
cuts. A finer sweep can fund an endpoint, cuts or split removal.
The endpoint price is 3 or 36688 ticks. The cut price is 742482.
Use integer heavy ticks, never a negated rounded quote. Subtract
the added time and source from the savings. Keep a pair exactly
when the remaining margin and both savings are nonnegative and
some resource improves strictly. Addition of the two inequalities
then keeps the original cap, conditional on the common physical
premises and changed supplier proofs. Each row is a separate choice.
Endpoint 20 dominates 13 for every listed buy.

LowBillMix2752 at d4db32c43 and LowBillROI2752 at 06c5aa641
on bramcohen/astra-w17-census use F = 1136, J = 2135.5 and
L = 1144 before the balance lemma. Test retaining the actual F
or taking strict pair ceilings against direct, broad or joint Walk
changes. Only the F purchase also permits changing the interior.
The 27 removals replace the strict ceilings. Both low purchases cost
4096 B so neither alone offsets a positive-source spend. The 47 μG
binary option exceeds either gain. Include 783.47969 s of omitted
fees when comparing Walk to the dense baseline. No low pair passes.
Adding both late changes to strict ceilings and direct gives a
conditional package saving 946465 B and 153.151736 s while buying
5.99395275115966796875 − 0.028091 μG. This needs the 2088019 B
shared banks. With fees the modeled direct and joint Walk residual
alone is 2694.082932 s, still over 1400 s.

### Purchases from the tight 624 baseline

I239 uses the full 4096 B allowance from bare 624. I235 instead
starts from 287 with the interpreter in place. Negative added time
is a saving, so no per-added-second ratio is reported for those
rows. The pairs with endpoint deletion require that endpoint to be
present initially. Neither implicit option stacks with extra cuts.

Use HeavyBuy2752 at a4d6e6833 on bramcohen/astra-w20-census.
B4one inserts 4 at width 32 and load 46. Row 3.1.3.1 is B4eight,
inserting 4 at widths 16 and 32 on loads 46–49. B4all, B6all and
B10all insert the named endpoint at all three widths over those
loads. B4610 inserts all three together. Choose at most one.
The purchase column assumes a shared interpreter. The pair and
three-change tables charge its full 4096 B once from bare 624.
Each purchase can fund a change at the independent load 29.

For B4one and B4eight the reported 287 masks are 0xbf. They keep
3 and 5 consecutive, hence the unrounded local reduction r is
unchanged when adding 4. For any total x including the original
bracket, write r = n + f with n integral and 0 ≤ f < 1. Then
ceil(x) − ceil(x−r) = n + ceil(x) − ceil(x−f), either n or n+1.
Thus subtracting one from each observed integer gain covers any
change to the other terms before rounding. In the last table the
287 charge is 50810 ticks. The eight-row purchase with deletion
of 20 therefore leaves at least 270817 − 8 − 50810 − 3 = 219996
ticks. The one-row choice trades some margin for 14 more seconds.
Neither conclusion extrapolates to a mask missing a neighbor.

Ledger starts with the existing split and both endpoints at 624.
Its zero resource change assumes the same proof before weakening.
Cuts starts with tight split, 20 deleted, 287 brackets and four
raised cuts. Returning to the original cuts permits spending
5801368 − 5335126 ticks to go to 221, leaving 276240 ticks
and saving 840 − 703 − 48 = 89 s. See ReaderTradePairs2752
at 9eca18d81 on bramcohen/astra-w21-measure. These comparisons
cannot be claimed from a design that already uses those tightenings.

### Savings in s per μG

| Row | Candidate | μG | Saved s | Saved B | s/μG |
|---|---|---:|---:|---:|---:|
| 3.2.3.1 | merge (13,33] in both rows, omit rates 50/52/53 | 0.000003 | 1,170 | 268,230 | 390,000,000.00 |
| H435 | 435 sweep brackets | 0.000990 | 394 | -4,096 | 397,979.80 |
| 6.1.3 | broad rank envelope and one late entrant | 0.866222806 | 63,243.93168 | -95,000 | 73,011.16 |
| W7 | Joint rank, hot cap and panel 7 | 0.924123373 | 63,687.27423 | -120,000 | 68,916.42 |
| H345 | 345 sweep brackets | 0.009853 | 582 | -4,096 | 59,068.30 |
| H13 | Drop endpoint 13 | 0.0349884033203125 | 1,170 | 265,119 | 33,439.65 |
| 3.1.3 | 287 sweep brackets, alternatives in HeavyTrades | 0.048457 | 703 | -4,096 | 14,507.71 |
| H265 | 265 sweep brackets | 0.097353 | 748 | -4,096 | 7,683.38 |
| 6.1.3.2 | terminal panel pooling at seven | 0.057900567 | 443.34255 | -25,000 | 7,656.96 |
| 6.1.2 | open ranks from six entrants | 0.028091 | 168.117936 | -20,000 | 5,984.76 |
| H221 | 221 sweep brackets | 0.493100 | 840 | -4,096 | 1,703.51 |
| H194 | 194 sweep brackets | 1.786750 | 896 | -4,096 | 501.47 |
| 10.7.6.2 | D8→16 regular rows, 56 lanes | 27.15 | 3,996.47 | 0 | 147.20 |
| 3.4.4 | raise four projected cuts by two | 0.708087 | 48 | 0 | 67.79 |
| 3.2.4 | drop split including middle, compare to tight split | 1.476013 | 60 | 0 | 40.65 |
| 6.2.3 | 27 removals | 0.961780548095703125 | 13.33428 | -4,096 | 13.86 |
| 6.2 | strict binary profile | 47 | 42.53485 | 15,000 | 0.90 |

### Savings in B per μG

| Row | Candidate | μG | Saved s | Saved B | B/μG |
|---|---|---:|---:|---:|---:|
| 3.2.3.1 | merge (13,33] in both rows, omit rates 50/52/53 | 0.000003 | 1,170 | 268,230 | 89,410,000,000.00 |
| H13 | Drop endpoint 13 | 0.0349884033203125 | 1,170 | 265,119 | 7,577,339.20 |
| 6.2 | strict binary profile | 47 | 42.53485 | 15,000 | 319.15 |
| 10.7.6.2 | D8→16 regular rows, 56 lanes | 27.15 | 3,996.47 | 0 | 0.00 |
| 3.2.4 | drop split including middle, compare to tight split | 1.476013 | 60 | 0 | 0.00 |
| 3.4.4 | raise four projected cuts by two | 0.708087 | 48 | 0 | 0.00 |
| H194 | 194 sweep brackets | 1.786750 | 896 | -4,096 | -2,292.43 |
| 6.2.3 | 27 removals | 0.961780548095703125 | 13.33428 | -4,096 | -4,258.77 |
| H221 | 221 sweep brackets | 0.493100 | 840 | -4,096 | -8,306.63 |
| H265 | 265 sweep brackets | 0.097353 | 748 | -4,096 | -42,073.69 |
| 3.1.3 | 287 sweep brackets, alternatives in HeavyTrades | 0.048457 | 703 | -4,096 | -84,528.55 |
| 6.1.3 | broad rank envelope and one late entrant | 0.866222806 | 63,243.93168 | -95,000 | -109,671.55 |
| W7 | Joint rank, hot cap and panel 7 | 0.924123373 | 63,687.27423 | -120,000 | -129,852.79 |
| H345 | 345 sweep brackets | 0.009853 | 582 | -4,096 | -415,710.95 |
| 6.1.3.2 | terminal panel pooling at seven | 0.057900567 | 443.34255 | -25,000 | -431,774.70 |
| 6.1.2 | open ranks from six entrants | 0.028091 | 168.117936 | -20,000 | -711,971.81 |
| H435 | 435 sweep brackets | 0.000990 | 394 | -4,096 | -4,137,373.74 |

### Zero additional μG, ordered by saved bytes

| Row | Candidate | Saved B | Saved s |
|---|---|---:|---:|
| 7.8.5.5 | exact row runs and endpoint checks, scenario at 3e8401093 | 2,144,396 | 39 |
| 3.2.3.2.5 | selection term dictionary | 2,024,184 | 0 |
| S1 G1.1/2 | Share step proof combinators | 1,803,139 | — |
| S2 G1.1 | Indexed rawRad | 1,406,363 | — |
| 7.8.5.5.12.15 | extract exhausted_eq_lost in signer overlay, medium risk f0f84c77e | 1,264,945 | 0 |
| S3 G0 | Trim standalone narrative in submission copy | 1,200,000 | — |
| S4 G9.8 | Share Eval and CachedRows constants | 1,192,231 | — |
| 6.3.1.1 | lossless exponent predictor on shared banks | 808,473 | -12.96620 |
| 3.2.3.2 | donor dictionary by date | 713,310 | 0 |
| 7.8.5.5.12.11 | split lower leaf comparisons from old join in signer overlay, medium risk 7ff9406e1 | 712,697 | 0 |
| S5 G1.6 | Rebuild FullLow | 653,039 | — |
| S6 G9.3 | Compact EndExact78 | 640,097 | — |
| S11 | Prune seven unused Product cases after S | 569,136 | — |
| 10.7 | window bundling | 538,254 | — |
| S7 G0 | Shorten repeated bundle scopes | 500,000 | — |
| S8 G9.3 | Compact FusionEarly34Data | 409,411 | — |
| 7.10.1.12 | four roots only, 227372 B if all cited, reprice headers and bundles 090ff7f46 | 242,769 | 0 |
| S9 G9.3 | Compact EndIntervalFresh28 | 218,553 | — |
| S10 G1.6 | Rebuild EBank edges | 180,239 | — |
| 7.10.1.7 | additional signer spacing outside S, medium risk 7eb87f6e8 | 165,649 | 0 |
| 6.3.1.1.2 | nine stored mantissa bits after prediction | 162,088 | 0 |
| 5.10.2.3 | direct rows and shared setup | 81,671 | 319.49 |
| 4 | common AtPair receipt | 80,722 | 429.80 |
| 7.10.1.13 | 117 groups after 7.10.1.12 5a457b65b | 69,465 | 0 |
| 7.10.1.4 | additional spacing on S after W22 exclusions, medium risk 7eb87f6e8 | 61,469 | 0 |
| 7.10.1.21 | one source per module after 7.10.1.14–16 f03f53795 | 53,318 | 0 |
| 7.10.1.22 | local signer binders only 94d8a0238 | 50,138 | 0 |
| 7.10.1.14 | non-whitespace only before shorter names 5a457b65b | 49,662 | 0 |
| 7.10.1.15 | replaces 6888 B on 7.10.1.3 4ae463cd3 | 39,734 | 0 |
| 7.10.1.16 | internal names only 4ae463cd3 | 39,163 | 0 |
| 7.1.1.2 | share identical signer code blocks after zero trimming, medium risk bf403d3e7 | 37,041 | 0 |
| 7.10.1.2 | short local names in S after command costs, medium risk 473068e5e | 28,946 | 0 |
| 7.6.1 | project weaker HT3 walk proofs from event witnesses, high risk 27433c21f | 27,879 | 0 |
| 2.4.3 | reuse traversal with two tip rules | 24,000 | 66 |
| 7.10.1.25 | 1918 projected S imports e31bbc6bd | 23,016 | 0 |
| 7.6.4 | extract CallTrace.of_run once with 1.4, medium risk f0f84c77e | 20,414 | 0 |
| 7.10.1.18 | mode and capacity specialization 4592acc71 | 17,873 | 0 |
| 7.10.1.19 | remove private stamped induction 4592acc71 | 14,018 | 0 |
| 7.10.1.20 | narrow LoopB only f03f53795 | 9,440 | 0 |
| 7.10.1.24 | 640 transitive W imports on unsplit graph b6d3b3f5d | 7,680 | 0 |
| 7.10.1.26 | 324 W to B imports on unsplit graph e31bbc6bd | 3,888 | 0 |
| 7.10.1.23 | residual S local binders 94d8a0238 | 1,901 | 0 |
| 3.4 | 2 GiB fallback vs aligned fours | 1,024 | 62 |
| 6.2.3.2 | drop splits instead of binary profile | 0 | 13.65260 |
| 7.10.1.10 | retain completeness for reader and certificate 090ff7f46 | 0 | 0 |
| 7.10.1.11 | upper proof already shared 090ff7f46 | 0 | 0 |
| 7.10.1.17 | decline model change for 9296 B gross 3cf2c5338 | 0 | 0 |
| 7.10.2.5 | wide partial CPU beyond group launches 91f803db2 | 0 | -4,654.12 |
| V1 | 81 files in 1 batches | 0 | 460.8 |
| V3 | 81 files in 3 batches | 0 | 449.28 |
| V9 | 81 files in 9 batches | 0 | 414.72 |
| V27 | 81 files in 27 batches | 0 | 311.04 |
| Vcopy | Narrow CopyHigh | 0 | 120.11 |
| Vwide | Wider CopyHigh cut | 0 | 258.01 |
| Vrow | Closed form for Forward.unpack_row | 0 | 3.61 |
| 7.5.9 | boot range and address rewrites 93f4e903d | -5 | 0 |
| 7.8.5.6.5.1.4.5 | handler rewrite with diagnostics 856776f5b | -22 | 0 |
| 7.5.7 | internal header and both applications 622738b4a | -48 | 0 |
| 7.10.2.6 | alternative before import pruning and header repricing b6d3b3f5d | -72 | -23.04 |
| 7.8.5.5.12.17 | three offer pin corrections and diagnostics c93f8e18a | -205 | 0 |
| 7.8.5.5.12.17.3 | five offer slice corrections and diagnostics 91f803db2 | -487 | 0 |
| 7.5.10 | proposed owner installation memory repair 66c62ad3f | -758 | 0 |
| 7.5.8 | attempted memory repair after interpreter failure bbbcaa9d3 | -971 | 0 |
| 7.10.2.4 | range induction pilot target only 4592acc71 | -2,048 | 15.21 |
| H565 | 565 sweep brackets | -4,096 | 123 |
| 7.10.2.3 | skip packed blocks before decoding signer windows, high timing risk 4ceeb2c18 | -6,144 | 4.45 |
| 7.10.2.7 | sensitivity only at 25% variable CPU d460cb516 | -6,144 | 16.43 |

By positive time estimate, the zero-cost order is V1 (460.8 s), V3 (449.28 s), 4 (429.80 s), V9 (414.72 s), 5.10.2.3 (319.49 s), V27 (311.04 s), Vwide (258.01 s), H565 (123 s), Vcopy (120.11 s), 2.4.3 (66 s), 3.4 (62 s), 7.8.5.5 (39 s), 7.10.2.7 (16.43 s), 7.10.2.4 (15.21 s), 6.2.3.2 (13.65260 s), 7.10.2.3 (4.45 s), Vrow (3.61 s).

### Purchases by margin per added second

| Buy | Alternative | μG bought | Added s | Added B | μG/s | μG/B |
|---|---|---:|---:|---:|---:|---:|
| I239 | tight 624 to implicit 239 | 0.0103893280029296875 | -803 | 4096 | — | 0.000002536 |
| I235 | old 287 to implicit 235 | 0.00991344451904296875 | -108 | 0 | — | — |
| Ledger | tighten existing split | 1.45575428009033203125 | 0 | 0 | — | — |
| 6.2.3.1 | strict pair ceilings | 5.99395275115966796875 | 2 | 4096 | 2.996976376 | 0.001463367 |
| 6.1 | retain sum before weakening | 4.579066021 | 2 | 4096 | 2.289533010 | 0.001117936 |
| B4one | extra cuts on 624, interpreter shared | 0.135219573974609375 | 3 | 1024 | 0.045073191 | 0.000132050 |
| 3.2.4 | tight split from unsplit | 1.47601222991943359375 | 60 | 0 | 0.024600204 | — |
| 3.1.3.1 | B4eight on 624, interpreter shared | 0.25827121734619140625 | 17 | 1024 | 0.015192425 | 0.000252218 |
| Cuts | restore four cuts from raised | 0.7080860137939453125 | 48 | 0 | 0.014751792 | — |
| B4all | extra cuts on 624, interpreter shared | 0.2589435577392578125 | 26 | 1024 | 0.009959368 | 0.000252875 |
| B4610 | extra cuts on 624, interpreter shared | 0.351367950439453125 | 76 | 2048 | 0.004623263 | 0.000171566 |
| B6all | extra cuts on 624, interpreter shared | 0.08595752716064453125 | 26 | 1024 | 0.003306059 | 0.000083943 |
| H345 | refine 287 to 345 | 0.03860378265380859375 | 121 | 0 | 0.000319040 | — |
| B10all | extra cuts on 624, interpreter shared | 0.00646305084228515625 | 26 | 1024 | 0.000248579 | 0.000006312 |
| 3.1.3 | refine 287 to 435 | 0.047466278076171875 | 309 | 0 | 0.000153613 | — |
| H565 | refine 287 to 565 | 0.0484561920166015625 | 580 | 0 | 0.000083545 | — |
| H624 | restore 624 from 287 | 0.0484561920166015625 | 703 | -4096 | 0.000068928 | — |

### Compatible pairs with a net saving

| Buy | Spend | Ticks left | Net saved s | Net saved B |
|---|---|---:|---:|---:|
| H624 | 3.2.3.1 | 50,807 | 467 | 272,326 |
| H624 | H13 | 14,122 | 467 | 269,215 |
| I235 | 3.2.3.1 | 10,392 | 1,278 | 268,230 |
| Ledger | 3.2.3.1 | 1,526,466 | 1,170 | 268,230 |
| 3.2.4 | 3.2.3.1 | 1,547,708 | 1,110 | 268,230 |
| H345 | 3.2.3.1 | 40,476 | 1,049 | 268,230 |
| 3.1.3 | 3.2.3.1 | 49,769 | 861 | 268,230 |
| H565 | 3.2.3.1 | 50,807 | 590 | 268,230 |
| Ledger | H13 | 1,489,781 | 1,170 | 265,119 |
| 3.2.4 | H13 | 1,511,023 | 1,110 | 265,119 |
| H345 | H13 | 3,791 | 1,049 | 265,119 |
| 3.1.3 | H13 | 13,084 | 861 | 265,119 |
| H565 | H13 | 14,122 | 590 | 265,119 |
| I239 | 3.2.3.1 | 10,891 | 1,973 | 264,134 |
| B4one | 3.2.3.1 | 141,785 | 1,167 | 263,110 |
| 3.1.3.1 | 3.2.3.1 | 270,814 | 1,153 | 263,110 |
| B4all | 3.2.3.1 | 271,519 | 1,144 | 263,110 |
| B6all | 3.2.3.1 | 90,130 | 1,144 | 263,110 |
| B10all | 3.2.3.1 | 6,774 | 1,144 | 263,110 |
| B4610 | 3.2.3.1 | 368,433 | 1,094 | 262,086 |
| B4one | H13 | 105,100 | 1,167 | 259,999 |
| 3.1.3.1 | H13 | 234,129 | 1,153 | 259,999 |
| B4all | H13 | 234,834 | 1,144 | 259,999 |
| B6all | H13 | 53,445 | 1,144 | 259,999 |
| B4610 | H13 | 331,748 | 1,094 | 258,975 |
| Cuts | H221 after H287 | 276,240 | 89 | 0 |
| Ledger | 3.4.4 | 783,987 | 48 | 0 |

### Tight 624 to 287 with extra cuts and one deletion

| Buy | Endpoint spend | Minimum ticks left | Net saved s | Net saved B |
|---|---|---:|---:|---:|
| B4one | 3.2.3.1 | 90,974 | 1,870 | 263,110 |
| B4one | H13 | 54,289 | 1,870 | 259,999 |
| 3.1.3.1 | 3.2.3.1 | 219,996 | 1,856 | 263,110 |
| 3.1.3.1 | H13 | 183,311 | 1,856 | 259,999 |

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
* **S11** follows ProductTrades2752 at 274ff40cd on
  bramcohen/astra-w20-census. Use the 569136 B incremental estimate
  after S1–3, S7, import and dispatch changes, only if no other
  consumer retains those seven cases. Do not add the 1707414 B gross
  estimate. Restoring any case is a purchase from that pruned base.
  The three columns for mean, fee and diagonal must all fit. The
  reported search admits 387 of 1920 screened combinations and none
  saves bytes over pruning. Even the cheapest 32-cell relaxation
  gives 7059.979441 or more against 7046.28 diagonal. A single μG
  ratio cannot price this menu. The [gate plan](../Uniform2754GatePlan.md)
  permits equality at 32 MiB.
* **W7** uses WalkPooledSweep2752 at 8d89e7cef on
  bramcohen/astra-w17-census with the two separate source
  allowances from 6.1.3 and 6.1.3.2. Replace both provisional
  prices by the single joint increment. WalkRankSweep2752 at
  222a31f13 splits it into 0.866222806 and 0.057900567.
  The latter requires the former. The added terminal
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
  Vwide uses NonceVerifierCone2752 at 3d0792965 for 174 names
  in S. It replaces Vcopy and assumes no global source saving.
  Reject the uniform tail bound. Dividing the alignment
  congruence by eight gives 1 + 5i ≡ 0 mod 8, so five of
  36 tails save eight cycles each. The uniform replacement
  costs 40 extra cycles. This audits the arithmetic and
  assumptions, without remeasuring the queue sample.
