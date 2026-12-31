# Reader resource trade census

Local proposal IDs for incorporation into the master census.
Stage 2 records a priced proposal, with no claim of implementation,
audit approval or measured replay. Evidence is on
bramcohen/astra-w19-supplier in docs/reduction. Each resource
column is a delta relative to the named scope. Zero CPU means
no credit claimed. These rows are alternatives, not a total.

| ID | Scope and change | Stage | Owner | Risk | Evidence | Δ μG | Δ B | Δ CPU s |
|---|---|---:|---|---|---|---:|---:|---:|
| W19.01 | ChainBinsPlane coefficient extraction | 2 | astra-w19 | high | 49cf9d049 ReaderTimeRank2752.md | 0 | +8000 | −40 |
| W19.02 | H G5.1 fuse suffix deletion | 2 | astra-w19 | high | 340ce7e29 ReaderSieveDelete2752.md | 0 | +12000 | −176 |
| W19.03 | H signer imports in 18 bundles | 2 | astra-w19 | high | 0ee8dd0c5 ReaderSignerImports2752.md | 0 | +4096 | −25.92 |
| W19.04 | S imports in 204 bundles instead of W19.03 | 2 | astra-w19 | high | 0ee8dd0c5 ReaderSignerImports2752.md | 0 | +4096 | −293.76 |
| W19.05 | H G4.1 MainR30 rounded packing | 2 | astra-w19 | medium | a93aacc5b ReaderFrontPacked2752.md | 0 | +3600 | −15 |
| W19.06 | H G4.1 Gaps linear shape | 2 | astra-w19 | medium | a93aacc5b ReaderFrontPacked2752.md | 0 | +2900 | −17 |
| W19.07 | Historical H G5.2 generate ticks and fold | 2 | astra-w19 | medium | 669d1dfaf ReaderTickFold2752.md | 0 | −59000 | −247 |
| W19.08 | Residual S internal names | 2 | astra-w19 | high | 9ee1ead29 ReaderShortNames2752.md | 0 | −100000 | 0 |
| W19.09 | G2 two passes of twenty front rates, overlaps W19.05 | 2 | astra-w19 | high | a6435d803 ReaderFrontRates2752.md and ReaderFrontWalk2752.md with scripts/ReaderFrontWalk2752.py | 0 | +90000 | −2600 |
| W19.10 | S MorePairs diagnostic table | 2 | astra-w19 | medium | b4cc862d6 ReaderPairErase2752.md | 0 | −108000 | 0 |
| W19.11 | S 1.6.3 share exact column checks | 2 | astra-w19 | low | 6c774c9ce ReaderColumnWeakening2752.md | 0 | −16000 | 0 |
| W19.12 | S proof leaves excluding W19.10 and W19.11 | 2 | astra-w19 | high | 04d849eef ReaderLeaf2752.md | 0 | −25000 | 0 |
| W19.13 | S generate Alias29PinWeightData certificates | 2 | astra-w19 | medium | ReaderPinWeights2752.md | 0 | −18000 | +5 |
| W19.14 | S printable cost input digits | 2 | astra-w19 | medium | ReaderCostDigits2752.md | 0 | −180000 | +20 |
| W19.15 | S sparse PairBatch inputs | 2 | astra-w19 | medium | ReaderPairSparse2752.md | 0 | −60000 | +10 |
| W19.16 | S G9.8 incremental above shared Eval and CachedRows S4 | 2 | astra-w19 | medium | ReaderAliasDigits2752.md | 0 | −230000 | +30 |
| W19.17 | S PairBatch repeated triple fold | 2 | astra-w19 | high | ReaderPairFold2752.md | 0 | +6000 | 0 |
| W19.18 | G2 share 38 tariff words with rowL | 2 | astra-w19 | medium | ReaderFrontCases2752.md and scripts/ReaderFrontCases2752.py | 0 | −10000 | +5 |
| W19.19 | G2 supplier sparse arms and mainTab, outside S | 2 | astra-w19 | medium | ReaderFrontPayload2752.md and scripts/ReaderFrontPayload2752.py | 0 | −750000 | +75 |
| W19.20 | Retained ArithmeticData LawBox trees, outside S | 2 | astra-w19 | high | ReaderLawBox2752.md and scripts/ReaderLawBox2752.py | 0 | −2300000 | +180 |
| W19.21 | Retained RankPacking generated profiles, outside S | 2 | astra-w19 | medium | ReaderRankProfiles2752.md and scripts/ReaderRankProfiles2752.py | 0 | −350000 | +60 |
| W19.22 | Retained arithmetic cross-tree references incremental on W19.20, outside S | 2 | astra-w19 | high | ReaderLawReuse2752.md and scripts/ReaderLawReuse2752.py | 0 | −380000 | +45 |
| W19.23 | Retained arithmetic Raw inputs outside S | 2 | astra-w19 | medium | ReaderFeeWords2752.md and scripts/ReaderFeeWords2752.py | 0 | −370000 | +40 |
| W19.24 | Retained direction and certificate proofs outside S | 2 | astra-w19 | high | ReaderQuoteForms2752.md and scripts/ReaderQuoteForms2752.py | 0 | −290000 | +90 |
| W19.25 | S SmallV wide dot recurrence | 2 | astra-w19 | high | ReaderSmallMoments2752.md and scripts/ReaderSmallMoments2752.py | 0 | +14000 | 0 |
| W19.26 | S SmallV selection diagonal | 2 | astra-w19 | high | ReaderSmallDiagonal2752.md and scripts/ReaderSmallDiagonal2752.py | 0 | +13000 | 0 |
| W19.27 | S SmallV packed diagonal instead of W19.26 | 2 | astra-w19 | high | ReaderSmallPacked2752.md and scripts/ReaderSmallDiagonal2752.py | 0 | +19000 | 0 |
| W19.28 | S SmallV packed wide dot table instead of W19.25 | 2 | astra-w19 | high | ReaderSmallPackedMoments2752.md and scripts/ReaderSmallMoments2752.py | 0 | +21000 | 0 |
| W19.29 | S SmallV date zero scalar check, exclude date zero from W19.25–28 | 2 | astra-w19 | medium | ReaderSmallInitial2752.md and scripts/ReaderSmallDiagonal2752.py | 0 | +9000 | 0 |
| W19.30 | S SmallV monotone endpoint checks at positive dates | 2 | astra-w19 | medium | ReaderSmallEndpoints2752.md and scripts/ReaderSmallDiagonal2752.py | 0 | +15000 | 0 |
| W19.31 | S SmallV one sign change incremental after W19.30 | 2 | astra-w19 | high | ReaderSmallTurn2752.md and scripts/ReaderSmallDiagonal2752.py | 0 | +16000 | 0 |
| W19.32 | S SmallV two sign changes incremental after W19.31 | 2 | astra-w19 | high | ReaderSmallTwoTurns2752.md and scripts/ReaderSmallDiagonal2752.py | 0 | +15000 | 0 |
| W19.33 | S SmallV declaration bodies excluding headers and diagnostics | 2 | astra-w19 | medium | ReaderSmallForms2752.md and scripts/ReaderSmallForms2752.py | 0 | −45000 | +28 |
| W19.34 | S SmallV terminal literals excluded from W19.33 | 2 | astra-w19 | low | ReaderSmallTerminal2752.md and scripts/ReaderSmallForms2752.py | 0 | −18000 | +3 |
| W19.35 | S Alias29MEval missing coordinate cancellations | 2 | astra-w19 | medium | ReaderMarkSupport2752.md and scripts/ReaderMarkSupport2752.py | 0 | +18000 | 0 |
| W19.36 | S Alias29MEval residual signed tables after W19.35 | 2 | astra-w19 | high | ReaderMarkSparse2752.md and scripts/ReaderMarkSparse2752.py | 0 | +26000 | 0 |
| W19.37 | S Alias29MEval generated declarations with original checks | 2 | astra-w19 | high | ReaderMarkForms2752.md and scripts/ReaderMarkForms2752.py | 0 | −32000 | +45 |
| W19.38 | S Alias29Eval active coordinate projection for checking | 2 | astra-w19 | high | ReaderEvalProjection2752.md and scripts/ReaderEvalProjection2752.py | 0 | +23000 | 0 |
| W19.39 | S Alias29Eval shared power sums instead of W19.38 | 2 | astra-w19 | high | ReaderEvalMoments2752.md and scripts/ReaderEvalMoments2752.py | 0 | +31000 | 0 |
| W19.40 | S Alias29Eval split updates incremental on W19.39 | 2 | astra-w19 | medium | ReaderEvalSplit2752.md and scripts/ReaderEvalMoments2752.py | 0 | +3500 | 0 |
| W19.41 | S marked moment elimination incremental on W19.36 and W19.39 | 2 | astra-w19 | high | ReaderMarkMoments2752.md and scripts/ReaderMarkMoments2752.py | 0 | +7000 | 0 |
| W19.42 | S Alias29FastRows two-field multi in unmarked table setup | 2 | astra-w19 | medium | ReaderEvalPair2752.md and scripts/ReaderEvalPair2752.py | 0 | +4500 | 0 |
| W19.43 | S FastRows compact count grid shared across marked and unmarked | 2 | astra-w19 | high | ReaderEvalGrid2752.md and scripts/ReaderEvalGrid2752.py | 0 | +13500 | 0 |
| W19.44 | S unmarked packed signed scan instead of W19.38–40 | 2 | astra-w19 | medium | ReaderEvalSigned2752.md and scripts/ReaderEvalSigned2752.py | 0 | +7500 | 0 |
| W19.45 | S marked difference construction by four face sums | 2 | astra-w19 | high | ReaderMarkFaces2752.md and scripts/ReaderMarkFaces2752.py | 0 | +11500 | 0 |
| W19.46 | S compact signed bins with two-stage spreading instead of W19.44 | 2 | astra-w19 | high | ReaderEvalScatter2752.md and scripts/ReaderEvalScatter2752.py | 0 | +18000 | 0 |
| W19.47 | S unmarked compact plane passes incremental on W19.46 | 2 | astra-w19 | high | ReaderEvalPlanes2752.md and scripts/ReaderEvalScatter2752.py | 0 | +6500 | 0 |
| W19.48 | Alias29CachedRows trees and proofs excluding RHS tokens | 2 | astra-w19 | medium | ReaderCacheForms2752.md and scripts/ReaderCacheForms2752.py | 0 | −80000 | +20 |
| W19.49 | Alias29Eval theorem forms with shared generator, excluding RHS | 2 | astra-w19 | medium | ReaderEvalForms2752.md and scripts/ReaderEvalForms2752.py | 0 | −6000 | +2 |
| W19.50 | S WarmPolicyData2752 plane and run tokens | 2 | astra-w19 | medium | ReaderWarmTokens2752.md and scripts/ReaderWarmTokens2752.py | 0 | −11000 | +4 |
| W19.51 | S RootGuardCertTables ten-bit columns | 2 | astra-w19 | medium | ReaderRootColumns2752.md and scripts/ReaderRootColumns2752.py | 0 | −3000 | +5 |
| W19.52 | S FastRows and MarkRows executable atom dictionary | 2 | astra-w19 | medium | ReaderRowAtoms2752.md and scripts/ReaderRowAtoms2752.py | 0 | −6000 | +2 |
| W19.53 | S SmallBuilt triangular matches and SmallReplay proofs | 2 | astra-w19 | medium | ReaderSmallArms2752.md and scripts/ReaderSmallArms2752.py | 0 | −11000 | +5 |
| W19.54 | S compact SmallReplay slots after W19.53 | 2 | astra-w19 | medium | ReaderSmallSparse2752.md and scripts/ReaderSmallSparse2752.py | 0 | +12000 | 0 |
| W19.55 | S merge SmallReplay bases 0–2 after W19.54 | 2 | astra-w19 | medium | ReaderSmallGroup2752.md and scripts/ReaderSmallGroup2752.py | 0 | +14000 | 0 |
| W19.56 | S factor SmallReplay by one coordinate after W19.54–55 | 2 | astra-w19 | high | ReaderSmallFibers2752.md and scripts/ReaderSmallFibers2752.py | 0 | +17000 | 0 |
| W19.57 | S SmallReplay signed 128/160-bit evaluation | 2 | astra-w19 | medium | ReaderSmallRadix2752.md and scripts/ReaderSmallRadix2752.py | 0 | +15000 | 0 |
| W19.58 | S Alias29Bundle safe constructors only | 2 | astra-w19 | medium | ReaderSafeBundle2752.md and scripts/ReaderSafeBundle2752.py | 0 | −7000 | +2 |
| W19.59 | S Alias29HeaderTickets tilt stream and rates | 2 | astra-w19 | medium | ReaderHeaderRates2752.md and scripts/ReaderHeaderRates2752.py | 0 | −10000 | +10 |
| W19.60 | S HeaderNumeric powUp residue bank | 2 | astra-w19 | medium | ReaderHeaderPowers2752.md and scripts/ReaderHeaderPowers2752.py | 0 | +6500 | 0 |
| W19.61 | S HeaderNumeric final price ratio | 2 | astra-w19 | medium | ReaderHeaderRatio2752.md and scripts/ReaderHeaderRatio2752.py | 0 | +8500 | 0 |
| W19.62 | S PairNumbers from 36 existing pair constants | 2 | astra-w19 | medium | ReaderPairNumbers2752.md and scripts/ReaderPairNumbers2752.py | 0 | −5000 | +4 |
| W19.63 | S Alias29WaveNumbers and WaveGaps generated witnesses | 2 | astra-w19 | medium | ReaderWaveForms2752.md and scripts/ReaderWaveForms2752.py | 0 | −13000 | +5 |
| W19.64 | S HeaderNumeric power intervals after W19.61 | 2 | astra-w19 | high | ReaderHeaderInterval2752.md and scripts/ReaderHeaderInterval2752.py | 0 | +6000 | 0 |
| W19.65 | S Alias29Sections sectionAt proofs after ImageSharing | 2 | astra-w19 | medium | ReaderSectionForms2752.md and scripts/ReaderSectionForms2752.py | 0 | −14000 | +3 |
| W19.66 | S three retained Alias29Images words after ImageSharing | 2 | astra-w19 | medium | ReaderImageWords2752.md and scripts/ReaderImageWords2752.py | 0 | −24000 | +4 |
| W19.67 | S both signer code lists after W2 block sharing and image trim | 2 | astra-w19 | medium | ReaderSignerWords2752.md and scripts/ReaderSignerWords2752.py | 0 | −49000 | +6 |
| W19.68 | S shared SignImage2752 payload after image trim | 2 | astra-w19 | medium | ReaderSignerData2752.md and scripts/ReaderSignerData2752.py | 0 | −50000 | +5 |
| W19.69 | S Alias29Alphabet multiplicities outside W19.68 | 2 | astra-w19 | medium | ReaderAlphabetForms2752.md and scripts/ReaderAlphabetForms2752.py | 0 | −10000 | +3 |
| W19.70 | S FinalP guard histogram literals with SS19 reserve | 2 | astra-w19 | medium | ReaderGuardHist2752.md and scripts/ReaderGuardHist2752.py | 0 | −30000 | +10 |
| W19.71 | S FastPairs input tables outside W19.69–70 | 2 | astra-w19 | medium | ReaderGuardTables2752.md and scripts/ReaderGuardTables2752.py | 0 | −3000 | +2 |
| W19.72 | S FastPairs scalar checks via FinalP guard histogram | 2 | astra-w19 | high | ReaderGuardProjection2752.md and scripts/ReaderGuardProjection2752.py | 0 | +13500 | 0 |
| W19.73 | S FinalP guard histogram marginals | 2 | astra-w19 | high | ReaderGuardMarginals2752.md and scripts/ReaderGuardMarginals2752.py | 0 | +12500 | 0 |
| W19.74 | S guard g1 prefix and suffix after W19.73 | 2 | astra-w19 | medium | ReaderGuardStair2752.md and scripts/ReaderGuardStair2752.py | 0 | +7500 | 0 |
| W19.75 | S guard g0 and g8 interval sums after W19.73 | 2 | astra-w19 | high | ReaderGuardRanges2752.md and scripts/ReaderGuardRanges2752.py | 0 | +18000 | 0 |
| W19.76 | S SmallSeed literals generated from Alias29Alphabet | 2 | astra-w19 | high | ReaderSeedForms2752.md and scripts/ReaderSeedForms2752.py | 0 | −18000 | +20 |
| W19.77 | S ColumnsTargets denominator exponents outside W19.11 | 2 | astra-w19 | low | ReaderTargetForms2752.md and scripts/ReaderTargetForms2752.py | 0 | −6000 | +1 |
| W19.78 | S Alias29Pooled branches if retained | 2 | astra-w19 | medium | ReaderPooledForms2752.md and scripts/ReaderPooledForms2752.py | 0 | −6000 | +3 |
| W19.79 | S Alias29Pooled.compatible if retained | 2 | astra-w19 | medium | ReaderPooledScan2752.md and scripts/ReaderPooledScan2752.py | 0 | +5000 | 0 |
| W19.80 | S Alias29Weights.checked if retained | 2 | astra-w19 | medium | ReaderExpHorner2752.md and scripts/ReaderExpHorner2752.py | 0 | +4000 | 0 |
| W19.81 | S five literal and adaptive contact bills if retained | 2 | astra-w19 | medium | ReaderContactBill2752.md and scripts/ReaderContactBill2752.py | 0 | +5000 | 0 |

Use half the W19.09 CPU delta for one pass. Keep the historical
H and current S populations separate. W19.10 through W19.12
reserve overlap with names and spacing. Before taking credit
verify the corresponding current modules and required diagnostics.

The replay manifest registers all 17 scripts for W19.65–W19.81.
The standard runner passed each with its pinned source revisions.
Sixteen entries pin the full output digest. The Horner entry
checks the stable source digest line and the script's exit status
because its last two lines report local arithmetic timings.
These checks leave stages and resource figures unchanged.

The same runner passed the 12 scripts for W19.53–W19.64 at
315d20a4c. All 12 entries pin the full output digest.

For W19.35–W19.52 the 18 rows cite 16 distinct scripts.
The five below require the external S sizes.tsv manifest with
SHA-256 430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13.
The standard runner records those five as skips. Passing that
manifest as the first argument reproduced these stdout digests
locally. EvalMoments covers both W19.39 and W19.40, and EvalScatter
covers both W19.46 and W19.47.

| Script | SHA-256 of stdout |
|---|---|
| ReaderEvalProjection2752.py | 60265bf20ea75d4cc2b6e09f0c3ad5fb93a33cfb70946b7a3b60f429cf545bb7 |
| ReaderEvalMoments2752.py | d582455681547b2e6f3e38e1d2630beb910d5d0c6f662782dcd175b69c54f5d3 |
| ReaderEvalSigned2752.py | f2e3c0a2fb9bbb5089e06c5f0ef66f4fdced18e59024da55766f403164eb663f |
| ReaderEvalScatter2752.py | 4985133bc6d70c33a32c04d5cf53f8a068241f79473f21d0a1af5a7d6c54168b |
| ReaderEvalForms2752.py | dc9e1b451a221779396cbd8442186ca467c9ebd8a86fb6b37709fc54854ede49 |

The other 11 passed the standard runner at 315d20a4c, with
full output digests pinned in replay.toml. This batch leaves
the proposal stages and resource figures unchanged.

The manifest now covers every Reader*.py script on this branch.
For W19.09, W19.12, W19.16 and W19.18–W19.34, the 13 added
entries represent 12 full-output runner passes and one
external-input skip. ReaderLeaf2752.py passed directly with the
same sizes.tsv and redirects.tsv of SHA-256
b015389242554292d940aec9436f35c6af95b2e8bf09d31a77696f3b0bc5766a.
Its stdout SHA-256 is
42ff43af9660a30f513eadac9ebdf73af9a6ee5a987ac438e8cc6235af61648c.

Of the 64 reader scripts, 58 are registered in these W19 batches.
The regular runner passed 52 of those and skipped six that
require external snapshots. All six passed when run directly
with their inputs. Five of the six inherited checks passed.
ReaderRowsShortLog2752 reproduced the inherited uncapped-image
digest assertion failure reported in W21's ReaderReplayAudit2752
at 7a38414de. The inherited manifest entry and both image
assertions are preserved. These are Python accounting checks
only and give no Lean or resource credit.

### Isolated replay of the inherited short-list check

At W19 fde69af30, SignLogCode2752 supplies 32,024 bytes
with the expected capped digest. SignLogImage2752 is a wrapper
with no local literal payload. The helper selects SignLogCode2752
when present, so the regular run reaches the uncapped assertion
with the capped input.

The W19 history already contains the original 32,024 uncapped
bytes in SignLogCode2752 at
65b842e45d25b5eabb3d9e939bbb1143a5835860. Its parent contains
the same bytes in SignLogImage2752. To isolate the fixture,
stage SignImage2752.lean and SignLogCode2752.lean from 65b842e45
in a temporary directory. Point the imported
Uniform2754WorkerThreeLogTail2752.SRC at that directory and run
the current ReaderRowsShortLog2752.py as __main__ in the same
Python process. This leaves the scripts and checkout intact.

The isolated run passed both image assertions and all 15 output
lines. Its stdout SHA-256 was
2713be75159bb2fcf460e731f3f4df9388b1a7f2c6dd4ab6ad22b94239fe9383,
identical to the inherited manifest. The ordinary runner still
selects the current fixture. No change was made to that entry.

### Reader manifest composition check

W19 at 1a605580d has 64 Reader manifest tables. W21 at
b69d44682 has 99. Their six common names are ReaderExchange2752,
ReaderFirstPass2752, ReaderMeasureProof2752, ReaderR9Proof2752,
ReaderRowsShortLog2752 and ReaderTop2752. Each common table
has equal parsed values at both pins. Shared cited notes and
script paths are byte-identical across the two snapshots.

A temporary reader-only overlay combined the 157 unique
manifest tables and 301 cited note and script paths.
The standard runner's --check accepted all 157 names.
This checks manifest composition, citations and helper
registration. It adds no new replay, Lean or resource result.

### Baseline reach of W19.78–W19.81

Both the frozen S module graph used by SPorts2752 and a textual
import walk at main 1c37db3f2 reach all six named Alias29 modules
from SecurityBands2752. Their combined 44,301 bytes in the
frozen S inventory are baseline source bytes.

| Modules | Witness edge or branch on the path from SecurityBands2752 |
|---|---|
| Alias29Pooled | FinalPDiagDischarge → Alias29Totals → Alias29HeavySum → Alias29Heavy → Alias29Tail → Alias29Normalize → Alias29Pooled |
| Alias29Mass and Alias29Weights | FinalPFromDrawsOffsetA → Alias29Trajectories → Alias29Product → Alias29Grid → Alias29Average → Alias29Mass → Alias29Weights |
| Alias29CostLiteral | LowBalance2752 → LocalFourHM1Fold → LocalFourHM1Joint → LocalFourHM1Caps → LocalFourHM1 → Alias29Balance → Alias29CostTight → Alias29CostLiteral |
| Alias29AdaptiveH and Alias29AdaptivePrices | LowBalance2752 → LocalFourHM1Fold → LocalFourHM1Joint → LocalFourHM1Caps → LocalFourHM1 → LocalFourM1 → Uniform2752PhysicalFour → Uniform2752M1 → Uniform2752Receipt → Uniform2754FinalLoads21 → Uniform2754FinalOccurrence21 → Uniform2754OrdinaryWhole → Uniform2754Ordinary → Uniform2754OrdinaryPrices → Alias29FifthPrices → Alias29AdaptiveH → Alias29AdaptivePrices |

The table omits the Uniform2752 prefix in the abbreviated
FinalP and LocalFour names. These are module paths. The current
load-cut candidate was not available as a complete source tree
for the same walk. The four proposal rows remain conditional
on the enacted route and retain their current resource entries.

### Independent replay of the marked row payload

scripts/ReaderMarkStripeCross2752.py updates the evidence for
W19.36 and W23.MS. It runs W23's serializer at 2c958aae7,
captures its three base85 payloads and decodes every entry.
Independently, it counts the signed corners from the W19.36
alphabet at 315d20a4c. These are the same alphabet bytes, Git
blob 21d0e0fc757c573723a6c367771f7d61d9278e72.

All 20,657 coordinates agree, including zeros. The three
payloads have 1,187, 2,338 and 1,974 nonzero entries and the
combined digest agrees with MarkStripe2752. This cross-check
supports the shared data only. Stages, Lean status and resource
figures are unchanged.

### Historical indices for the W23 FinalP duplicate check

This is evidence for the concrete R7/R7N trial in W23.PH,
ProofHeaders2752 at 889421dbe. The mounted lcbase1 and h1menu15
queue jobs each contain successful logs and declaration indices
for Uniform2752FinalPProductStepsR7, R7N and R8N. All six
sibling source files match the corresponding blobs at f480d41e.

For grouped_sectors_le_scaledCst, compare constant usages inside
the declaration spans from the two indices. Normalize the source
position relative to the theorem start and map the local R7 and
R7N module and namespace names to one name. Leave imported
module and constant names unchanged. In both jobs the two
multisets match exactly, with 197 distinct constant identities
and 1,312 usages in each. The only indexed RankStepHolds or
RankStepHoldsNarrow occurrence is at its section variable,
outside the theorem span. R8N's index resolves its step call
to Narrow.retained_sector_step_le from R6N and the grouped call
to Narrow.grouped_sectors_le_scaledCst from R7N.

Both versions of grouped_sectors_le_scaledCst printed
[propext, Classical.choice, Quot.sound] in both jobs.
The original R7N log reports 20.88 real seconds, 12.18 user
seconds and 6.86 system seconds in lcbase1, and 43.90 real
seconds, 8.65 user seconds and 4.73 system seconds in h1menu15.
These are observations of the current source files, with no
credit for a replacement. The index records named usages,
so the comparison leaves the elaborated parameter types
and the proposed replacement call for a queued check.

The f480d41e textual graph has 14 downstream modules of R7N.
The union of eight mounted jobs contains exact-source declaration
indices for nine of them. Across those exact-source indices,
R8N's one reference to Narrow.grouped_sectors_le_scaledCst was
the only recorded reference to an R7N constant. The other five
downstream modules lack an index in these jobs. At a4cf2683b
W23 changed precisely that call, redirected the import to R6N
and added the prefix_tree_bound axiom print. The replacement
job r7share1 is queued.

The updated four-file trial at 669eb88f6 reproduces W23's
RankReuse2752 replay of 117,159 raw bytes in the frozen S graph.
Applying the same four import lists to Int2 f480d41e and
following the mounted recovered sources, the two security module
closures lose only R7N, from 9,493 to 9,492 available names.
The same high-schedule source is unavailable before and after.
This compares module reach only. Neither the trial's Lean
status nor the resource figures change here.

### TrialUnion inputs and the Int3 integration boundary

Checked the 36 source blobs in W23's TrialUnion2752 at
cf2709a5b against its pinned digest. None shares a target
path with the High or Small TSV. The Low runs, short sieve
and rank-sharing trials have all their direct local imports
available from the 36 trial files or Int2.

The selection trial has one direct import outside those
sets and outside the High/Small TSVs,
Uniform2752RetainedSelectionCheck. This is 11,637 bytes at
2a54a2d0d, blob 85fa49fa37c5486a86cd69a6e38b061e7fd671b7.
It imports Uniform2752RetainedSelection, also outside Int2
and the two TSVs. Following the trial's source imports until
the existing or projected source boundary finds 120 further
local source names, including those two files. The pinned
selection revision has source for every name. This is a
port boundary check. The planned inventory may already
account for those files, and no additional charge or credit
is recorded here.

### Direct numerical replay of the Front slice

scripts/ReaderFrontSliceCross2752.py supplements W19.09's
Front evaluation evidence. It independently evaluates the
specific W23 FrontSlice slice_check at 29a5e9dab with the
early sieve enumerator pinned at 3ebc95883. Select the
short paths starting with arc 23, exclude the three-arc
zero-gap case and retain column 1. The 7 paths produce
72 records over 68 complete keys. At q=29, r=66 and
i=h=2, the direct maxima and the 25 nonzero route buckets
sum to the same literal in slice_check. This checks the
selected numerical input. It does not check the Lean
theorem or extrapolate to the complete Front population.

### Direct numerical replay of complete Front menus

The same early sieve supplies an independent check of the mask
representation in W23's FrontMask at a5b640126. Its 352,211
records form 84,457 complete keys and 109,725 partial menus
grouped by first arc, with 231 distinct terms. Of the complete
keys, 9,929 occur in several chunks. The decoded bitwise union
equals the direct term set at every key.

For column 1 and h=2 at q=29 and r=66, the two representations
give identical weighted maxima at each deletion level. Rounding
each of the three level sums and adding them reproduces the
RetainedFrontExtraR66 literal at 3ebc95883. Summing the chunk
maxima before those same roundings gives a strictly higher value
in this coordinate. scripts/ReaderFrontMaskCross2752.py replays
this check for W19.09. The census deltas and Lean status are
unchanged.

### Complete replay of the stored Front prices

scripts/ReaderFrontPackedCross2752.py checks the W19.09 numerical
input used by W23's FrontMenu at b2e03c189. It reads the two
retained tables at 2a54a2d0d and extracts their 16-bit dated slots
and 225-bit price fields by repeated division. The earlier sieve at
3ebc95883 supplies the 324 ordinary rows, and the triple formula
supplies the other 288 rows. All 4,284 values agree over the
612 cases. The complete row payload reproduces the published
FrontPrices report when combined with its group and menu counts.
This adds replay evidence for the existing row with zero change
to its census deltas or Lean status.
