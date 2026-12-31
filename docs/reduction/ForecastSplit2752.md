# How much of the 34282209 B forecast is on the integrated route?

The **727777 B excess** is conditional. The integrated manifest has
408765287 raw B in 9194 modules. FullRoute prices a different graph
with pooled discounts, removals and future proofs. Its ledger cannot
uniquely attribute every byte to a source file. In particular no
measured remaining implementation gap can be inferred from 727777.

## Reconciled split

Use the explicit whole-file purchases below as the evidence boundary.
A requires a full raw debit and the same module name, size and SHA-256
in the 41-root manifest. B requires a pinned complete Lean source at
the charged size without such a match. C takes every remaining net
charge, including discounted existing code, scaled replacements,
partial edits, unlinked designs, reserves and work still to write.
C is not a count of missing Lean. Adding further verified purchases
would move bytes from C into A or B without changing the total.

| Forecast charge | A verified as built | B written off route | C projected or unresolved |
|---|---:|---:|---:|
| Programs | 0 | 146818 | 10338349 |
| Reduction | 0 | 228926 | 6124793 |
| Other few-time proofs | 0 | 269094 | 5647737 |
| Product | 0 | 271469 | 1504834 |
| LargeFirst and HighSource | 0 | 67670 | 1604569 |
| Tree and search | 0 | 191240 | 1471450 |
| History | 0 | 8568 | 1498690 |
| Chain | 0 | 0 | 1475156 |
| Interior | 0 | 125097 | 694977 |
| Support | 0 | 98346 | 502261 |
| IncompleteD and LatePrefix | 0 | 144120 | 440442 |
| Replay | 0 | 29956 | 428828 |
| Front | 0 | 86385 | 195237 |
| Shared | 0 | 0 | 272971 |
| Retained | 0 | 253097 | 0 |
| Assembly | 0 | 0 | 161129 |
| **Total** | **0** | **1920786** | **32361423** |

Zero in A is a lower bound under this test. There is substantial
code reuse. Of 13954 frozen sources, 6589 match the manifest by
name and digest, representing 39621979 raw B and 19259327 B at
the earlier role prices. None of the 13954 individual role prices
equals its written size. Those earlier prices precede the later
substitutions. Assigning them to A would conflate two ledgers.
The 609 named source purchases in B are disjoint and all fail the
manifest identity test. Their Git presence says nothing about kernel
acceptance, reachability or coexistence on a single branch.

## Ten largest C rows

Raw columns are comparators, since a pooled net charge can lack
a raw object. Use the 13954 frozen names classified as in FoldPlan
after excluding the names in the purchase register. Frozen B sums
their written lengths. Manifest B counts int3 files of those names
at int3 lengths, even for changed content. Neither column accounts
for new names or removes every superseded predecessor. The rows
are sorted on C, and the comparison columns must not be added to it.
Paper references below are at d36296ba6 in docs/reduction unless noted.

| Rank and row | C projected B | Frozen B | Manifest B by name | Paper |
|---|---:|---:|---:|---|
| 1 Programs | 10338349 | 15030600 | 3541722 | FullRoute2752, RoleComparison2752 |
| 2 Reduction | 6124793 | 7413414 | 5071885 | ShellInterfaces2752, ShellTrials2752 |
| 3 Other few-time | 5647737 | 8747523 | 3370694 | FoldPlan2752, OutsideLedger2752 |
| 4 LargeFirst and HighSource | 1604569 | 2443773 | 759991 | FirstBook2752, RollingExtrema2752 |
| 5 Product | 1504834 | 15065720 | 15065720 | ProductStatus2752, ProductGroups2752 |
| 6 History | 1498690 | 2681927 | 2681927 | OutsideBackward2752, HistoryImports2752 |
| 7 Chain | 1475156 | 8262682 | 2596766 | ChainStatus2752, FoldPlan2752 |
| 8 Tree and search | 1471450 | 2194686 | 858149 | LowRuns2752, SearchDiffProposal2752 |
| 9 Interior | 694977 | 1933026 | 40528 | InteriorScaled2752, InteriorShares2752 |
| 10 Support | 502261 | 1047029 | 1031336 | TreeGroups2752, AliasStage2752 |

Within rank 3 the **Rim** subset is 141441 projected B against
1958539 written B for 15 surviving sources. EndExact78Closed2752
alone is 113086 against 1917126. The remaining fourteen contribute
28355 against 41413. These are included in C. The entire manifest
prefix has 771 sources and 360606457 B. See RouteTen2752 at 5797eaf7c
and ResidualMix2752 for the assumed Fusion cut. Do not infer that
the missing graph has been compressed by the difference.

## Reproduction

Run docs/reduction/scripts/ForecastSplit2752.py for the named
purchases. Append the pack41 members TSV for the manifest test.
Also append the frozen scope directory, role report and path to
IssuedRoots2752.py from d36296ba6 for the comparison columns.
The script pins the manifest digest. It reads the forecast through
RouteTen2752.py and checks every source object. The Product branch at
2e6db970a supplies 94641 B in 22 helpers, 39358 B in three bank files
and 128196 B in 81 rank files. Those 81 files match ProductGroups2752
output byte for byte. This moves 157926 B from C to B relative to
76aab5b5a, without altering the forecast. The two sheet suppliers remain in C because their
charge uses the transfer factor, even though source trials exist.
Net client changes, such as a few extra import bytes, stay with
the budgets they adjust. No extra credit for source shortening.

## Branches for B

The script lists module names per revision. Each branch below contained
its pinned object at the census. Branches can move. Use the full SHA.

| Budget | Files | Raw B | Branch | Commit |
|---|---:|---:|---|---|
| First | 18 | 46440 | bramcohen/astra-w23-firstbook | `0f0858b95d3a9175b81cec3fddc1c2b2c979a03a` |
| First | 3 | 18962 | bramcohen/astra-w23-rolling-extrema | `3be20c4744a14bc12ab007fdffed334d5a579dde` |
| First | 1 | 2268 | bramcohen/astra-w21-carrier-inverse | `7f08d4bf5fca1f97dc040cde46b1db6c30fe39a6` |
| Front | 10 | 26108 | bramcohen/astra-w23-front-buckets | `0572f3b2e835abb43dbb344abb4bb716e61658bc` |
| Front | 1 | 4113 | bramcohen/astra-w23-selection | `41b772b9615ef181b210eb23407913d048ea7134` |
| Front | 8 | 25662 | bramcohen/astra-w17-frontfull | `b33990c64e216c656b7f5723dc8fcd885ffc5d21` |
| Front | 52 | 30502 | bramcohen/astra-w23-selectors | `d94caa134b9a7f21655a08c8834d8e1a28516bed` |
| Gap | 1 | 2652 | bramcohen/astra-w17-cut-inverse | `434ccedfe6912bbf4cf517fe005400a89b1d93f1` |
| Gap | 10 | 140513 | bramcohen/astra-w23-incomplete | `96a650fc4e8526ebcbafd6b44aff652bb633392e` |
| Gap | 1 | 955 | bramcohen/astra-w21-late-budget | `a9d7c0ed663f9f9421997f538a55a6b5e3ae7aeb` |
| History | 1 | 5172 | bramcohen/astra-w23-outside | `25db2a550b42fb334b072699597ea1645ff6a671` |
| History | 1 | 3396 | bramcohen/astra-w17-history-fibres | `9a90e5fb3fa0d34c58315726a5f0a3f93d75f79c` |
| Interior | 25 | 42438 | bramcohen/astra-w23-firstbook | `0f0858b95d3a9175b81cec3fddc1c2b2c979a03a` |
| Interior | 7 | 17026 | bramcohen/astra-w23-grants | `13f413ef6ba12dc49dc24db38ebb663e63512f39` |
| Interior | 1 | 4212 | bramcohen/astra-w21-frozen-quote | `15c95e212c6b16f506005b8744b9f34b5c237afc` |
| Interior | 9 | 28150 | bramcohen/astra-w23-ordered-pool | `5e33aa9c99b759db374ee50c99fd5a4bdec10d24` |
| Interior | 3 | 7468 | bramcohen/astra-w17-interior-separate | `d3a9074ff24a7c18273be6a73088ffb06c001b21` |
| Interior | 2 | 25803 | bramcohen/astra-w23-selectors | `d94caa134b9a7f21655a08c8834d8e1a28516bed` |
| OtherFTS | 6 | 2151 | bramcohen/astra-w23-exact-readout | `0829321d1b37757d7c2c110fa752afdb187616bc` |
| OtherFTS | 3 | 8735 | bramcohen/astra-w23-outside-paths | `3ccb87e8f10a5ed2f8fea61759e2eda1b8bd7c2c` |
| OtherFTS | 4 | 6632 | bramcohen/astra-w23-outside-paths | `69b36a4d8aaec73d610c2f63017018114e770359` |
| OtherFTS | 1 | 5780 | bramcohen/astra-w23-exact-readout | `7377c550e442085dd604a4cfdfef4ececb68bfc5` |
| OtherFTS | 3 | 6821 | bramcohen/astra-w23-outside-ledger | `792c8ac4f4e118048025e7707034dd41567d66e6` |
| OtherFTS | 1 | 3295 | bramcohen/astra-w23-source | `9526854db9855814bee8ae6d3aa38565e5559a64` |
| OtherFTS | 1 | 1996 | bramcohen/astra-w23-exact-readout | `a3a95671343eb85470bb92f1d2fc799eff913445` |
| OtherFTS | 1 | 21512 | bramcohen/astra-w23-exact-readout | `b3f5c657f6d7998d08b6a899ca464ca01ecc22bd` |
| OtherFTS | 62 | 63362 | bramcohen/astra-w23-load-quarters | `bdf7700cb20dbe322ef16990f332926fbfc22cb2` |
| OtherFTS | 1 | 11686 | bramcohen/astra-w23-selectors | `d94caa134b9a7f21655a08c8834d8e1a28516bed` |
| OtherFTS | 2 | 137124 | bramcohen/astra-w23-retained-delta | `dd3892580f1720c71538576107b48598f60d85f6` |
| Product | 106 | 262195 | bramcohen/astra-w23-finalp | `2e6db970ae8bcf6e0304e33b86be87096e2a0289` |
| Product | 1 | 9274 | bramcohen/astra-w23-exact-readout | `dc89429af9732dd09f3a17ed611399e94a25139d` |
| Programs | 1 | 695 | bramcohen/astra-w23-joint-definitions | `3f658e1acb350af5eea2e280e053f68d735b6027` |
| Programs | 5 | 18741 | bramcohen/astra-w23-joint-definitions | `55ad2c65fdd010e3497714cc3d84e7b3f689b6b7` |
| Programs | 1 | 966 | bramcohen/astra-w23-owner-imports | `5ea7ad0ca15b76fd626dca1ace7bca81cfa52fe9` |
| Programs | 2 | 20055 | bramcohen/astra-w23-exact-readout | `743f1e0e2346ca92138888b04fa625ec95e4347c` |
| Programs | 2 | 4056 | bramcohen/astra-w23-leaf-values | `952daf0533cd535c2704d3157b9dc372cc23754d` |
| Programs | 1 | 1496 | bramcohen/astra-w23-meter-join | `b1219b496214cfbede378656291bdf62bd51d78e` |
| Programs | 1 | 12236 | bramcohen/astra-w23-section-slices | `c321d5cdb7ee1a2a529b8e4f6fbcc695d87fe8c7` |
| Programs | 1 | 36908 | bramcohen/astra-w23-section-slices | `cab824e214c73d372b0f9da4c0ba050e9c8e3bbe` |
| Programs | 5 | 51665 | bramcohen/astra-w23-selectors | `d94caa134b9a7f21655a08c8834d8e1a28516bed` |
| Reduction | 7 | 63506 | bramcohen/astra-w23-readout | `14490518758ebf2a1810b076ff27c04bf9d2da9a` |
| Reduction | 7 | 13584 | bramcohen/astra-w21-pair-proposal | `32b94b58fcbc4168abad483ce36fe5f73d352826` |
| Reduction | 1 | 4063 | bramcohen/astra-w17-more-pairs | `33e3db33f5c7796ab4089e80b4641975f18ccca8` |
| Reduction | 2 | 35569 | bramcohen/astra-w23-live-pick | `66f1406e6672e7f755e6e2665ae40d636c9e872c` |
| Reduction | 4 | 9965 | bramcohen/astra-w23-search-int3b | `676b41292324ba40caffa28c187f90a9140ccb41` |
| Reduction | 4 | 15159 | bramcohen/astra-w23-frame-leaves | `81f3f79727e57e5d89ef3f32390b0bdd97b2fb60` |
| Reduction | 6 | 30773 | bramcohen/astra-w21-trio-reuse | `9f2138d9bb71a11fe70a17e147a1db92953844cd` |
| Reduction | 2 | 26382 | bramcohen/astra-w21-reader-marker | `cca222e11e1a55a0d2e85a78080825726aefd9e3` |
| Reduction | 3 | 13443 | bramcohen/astra-w23-selectors | `d94caa134b9a7f21655a08c8834d8e1a28516bed` |
| Reduction | 3 | 16482 | bramcohen/astra-w17-reader-gate | `e865aa37080ce30e13541b767b67e7280953f544` |
| Replay | 45 | 29956 | bramcohen/astra-w23-selectors | `d94caa134b9a7f21655a08c8834d8e1a28516bed` |
| Retained | 7 | 253097 | bramcohen/astra-w23-retained-delta | `dd3892580f1720c71538576107b48598f60d85f6` |
| Support | 2 | 5835 | bramcohen/astra-w23-joint-definitions | `0204acfda617aa6abdcc9b37e1767c4a567a9c30` |
| Support | 1 | 684 | bramcohen/astra-w23-joint-definitions | `0f8c9c2baf8813dd435af6c1b4c6f6336b40f6f3` |
| Support | 111 | 87254 | bramcohen/astra-w23-alias-joins | `1200eba18977c7e3f72ac4a817d3892d3328357a` |
| Support | 1 | 1143 | bramcohen/astra-w23-joint-definitions | `3f658e1acb350af5eea2e280e053f68d735b6027` |
| Support | 2 | 3430 | bramcohen/astra-w23-joint-definitions | `b09e0797a6e7167e4baa4e5f29315b576abe591b` |
| Tree | 9 | 46164 | bramcohen/astra-w23-diff-proposal | `02751b1064303a415530c66d292572027d751613` |
| Tree | 5 | 23110 | bramcohen/astra-w23-meter-join | `8c645b4c828caf699e71ec92737c038a28be681c` |
| Tree | 13 | 83934 | bramcohen/astra-w17-lowtriples | `93328f60f4733ba5ebf99058820a1bad95ffc712` |
| Tree | 8 | 34814 | bramcohen/astra-w23-meter-join | `b1219b496214cfbede378656291bdf62bd51d78e` |
| Tree | 1 | 3218 | bramcohen/astra-w23-mask-core | `e28834a6e4f5cbb293758734d94ffb85f0ef34cb` |
