# D1 ordered repair

## What is proved

Lean entry point `Uniform2754ChainRepairFinal.Plan.repairedPrice` takes an average of actual `permit` events to `baseMass × totalCensus`. It needs a `Plan.repairedCeiling` inequality on realized suffixes. `Uniform2754ChainRepairOrigins.Coins.reduces` converts this to `Coins.needed`, using uniformly drawn ranks and directions and no remaining chart probabilities. The next reduction `Uniform2754ChainRepairBound.Coins.packetCeiling` handles actual block transitions on the normalized paths. `Uniform2754ChainRepairLinked.Coins.pricedCeiling` connects these reductions to the 28/32 block sums and the forced terminal table. An intermediate reduction is `Uniform2754ChainRepairPlain.Coins.normalCeiling`. It suffices to give a nonnegative terminal majorant of the exact eight-slot table and the single inequality `Coins.normal` over the two ordered menus. The menus have unit costs, no seed populations, no chart weights and no tape or guard averages. They still carry labels, rank draws and two blocks of ordered offers. The combinatorial entry points are `Uniform2754ChainRepairStack.Coins.stack28` and `stack32`. These need one inequality per block, a terminal majorant and the resulting binomial average. `Uniform2754ChainRepairOrders.Coins.fixedReady` then eliminates the choice of future support from each block inequality and carries its payment via `reserves`. The current entry points are `Coins.receipt28` and `Coins.receipt32` from Receipt. `BlockBook` has four goals, comprising nonnegative fees, a numerical majorant for the explicit ticket recurrence, direct rank prices and binomial totals. The numerical interface is `Coins.Visits.closing` in ExactTotal. It supports any crossover count, including exact masks through three or through four. The full bound remains open.

The 488 modules including GapRoundQuote, GapSparseOctets and the two throughput pilots have passed Lean. The largest measured peak was 10.254 GiB. See `Uniform2754ChainRepairMetrics.jsonl` for file-level results.

- [x] Derive a local quota after accounting for previously paid labels and actual coverage on the full regular population. Pick up to two ordered labels per missing slot on that population. Remainders depend on the first credit. `Quota, Pays, Selection, Gather, Joint`.
- [x] Count new labels and overlaps with previously paid labels. Marked labels in a block are distinct and disjoint from direct labels, but later reuse is allowed. `Card, Match, Support`.
- [x] Group adjacent levels by credit and bound returns when the eligible paths form a Club. Carry the result to the next marker or terminal Input. `Band, Return, Input, Window`. For high counts `Ranks.visitMenu` permits maximizing over all missing subsets consistent with automatic visits. An incoming center rules out the full missing mask.
- [x] Replace unit-priced minimal records with actual weighted records. The selected earlier labels need only show the claimed occurrences. `Chart, Visibility, Paid, Join, Book, Weighted, Pricing, Shapes`.
- [x] At 36, keep actual active labels, clipped half-interval trails where direct coverage fails, and four guard winners. This retains carried centers without requiring discarded helpers to stay necessary after adding the centers. `Terminal, Anchored`.
- [x] Read a path at its first paid position. Retain the maximum realized charge for each ordered offer and chart. No summation over variant charges. `Anchor, Timing, Canonical, Max, TimedBook, Final`.
- [x] Recover both entry counts and fees directly from shape and offers. An earlier marked label is silent at 32. Direct labels are replayed from their first position. `Quote, Decode, Carry, Charges`.
- [x] Replace the suffix length powers of two by drawing complete tapes and retaining only records matching their suffixes. `Coins, Trace, Replay`.
- [x] Replace each recorded site by a site at time zero via the inverse of the fixed-turn map. One paid stage, the offer and this site determine the lag and offset on each matching tape. This makes the roster injective. `Rewind, Offset, Exposure, Stage, Fiber, Origins`.

## Remaining chain

- [x] Carry all scheduled marker occurrences through normalization. In a repeated label the second stamp must occur after the first stamp even when the first nominal depth spans the block boundary. `Pulse, Timeline, Marks`.
- [x] Recover all direct masks on the correct paid population. Labels paid later for the first time are inactive in an earlier block by definition and must be excluded from that earlier replay. `Slots, Direct, Early, Evidence`.
- [x] Transfer the selected terminal support and guard probes at 36. Prove that changing directions before the first paid event preserves the last eight ordinary slots and the two guard slots. `Phase, Dawn, Dusk, Sleep, Late, Finish`.
- [x] Carry exactly the centers at 32 and 36. Encode each distinct charged record by its two ordered offers, the direct label sets, the terminal set and the initial sites. `Carried, Packets, Bound`.
- [x] Replace fixed helper directions and summed sites with independent per-label populations of sites and complete 46-bit tapes. Check the sparsity condition for a group landing on a fixed site. `Source, Flatten, Population, Trials`.
- [x] Group each such population by the ordered offers and three label sets. Bound the contribution of any family by the cardinality of its successful configurations times its fee. `Grouping, Roles`. `Coins.roleCeiling` now takes arbitrary finite families of offer and label tuples. Its premise uses a product of per-label seed sets, filtered by the two block conditions and the terminal condition.
- [x] Split the contribution of each block by a valid direct run on each active label. Each marker becomes a predicate on its own label. Both carry the exact start and end sets. `Layers, Sections, Cross, Sequence`.
- [x] Resample the last two directions and terminal rank by a measure-preserving involution. Earlier marker sites reach at most slot 44, so these choices leave all prior charges fixed. `Shuffle, Rotated, Involution, Rerank, Renew, Refill`.
- [x] Restrict the terminal proof to exactly T, the selected support. Prove every noncentral member is in the charged set. The complementary labels contribute only the sizes of their surviving populations. `Trim, Sealed, Switched, Transfer, Post, Selected, PostBill, Outside, Average, Windowed, Closing`.
- [x] Separate the earlier ranks from the last two ordinary blocks. Set the fee for any unused noncenter to zero before expanding the terminal table. Only the term for all retained noncenters survives. `Forced, TailRank, Weave, Pass, Census, Branch, Loop, StageCap, Nested, Linked`.
- [x] Supply single-label direct and marker bounds for fresh seeds, passed centers, departures, repeated markers, and marks following departures. `Uniform, Handoff, Depart, Rate, Later, Released`. Direct departures price a return at 1/512 or better except when the final slot lies only eight layers away.
- [x] Apply the single-label bounds to the exact per-label sets in both passes. Eliminate the populations and reduce the physical histories to products of explicit local charges. `Credit, Clear, Roll, Inactive, Move, Roster, Pool, Lift, Ledger, Engine`.
- [x] Strip the initial population size from each factor. Apply each return penalty at the point of first reuse. Extract a rank mask bound on the actual active population. `Unit, Factor, Table, Plain, Masks`.
- [x] Keep separate marker depths and sharpen the return penalty when zero is absent from the offset set. In these interior classes a nine-step return is impossible. `Tenth, Single` prove the ten-step rule, capped by the remaining distance to 44. `Handoff, Credit, Roll, Unit` and all their consumers now use it.
- [x] Split ordinary rank draws between blocks, reconstruct a future population from the subsets of reused labels, and bound direct reuse costs at 28 and 32. `Part, Cohort, Rent`.
- [x] Combine one-block inequalities over fixed supports. Averages at 28 and 32 are independent. The entire contribution from 32 is bounded once per set of retained labels and incoming centers, after which a binomial sum recovers the unconditioned price. `Sheet, Fold, Open, Stack`.
- [x] Remove the future support sum from a single block. The direct reuse multiplicity is bounded by the number of subsets of the departed labels of a specified size. The remainder is a weighted sum over subsets of the marked labels. `Duties, Reserve, Borrow, Orders`.
- [x] Remove all ordered marker names by bounding the multiplicity of each ticket sequence with a falling factorial. `Tariff, Offered, Names, Bills, Script, Score`.
- [x] Replace arbitrary families of legal tickets by a finite recurrence over missing slots. The recurrence `descend` remembers the slot, total labels already paid and how many will be reused. Each row adds zero, one or two labels and is evaluated independently of label names. `Shift, Format, Descent, Receipt`.
- [x] Derive the repeated direct run operator from the physical population. The argument keeps the number of continuing labels and the set of slots still open. `Lane, LaneAdd, LaneCharge, LaneSum`.
- [x] Apply the high-count visit bound and derive the exact rank recurrence directly from the two independent four-slot rank distributions. No remaining role population, assignment, rank equality or exchangeability premise in `Visits.closing`. `LaneBound, ExactLane, ExactPass, ExactPeel, ExactTotal`.
- [x] Replace independent rank replay by a signed mask transform using four one-label coefficients per target word and mask. `Mobius, Basis, Linear`.
- [x] Reuse the existing terminal moment format exactly for every low-count rank price. `Visits.momentEq` reduces `uniformPrice` to a dot product of `moment8` with the signed continuation. `Quartet, Binomial, Moment`.
- [x] Rewrite the full signed terminal table as two applications of the same four-slot kernel. `Visits.twoKernels` is exact. `Visits.terminal` then takes two quote checks with an adjustable exact cutoff, using the same degree table as the 32 block for both terminal blocks. `Difference, Kernel, LastPair, LateBlock, Quoted`.
- [x] Compress the repair recurrence into six coefficients per slot and a triangular table with 45 entries per load and missing subset. `Fees.certified` converts upper bounds on the slot coefficients to numerical offers. `Six, SixRates, SixPool, SixSupply`.
- [x] For large loads bound all survivor counts and masks together by one common price multiplied by six per fresh label. `Fees.booked` and `Visits.payLast` apply to the regular and terminal blocks respectively. `Gross, GrossLast, SixUpper, SixEnvelope, SixBook`.
- [x] Use a common unsigned integer certificate for every direct mask and survivor distribution. A single packed evaluation recovers all output counts, and checking each subset moment certifies all disjoint mask weights. `MixLine, MomentTest, VisitTest, DigitTest, DotBound, IntegerTest, Zipped, Readout, GridRead`.
- [x] Reduce the integer certificates to executable mask scans. `FastProbe, SmallMask, FastVisit, GridBool, ProbePilot`.
- [x] Validate all 171 visit rows through total degree 17 with synthesized values and no stored grid. `Synth, Catalogue, VisitSeries, VisitsReady`.
- [x] Validate the first degree-five exact row at block 8, using two masks per kernel check to stay below 11 GiB. `Sectors, Row823`. To reproduce the exact row data use `python3 -B Uniform2754ChainRepairBundle.py` with `Uniform2754ChainRepairDigits.py`.
- [x] Verify all 36 exact rows and join them in ExactReady and Grids. `Integers.rawPrices` supplies the complete 28 and 32 suffix theorems from the defining integer recurrence. `Integers.priceBoth` allows any larger integer archive with checked component inequalities. Neither theorem needs further rank or mask inputs.
- [x] Bound each scalar slot fee by a nonnegative integer numerator divided by 2^148. Split positive-width tickets into seven possible widths with two depth types, use the existing count theorem, retain the 9/10 duration distinction, and round each fraction up to a multiple of 2^-64. `SixBand, SixShape, SixCap, SixRound, SixWeight, SixPair, SixPay, SixPrice, SixLimit`.
- [x] Run the integer forecast through all 14 tiers and three cuts. Worst relative discrepancy versus the scalable floating calculation on positive entries was 1.50e-13. Entries with price zero agree. `Uniform2754ChainRepairCost.cpp` gives the build line. Generate inputs with `python3 -B Uniform2754ChainRepairInputs.py DIR` and run the compiled program with the same DIR. Its projected.tsv rows store tier, cut, degree, numerator. Divide the numerator by the factorial of the degree and 2^128. Cut 36 uses tier 77 throughout. This check compares two arithmetic implementations, with formal replay still required.
- [x] Prove the integer rounding, binomial projection and final census identities. `Precision`.
- [x] Convert the mask envelopes, ticket rates, state shifts and regular block charges to nonnegative integer arithmetic. `Take, CoverInt, SlotInt, ReserveInt, TensorInt, FoldInt, BulkInt`.
- [x] Check that a replay archive using 42 significant bits for positive table entries has the same outer rounded total. Invoke `Uniform2754ChainRepairCost <folder> --archive` to create `sheets.tsv` and `projected42.tsv`. This is an arithmetic cross-check only. The Lean replay remains open.
- [x] Derive the complete integer certificate interface for cuts 28, 32 and the embedded 36. `RegularInt, LayoutBins, GuardInt, EndInt, PairInt, BillsInt`. Theorem `Integers.joinBills` consumes an upper archive. `Integers.directGood` supplies its definitionally exact alternative.
- [x] Replay two small numerical slices in Lean against the 42-bit archive. The ordinary pilot tests q=29, cut 32, k=0 and h=0..1. The 40 pilot tests q=77, m=k=0, h=0..4. `ReplayInt, Trial29_32_0, Trial77_40_0`. These are pilots, so full replay time remains unknown.
- [x] Supply the shared physical chart interface for 36 and 40, and close 36 using the existing 8-slot table and its projection. `Plan.landingPrice` and `Coins.at36` in `AnchorSite, Landing, Almost, Window36` only need the numerical majorant and generic route inputs for 36.
- [x] At 40 project the final four-slot table at zero incoming holes. Prove the rank average and the price of the guard team conditional on the active runs and the remaining markers. `FourBase, FourBox, FourCash`.
- [x] At 40 recover the full roster from the physical path, sum over all choices, and join all four cut prices to the outer calculation. `FourJoin` proves `Coins.Forty.at40` and `Coins.Integers.rates40`. `FourScope` supplies `Plan.pooledPrice` and `Plan.suffixPrice` for all four cuts from the same numerical archive. The zero-hole slice suffices for 40.
- [x] Rewrite the outer price as a linear expression in subset moments, with the direct route as the zeroth moment alone. `Outer` proves `Plan.firstPrice` and `Plan.regrouped`.
- [x] Sum over marker assignments, including terminal visits by owners used earlier. The permanent bounds in `Extra` and `Envelopes` give a price for individual frames. `MarkPool` extends this to a common marker list and preserves dependence on the number of fresh labels.
- [x] Aggregate over any collection of frames with the same marker layout and gap window before choosing a moment bound. `Grouped.transform` in `OuterPool` charges a single product of local factors to a pooled fresh-label budget. `Grouped.direct` and `Grouped.projected` in `OuterLinear` give the corresponding inequalities at the direct route and four suffix routes.
- [x] Extend the early ordered assignment cost by the count of fresh labels without another prefix estimate. `OwnerPool` supplies `RawGroups.extend` and `RawGroups.collective`.
- [x] Collect the contribution of every group and widen it to its tier before taking moment dot products. `OuterDot`, `OuterCoeffs` and `OuterScale` also support the direct price.
- [x] Derive the source cost of each actual marker assignment from the released sites and their exposure bounds. `GapPhysical` and `GapSource` do this without requiring a complete cover of the gap. `OuterHistory`, `OuterLayout` and `GapBudget` insert this into the pooled estimate given an injective repeated-marker layout, a source split and a prefix moment bound. `OuterCover` relates the occurrence price to a family of weighted pieces covering every start.
- [x] Derive the repeated-marker layout directly from a split. The gap geometry proves the later marker must be on the opposite half, giving a unique earlier edge label and a clipped coefficient at cap 24. `GapGeometry`, `GapRate`, `GapRoles`, `GapSplit`, `GapTag`, `GapClass`, `GapPaid`, `GapLayout`, `GapMerge`.
- [x] Assemble an arbitrary incoming family over all starts and layouts. The entry points are `Forest.covered`, `Forest.source` and `Forest.sweep`. The root uses exact first-digit failure moments from `Forest.rootRoll`. `Forest.rootPaid` gives a real occurrence bound at t=1 conditional on the geometry sum and numerical suffix obligations. `GapStems`, `GapRoster`, `GapSweep`, `GapIncoming`, `GapObserve`, `GapCoarse`, `GapCharge`, `GapRoot`, `GapMoment`, `GapRootPaid`.
- [x] Carry exact and enlarged histories simultaneously through all whole words before a miss. A silent word retains the larger set for later averaging. `GapQuiet`, `GapArchive`, `GapSpan`, `GapPackage`, `GapJoint`, `GapStep`, `GapCut`, `GapLift`. `GapMark` and `GapSingle` give a second whole-word recurrence marking only the first radius-four departure and prepaying every radius-two charge, matching the high-load model.
- [x] Prove the moment budget for an independent box of partial exits. `GapAge` tightens older rates, `GapStage`, `GapOffset`, `GapPacket` recover the source certificate, `GapFresh`, `GapEnvelope`, `GapValues` supply the weighted inequality. `GapLevels`, `GapCaps` prove the recent, high and middle counts under the single-new-marker rule. The t=1 theorem still passes after these changes.
- [x] Keep the earlier ranks fixed inside the conditional word recurrence. `GapClamp`, `GapIndexed`, `GapCollect`, `GapPinned`, `GapRanked`. `GapPatch`, `GapResample`, `GapDisintegrate`, `GapCells`, `GapRect`, `GapSpread`, `GapBox` use an exact exchange of prefix and complement. The result prices the original event under a fixed prefix and retains the target and helper rank factors even in the pending case. `GapUntouched`, `GapFixed`, `GapRelabel`, `GapRegional`, `GapMission` specialize the source and reachability obligations to a single such box.
- [x] Through the miss, derive the actual partial exits, including zero-cost unobserved choices, center survival and uniqueness of an exceptional inner helper. `GapTruncate`, `GapShortMenu`, `GapShortSource`, `GapExtract`, `GapPartialSelect` and `GapPartition` connect the fixed-rank event to a sum over masks, injective role assignments and partial choices.
- [x] `GapRouted.routed` gives the required per-state price hypothesis `Paid` from the layout, moment and suffix checks. `GapShortQuote` and `GapConditioned.partialCost` use this to prove the occurrence inequality conditional on the stated finite price checks and a word table. States outside the reachable invariant require no numerical checks.
- [x] `GapStencil` and `GapPartialCompress` remove the separate projection premise. The current word uses a signed threshold transform, products over helper classes and falling factorials for mandatory roles. This works at every cut slot 0 through 3 and does not enumerate the joint helper ranks.
- [x] Compare maximizing the geometric moment ratio per class with maximizing it after aggregation. See the diagnostic below.
- [x] `GapWholeCost.finalPrice` gives the whole-word reduction conditional on the explicit scalar word and occurrence bills. `GapDetailedWindow` treats the clipped age-three window.
- [x] `GapSmallCover` splits off exceptional runs. `GapRarePath.pathLevy` pays for them by a subsequent occupancy calculation and path bound. `GapRaisedPieces` attaches the lower degree cutoff to the primary moment expansion.
- [x] Complete the physical low-gap reduction through `GapPairsReceipt.viaWord` and `viaRoot`, with an exact first-use, matched-pair and secondary count interface.
- [ ] Verify the finite sums in the receipts. Numerical replay also needs explicit residuals for count clipping and floating-point omissions.
- [ ] Certify the resulting numerical tables for every demanded tier and both cuts. Supply the terminal majorant and all remaining census comparisons in the outer price test.

## Forecast and risks

Use [the shared plan](../CHAIN_PLAN.md) for the current prices and room. Run `INTERIOR_LAG=1 python3 -B Uniform2754ChainDetailedHigh.py visit4 28,32,36,40 /tmp/repair-high` to model the current Lean charges with exact rank masks through three. Set `LOW_TIERS=1` to split the low tiers through 36. The `visit5` option raises exact masks through four. The visit variants use Lean's `endCount` and `invoice` coefficients, with exact masks below `EXACT_BELOW` (default 6) in the final two blocks. The archived floating terminal table used smaller tail coefficients starting at seven and cannot be used unchanged. For the scalable model, set `LOW_TIERS=1 INTERIOR_LAG=1 BULK=9 POOL=16 END_GROSS=18` and use `visit5`. This treats counts 9 through 15 in the regular blocks with separate survivor maxima and pools everything at 16 or above. Terminal blocks take a single maximum at each active count beginning at 18. Omitting both lag switches tests the stronger merged-depth route, which needs an additional argument for simultaneous marker depths. `SHORT_LAG=1` tests the older short charge everywhere. These are floating-point projections using unverified tables. No numerical credit is claimed here.


### Alias and cut 40 diagnostic

Use `python3 -B Uniform2754ChainRepairAlias.py DIR generate` then `python3 -B Uniform2754ChainRepairAlias.py DIR compare ARCHIVE`. DIR is scratch space. ARCHIVE must contain projected42.tsv and sheets.tsv. The 132 long, middle and short table rows are regenerated with the pointwise ceiling of 1/2048 once the ring is full. The paired visit5 run with low tiers and the same 42-bit projections reduced 2,292,077,718 ticks to 2,223,981,120 ticks when the zero-hole cut 40 slice was enabled. The 68,096,598 tick difference corresponds to about 64.942 in the forecast units. This comparison isolates that change while holding the short-window model fixed. Neither total is a certified price.

### Separate age-class diagnostic

Run `python3 -B Uniform2754ChainRepairMix.py DIR INPUT` with INPUT containing the original `fees.h` and `mom.in`. Then run `python3 -B Uniform2754ChainRepairMixCost.py DIR ARCHIVE` with the same absolute scratch path DIR. ARCHIVE needs `projected42.tsv`, `sheets.tsv` and the three cut-40 corrected long-price files under `long/`. The first script replays the original recurrence and exports masses before pooling. The second checks that they reconstruct the historical moments and charges the maximum separately in each age class at each noninitial depth, leaving t=1 unchanged. This changes the 129-row total from 641,386,921 ticks to 644,756,239 ticks, including the firstprice correction on exceptional runs. The grand total changes from 2120.989574 to 2124.202806. Both are projections. No credit for an unverified calculation is implied.

### Exact small-gap reduction

`GapExactDegree` bounds the charge for each degree separately, with a powerset of alias locations. `GapExactReuse` caps the contribution of secondary sites at the sum over available positions and keeps the degree shift. `GapExactPaid.lowPaid` transfers the resulting numerical obligations and the exceptional residual payment to the same `Paid` interface used by longer gaps. The remaining large finite sums require a compressed numerical replay. A scalar-only fallback gave a projected total over 104,000, so dropping the degree information is not viable.

Set `RESIDUAL40=1` when running `Uniform2754ChainRepairMixCost.py` to reuse the cut-40 projection for residual terms. This prices every later release by the path alone, removes the unproved blanket waiver, and changes the projected total from 2,227,350,438 ticks to 2,222,994,913 ticks (2120.049054). This is an arithmetic forecast. The grouped finite sums and numerical invoices still require verification before credit.


`GapFreeChoice.exactPaid` now gives the residual test from three alternatives. A deterministic bound on the longest unpaid interval can rule it out entirely. Otherwise the extra occupancy sum is multiplied by either a path price or the cut-40 invoice. The cut-40 alternative uses `GapFreeBook` through `GapFreeLevy`, with release no later than 40 and rank words unused after block ten. It shares the same projected table as ordinary visits. `GapTwoSlots.needsTwo` proves the two-slot lower cutoff whenever the window width is at least four times the test length. `GapSiteCap.topSites` certifies a threshold form of the largest-k sum.


### Tight low-gap interface

Use `GapPairsReceipt` for gaps priced by the degree method. `Forest.viaRoot` handles the first layer. `Forest.viaWord` combines a receipt at each incoming class and load with `Single.WordCheck` and returns the full occurrence bound. Both accept the same `Forest.Receipt` over an arbitrary scalar moment sequence. Only the window fields are read from the empty roster. No history labels enter the numerical rows. `GapBands.layouts` derives the layout coverage premise from `Exhaustive` on unlabelled interval trails, with strict left gap and weak right gap.

The chosen alias locations must have distinct sources on the opposite side. The exact factor for a source at generation j is 2 to the power j−10. `GapPairsMass` keeps the last real occurrence of each label and removes its earlier role before evaluating secondary matches. `GapPairsPortfolio` expresses the bill as a dot product of the primary prices and the continuation totals at each count from two through n, plus a single exceptional payment. `GapFreeFormula.direct` writes the exceptional cut-40 component as the binomial sum used in the numerical replay.

The numerical evidence is separate. The existing integer census tables, all supported layout totals, continuation totals and the scalar prefix rows must be authenticated to close this proof. In particular, passing the modules that implement the reductions does not certify the floating-point tables.

### Counted prefixes and strict earlier gaps

`GapLoadFinal.viaLoads` replaces labelled prefix checks with `Single.PackedCheck`. The prefix checks use age counts and counts of marked labels. The continuation forecast depends only on the recent, high and middle counts in `Tier`. The numerical test need only run over `Tier.ok`. The packed verification has no implicit pruning or clipping. A replay that drops small terms or truncates at 28 needs a separate payment for those terms.

`Uniform2754ChainRepairLeft.py` retains the projected cut-40 prices and changes the earlier trail limit from L to L−1 using `Cover.Split.before`. Keep the existing per-class input file in a fresh output directory as `classes.txt`. Use empty output paths for the generated sources and tables.

```sh
python3 -B Uniform2754ChainRepairLeft.py /tmp/ageLeft /tmp/repairaltv2
mkdir -p /tmp/ageMix/left
ln -s /tmp/ageMix/classes.txt /tmp/ageMix/left/
RESIDUAL40=1 python3 -B Uniform2754ChainRepairMixCost.py /tmp/ageMix/left /tmp/ageLeft
```

The intermediate run using `--mid-only` and keeping the previous long tilt table projects 2,146,592,972 ticks. This is a forecast only.

With all 54 long rows regenerated, the projected long part is 304.421445314 and the gap subtotal is 457.783728150. The guarded gap subtotal has 480,873,763 ticks. The unchanged non-gap allocation has 1,582,594,199 ticks. The total including reserve is 1,967.912298127881 in D1 units. This is 152.13675594 lower than the strict-residual replay before enforcing the earlier-gap condition. Reproduce the schedule with the following command in a clean directory after generating the CSV above.

```sh
python3 -B Uniform2754ChainRepairMixBudget.py /tmp/ageMix/left/menuvisit5_28_32_36_40.csv Uniform2754ChainRepairGapLoadPlan.lean
```

### Conditional total

- [x] `GapLoadRoute.rootMenu` and `GapLoadMenu.viaMenu` admit the paired method and the geometric method independently for each class. A geometric ticket uses a projected cut and an unlabelled exhaustive trail set. Degrees above n are eliminated.
- [x] `GapLoadCells.lengthLine.bound` combines the 63 small lengths at a single layer. `GapLoadLedger.charged` combines the 26 layers and the other D1 prices. The remaining lengths use the existing long estimate. The replacement step removes all historical gap ticks before adding new ticks.
- [x] `GapLoadBudget.fixedPaid` and `GapLoadPlan.priced` have independently checked the arithmetic of the non-gap baseline, the new gap schedule and the reserve. The 129 numerical row prices are proposed ceilings.
- [ ] Check numerical gap invoices against those ceilings. This includes compact replay of the load transitions, all projected census requirements and interval sums. Floating-point pruning and the limit at 28 in the forecasting code are outside the current theorem.
- [ ] Supply the complete-class estimates (including the long-gap estimate) and aggregate slippage. Supply the late endpoint estimates separately.

`GapLoadInstalled.quoted` combines the D1 reductions with the schedule. Its conditional result is 1,967.912299, rounded upward. `GapTrailPot.Walk.count` reduces the sum over a bounded trail to a Bellman inequality indexed by its previous and current endpoint, including the empty trail. `GapTrailSchedule.Walk.toMenu` now joins both sides to the geometric ticket. `GapLoadCells` permits skipping lengths ruled out by either `Wave.window` or the physical gap limit. The numerical window check found no additional exclusions needed on the measured grid.

### Truncation stress test

The original retained-state solver limits total load at 28, also reduces the third age at this limit, and skips small cells. The new diagnostic preserves the third age up to its physical capacity. It propagates all skipped mass or excess load to the next stage using the maximal class, assuming a normalized degree-r row mass at most 16^r. The generator tests this condition across the retained tables. The 16^r inequality for all feasible cells, including the zero-load cases, now has a separate Lean proof. These diagnostics are independent of `GapLoadPlan` and do not assert that the original prices cover the additional quantities.

```sh
python3 -B Uniform2754ChainRepairLoss.py /tmp/ageMix/lossfull /tmp/high_extend/norm
CHARGE_LOSS=1 RESIDUAL40=1 python3 -B Uniform2754ChainRepairMixCost.py /tmp/ageMix/lossfull /tmp/ageLeft
```
The replay restoring the full third age and charging omitted labels gives a gap subtotal of 457.971444649, or 481,070,420 ticks after guarding. Including the original non-gap allocation gives 2,063,664,619 ticks. The price with reserve rounds upward to 1,968.099845. The numerical difference from the earlier-gap correction alone is +0.187547 in D1 units. The new schedule is separate from the unadjusted one.

```sh
python3 -B Uniform2754ChainRepairMixBudget.py /tmp/ageMix/lossfull/menuvisit5_28_32_36_40.csv Uniform2754ChainRepairGapClipPlan.lean --restored
```

- [x] `GapClipFlags`, `GapClipMask`, `GapClipSingle`, `GapClipTally` and `GapClipStripe` count both halves of the four-slot mask. Each unlabelled arrival costs at most eight and a specified pair at most 24 before the marking discount. With the discount, the total for positive r is at most 16^r.
- [x] `GapClipBypass`, `GapClipShort` and `GapClipStill` apply this result to the final partial block. `GapClipFull`, `GapClipAdvance`, `GapClipLong`, `GapClipUnion` and `GapClipIdle` cover earlier full blocks. With no arrivals, the full-block proof uses mutual exclusion of masks for a fixed target word.
- [x] `GapClipGrow.allPower` bounds the weighted sum of 16^r by (65/64)^n × (67/64)^2. At most two labels, one per recent age, require the extra factor. `GapClipEstimate` allows whole rows paid by the scalar bound and mixed rows where only loads above the cutoff use the bound. One may choose any cutoff without changing the physical proof.
- [x] `GapClipQuoted.RowPaid.restored` gives the row interface and `restoredQuote` gives the total with the new schedule. The total is conditional on numerical invoices, complete prices, late endpoint estimates and reserve accounting.
- [ ] Implement and certify the numerical recurrence against the row ceilings. The exported forecast uses floating-point arithmetic, suppresses small terms with a separate estimated allowance, and uses a moment approximation in place of exact packed load coefficients. These numerical approximations are not premises of `GapClipEstimate`; a verifier must supply the exact inequalities there.

### Shared checks for gap lengths

- [x] `GapLoadMenu.menuPaid` now exposes the physical argument before propagating the prefix. `GapPoolLinear.poolPrice` proves exact additivity of the prefix recurrence over any set of lengths. `GapPoolCells.pooledLine.bound` and `GapPoolLedger.sharedQuote` permit a single aggregate prefix per width, count and layer. There are 3,225 noninitial combinations and 129 initial combinations. This removes a potential repetition at every one of 183,663 retained positions. These counts describe obligations, not measured execution times.
- [x] `GapPoolBasis.portfolioVector` and `GapPoolVector.VectorTicket.apply` express a paired price exactly as a dot product. `GapPoolRoute.RoutedTicket.scale` pays a geometric envelope once and reuses it at every age class. `GapPoolWeights.gather` adds the coefficients across all lengths, then `GapPoolPricing.Weights.install` connects the resulting mixed price to the prefix. Unreachable age classes can be given zero price.
- [x] `GapPoolScale.menu` supplies upward-rounded rational values of the square and fourth roots for the three low degrees. It uses the ordinary linear scale above degree four. `Uniform2754ChainRepairScale.py` generates this module in a fresh directory. `GapPoolGrid.Walk.routed` uses an interval table independent of width, count and layer once the geometry, tilt and local prices are fixed.
- [ ] Supply the numerical weights and grid entries. The representative long, central and short menus have at most (57 × 13 + 4 × 9) × 6 = 4,662 distinct grid checks if the geometric parameters are shared exactly. A direct replay over all starts and endpoints still appears expensive. The total is unchanged and remains conditional.

### Narrower windows near powers of two

At lengths 9–11, an interior window of width eight reaches depth seven. At lengths 17–20, an interior window of width sixteen reaches depth six. These are extra choices for the same window proof. When the inset is asymmetric, the reflected right side uses the larger offset. `GapNarrowWindows` checks these windows and the reflection identity.

Run in the math directory after generating the strict-left and restored-mass inputs above. Each output directory and generated module must be fresh.

```sh
python3 -B Uniform2754ChainRepairNarrow.py generate /tmp/ageNarrowAll /tmp/ageLeft
python3 -B Uniform2754ChainRepairNarrow.py apply /tmp/ageNarrowAll /tmp/ageMix/lossfull /tmp/ageNarrowCost
python3 -B Uniform2754ChainRepairMixBudget.py /tmp/ageNarrowCost/menuvisit5_28_32_36_40.csv Uniform2754ChainRepairGapNarrowPlan.lean --narrow
```

The long component falls to 189.306535159 μG. Guarding the 342.855677363 μG gap subtotal produces 360,246,974 ticks in `Uniform2754ChainRepairEarlierNarrow.csv`. Adding the fixed costs gives 1,942,841,173 ticks before reserve. `GapNarrowPlan` and `GapNarrowQuote` check the arithmetic and conditional total of 1,852.873628 μG. This recovers 115.226217 μG over the restored projection. The same numerical and physical obligations from `sharedQuote` apply.

### Trimmed geometric menu

`Uniform2754ChainRepairTrim.py` uses a fixed set of 85 (length, rate, tilt, window) choices over lengths 7 through 63. This cuts the number of long geometry checks to 510. The original 216 checks for lengths 3 through 6 are unchanged. Rates and tilts were selected on the forecast, with extra candidates only for lengths 7 through 9. No assumptions on physical histories change.

```sh
python3 -B Uniform2754ChainRepairTrim.py generate /tmp/ageTrim /tmp/ageNarrowAll
python3 -B Uniform2754ChainRepairTrim.py apply /tmp/ageTrim /tmp/ageMix/lossfull /tmp/ageTrimCost
python3 -B Uniform2754ChainRepairMixBudget.py /tmp/ageTrimCost/menuvisit5_28_32_36_40.csv Uniform2754ChainRepairGapTrimPlan.lean --trim
```

The long part projects to 135.127778391 μG. The raw gap subtotal 288.676920595 μG guards to 303,378,600 ticks in `Uniform2754ChainRepairEarlierTrim.csv`. The baseline plus the schedule is 1,885,972,799 ticks. `GapTrimPlan` and `GapTrimQuote` check the conditional result of 1,798.639720 μG including reserve. This saves 54.233908 μG over Narrow with fewer numerical obligations.

`GapSparseFlow.Sparse.admits` reduces the table to pairs of consecutive reachable endpoints. `GapSparseBins.Steps.sparse` reduces a row to one sum for each possible next left endpoint by subtracting consecutive rows. This is a formal recurrence. The specific numerical tables remain open.

### Optional sharing across nearby starts

A single numerical pass can cover several starts. For each side separately, take the pointwise maximum of the tile prices over a group of 16 consecutive starts. The weighted flow through a vertex bounds all histories reaching that vertex. The sum over states ending at a particular target bounds that target's original backward recurrence. The two sides can use different groups. `GapSparseDual`, `GapSparseCalc` and `GapSparseSide` prove this implication. `GapSparseGrid.Walk.bundle` applies it to a full grid. `GapSparsePrefix` and `GapSparseRound` use cumulative rows and permit rounding the upper endpoint outwards.

```sh
python3 -B Uniform2754ChainRepairCluster.py /tmp/ageCluster16 /tmp/ageTrim 16
python3 -B Uniform2754ChainRepairTrim.py apply /tmp/ageCluster16 /tmp/ageMix/lossfull /tmp/ageCluster16Cost
python3 -B Uniform2754ChainRepairMixBudget.py /tmp/ageCluster16Cost/menuvisit5_28_32_36_40.csv Uniform2754ChainRepairGapClusterPlan.lean --cluster
```

The raw subtotal of 316.558108044 μG guards to 332,642,382 ticks in `Uniform2754ChainRepairEarlierCluster.csv`. The full conditional price is 1,826.547838 μG after reserve. The projected cost of the sharing is 27.908117 μG relative to Trim. Direct replay over all starts is still available. Neither forecast certifies the numerical tables.

### Optional rounding and throughput pilot

[Interval replay bottleneck](Uniform2754ChainRepairThroughput.md) specifies the shared recurrence, the two measured kernel tests, resource projections and reduction options. `GapSparseOctets` proves the upward rounding rule. `GapRoundPlan` and `GapRoundQuote` check the conditional forecast of 1,840.406493 μG from `Uniform2754ChainRepairEarlierRound.csv`. The unoptimized kernel time projection for this alternative is too high.
