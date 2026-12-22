# Batched Fit proof obligations

Static snapshot of main `4251bce8` and `bramcohen/amine` `86b98675`. Branch names below omit `bramcohen/`. **Main** and **Branch** mean that the cited source or generator supplies a proof of the stated result, with any premises shown separately. **Open** means that the inspected sources still need a witness, comparison or application. This inventory does not certify elaboration or replace the strict build. In particular, the Light assembly files are marked untested.

## Closing order

[Physical.batchedFit](../src/Uniform2754ChainPhysicalInvoiceBatched.lean) takes [Inputs](../src/Uniform2754ChainPhysicalInvoiceFit.lean) and `deep`. Amine's `Uniform2754LightPackedFinal.packed_route_batchedFit` replaces just `Inputs.retained` with `BankLoad.PackedPlan batchedTargets`. Both conclude `∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain`. Neither signature has an extra project class parameter. The table uses μG before the final division by one million.

| Field | Exact main target | Owner | Status and next proof |
|---|---|---|---|
| three | `totalCost tripleRows ≤ 1870230649/10^6` | W2 | **Open** — give certificates and the per-load excess bound on `w2-three` |
| complete | `totalCost otherRows ≤ 376549258/10^6` | W4, W6, W7 | **Open** — supply degree ceilings and projected or ordered cell witnesses for loads 5–28 |
| incomplete / gap | `totalCost gapRows ≤ 50813/100` | W3 | **Open** — assemble nonempty D1 cell checks on `w3-d1` |
| late | `Edge.late * 10^6 ≤ 1199570944/2^20` | W6, W5 | **Branch** — `Rows.weightedLateClosed` on `w6-late-assembly` `375d6f7b`. Strict build pending |
| retained / plan | `∑ i : Fin 26, retainedAt i ≤ warm + terminal + 123/1000` | Amine, W7, W6 | **Open** — instantiate the plan with a compatible Current proof, flight, row caps and room |
| deep | `largeBill (during deepRate) ≤ (1012982/1000)/10^6` | W5, W3 | **Open** — discharge the accounts below on `w5-owner-followups` and `w3-deep-start` |

**Main** proves `batchedRoom`, `batchedDeepCap` and the implication `fit` using `PairedLow.verified`, `physicalLow` and `Small.Panel.allPagesFit`. The 381 generated imports come from W6 `w6-fit-generated` `8b194877`, via `tools/generate_fit.sh OUT`. This is a build dependency. Reproducing their digests establishes no invoice inequalities.

## Three, complete and D1

| Premise | Owner and evidence | Status |
|---|---|---|
| `Project.Schedule` | W2 `w2-three` `1bd2dec1`, including `20717258`, `ChainThreeProject` | **Open** for each `i : Fin 25`, active `j,k` and `s : Fin 3`. Supply `Certificate` with nonnegative row weights, suffix cover, valid pools, `WaveCap`, policy, price table and `BinBound` on the required dates |
| `∀ i, ∑ j, ∑ k, billedExcess C i j k ≤ reserveTicks i / 2^32 + ∑ k, debit i k` | W2 `Project.bySchedule` | **Open** bound. **Branch** reduction to three. `byBooks` alternatively needs `Books` and the same bound on `recordedExcess`. W2 `0d718999` adds `Opening.byMenus` for reachable profiles. Supply `Menus` and the same bound on `excess M` |
| `∀ i : Fin 25, ∃ ticks, CompleteInvoice.Paid i ticks` | W4 [CompleteInvoice.complete](../src/Uniform2754CompleteInvoice.lean) `a574e97a` | **Main** reduction. **Branch** `paidFour` on `w4-kh` `7fae0209` or `paid_four` in Amine's `LightCompleteFour` gives zero ticks for index 0 |
| `Paid.cell`, `Paid.total` for positive indices | W4 `w4-kh` `7fae0209`, `CompletePolicy`, `CompleteGridSteps` | **Open**. At each in-range date and possible size, `charge i j k m ≤ ticks j k m / 2^20`. Also sum the ticks over `j,k,m` to at most `completeTicks i`. W4 `93b15c39` supplies the rank checks and `record_bound` in `CompleteRecordBound` for the one-slot sum. `grid_of_slots` supplies the rank part of the grid given the slot bounds. The positive-index witnesses remain open |
| `hasPrices = Uniform2754.D1.Checked Uniform2754.D1.prices` | W3 [d1_tariffs.py](../tools/d1_tariffs.py) `8ae830d0` | **Main** generated `checkedPrices` |
| `∀ i j k, inRange j → 4 ≤ i.val+1 → (i,j,k) ∉ emptyCases → Nonempty (CellCheck book i j k)` | W3 [checkedInvoice](../src/Uniform2754IncompleteD1CellCheck.lean) `9db866f8`, `w3-d1` `6511d3aa` | **Open** assembly. **Main** handles nine empty cases. For each other cell provide schedule, moment, term and area words, packed forest inputs, scaled area bound and final `fits` comparison |
| Alternative D1 interface | W3 `IncompleteD1PaidBill.paidBills`, Amine `LightActiveBills.paid_active` | **Main** reduction via `Bills` and `weighted bills i j k ≤ D1.cells i j k / 10^8`. **Branch** variant checks only cells satisfying `Major.threshold k.val j.val ≤ i.val+1`. Choose one route |

### Complete prefix routes

W6 `w6-complete-prefix` at `70aff9b1` provides `CompleteInvoice.complete_of_prefix`. This needs W4 `w4-kh` at `4b954c12` for `fullRows`, `paidFour`, `orderedCell` and `terminalCell`. Two obligations remain.

1. W4 must certify `DegreeCap G` for loads 5–28, cuts 4–36 in steps of four, degrees 0 through the load. The integer scale is 2⁵¹². The degree rate already includes the factorial.
2. For each positive load index provide a `PrefixLedger` covering all eligible cells within that load's tick budget. W7 owns the ordered route, including the auxiliary carrier. W6 owns the projected route. `Projected.addParts` splits a cell by distinct owners and repeat count before choosing the guard or a cut. `Projected.polynomial` turns occupied-set bounds into contractions. W2 `w2-first-use` at `01cf74f5` gives `Coins.Density.averagedEnlarge` for a single occupied helper. Applying it requires matching shifted keys and proving the fiber bounds. The physical prefix application, directed numerical checks and allocation of exceptions remain open.

## Late and the direct census

[Rows.weightedLate](../src/Uniform2754ChainLateProofDpWeightedClose.lean) on main `03d0d0ce` consumes direct and incomplete. W6 `w6-late-assembly` `375d6f7b` adds `Uniform2754ChainLateProofDpWeightedFinal`. It uses the same checked matrices for the high direct census and for the incomplete series. The three tick limits add to 1,198,008,721, leaving 1,562,223 ticks under `batchedLateTicks`.

| Premise | Owner and evidence | Status |
|---|---|---|
| `pooled projected ≤ 89609654` | W6 [shared rows](../generators/Uniform2754ChainLateProofDpSharedRows.py) `f9fce549` | **Main** generated `weightedProjection`. Already applied by `weightedLate`, explicit in Amine's `packed_route_from_owners` |
| `pooled direct ≤ 723609753` | W6 [weightedDirect](../src/Uniform2754ChainLateProofDpDirectBound.lean) `ab0e9ea4` | **Main** conditional on both following rows. Generated `directAmounts` and `directTotals` check the scalar budget |
| `lo` for every `k,i` with `3 ≤ i.val+1 ≤ 6` | W6 | **Branch** `w6-late-direct` `34bcc423`, `Rows.lowLoads` in `Uniform2754ChainLateProofDpDirectLow`. All twelve bounds `∑ p, PooledRows.charge k i p ≤ directTicks k i` match with zero slack. `weightedDirect_of_high` takes only the next premise |
| `hi` for every `k,i` with `7 ≤ i.val+1` | W6 `w6-sat-census-main` `cecf6973` | **Branch** generated `SatHighLoads.highLoads` yields `acrossDates direct k i ≤ directFee k i (directNumerator k i)` from `Fast.FixedMatrices`. **Branch** applied by `weightedDirectClosed` with the matrix proof below |
| `Fast.FixedMatrices` | W4 [RateIdentity.cache_fixed](../src/Uniform2754LateProductRateIdentity.lean) `f070d5a2` | **Main**. `Box.certified Box.colZ0 Box.allChecked` has this type. The binders of `cache_fixed` also match [RateTransfer](../src/Uniform2754LateProductRateTransfer.lean). The active rates cover b=0 at width 64 with zero degree and false flag, b=1 for all widths with false flag, and b=2 at width 64, with `e+l ≤ 28`, `t < 3` |
| `pooled incomplete ≤ 384789314` | W5 [weightedIncomplete_of_series](../src/Uniform2754LateIncompleteSeries.lean) `70da3178`, `w5-late-incomplete` merged at `f0590b9f` | **Main** reduction. **Branch** W6 `weightedIncompleteClosed` applies the components below |
| `∀ n u c, Width u → 7 ≤ n → n ≤ 28 → c < 2 → SeriesChecks n u c` | W5, W4 | **Main** components. Use `SeriesChecks.ofRows` with `Fast.words_of_matrices` applied to the matrix proof and `Fast.allRows` from `LateProductRows` `15daadf6`. This covers setup, valid rates, `fullOK` at blocks 1–7 and `firstOK` at block zero |
| `RootBound` via `root_of_last` | W5 `LateProductLastAll` `7b401870` | **Main** inside the series reduction. `terminal_all` supplies all 132 checks. `SeriesChecks.terminal_setup` gives bank and fit. `series_start` supplies the earlier bound |

W6 `w6-late-base` `1f20e3da` adds `generators/late_base/generate.py OUT --series`. It emits 26 modules for PrefixProofAggregate, 30 for the incomplete series and one for the weighted projection. All 57 original digests matched. The low proof adds 220 generated imports over PrefixProofAggregate. Run `generators/late_direct/generate.py` for 190 end and 26 prefix modules, `Uniform2754TerminalSeven.py` for three shared modules and `Uniform2754ChainLateProofDpDirectFees.py` for the ticks. The complete import graph needs a strict build.

The high census also requires W6 `w6-sat-low-main` `7660c5fa`, `w6-terminal-joint-main` `afcba3cd`, W2 `w2-row-pack` `ead12c1e` for `SatCodes`, `SatKey` and `SatProfileUpper`, and W4 `w4-kh` for `SatCached`, `SatCachedRaw`, `SatChannelRead` `SatChannelBand` and `SatTailRead` (`0549b257`, `d3f514ed`). The 644 terminal and 2,258 census modules require generation and strict checking. Projection also needs 124 exact prefix and rank modules and 75 shared plan and receipt modules. See [the plan inputs](../data/README.md) and [the rate generator](../generators/late_product/WORDS.md).

W6 `w6-window-covers` at `1281f3c1` resolves the window declaration collision. The late import scan covered 11,529 modules with zero missing imports or duplicate declaration candidates. All 59 rate digests matched. These are source checks only.

## Retained, warm and terminal

Amine `86b98675` adds `BankLoad.retained_of_warm_terminal` as a second route. It needs the warm inequality for every due deck, the natural deck bound from the mixed rows, and a summed terminal cap of at most 117578906000 in units of 10⁻⁹. The earlier plan route follows.

Use Amine `8ac0f861`, `LightPackedAssembly.PackedPlan.retained`, `LightGridPlan` and `LightPlanRows.PackedPlan.ofRows`. The plan pays the warm and terminal lines jointly. No independent terminal estimate appears at this interface. `LightWarmPlan` adds `warmPlan%` to apply the corrected `Current` and the two fields of the same `LateFlight` at the call site.

| Premise | Owner and evidence | Status |
|---|---|---|
| `now : Current` | W7 `w7-warm-pairrate` `03c2623b` or `w7-warm-current-fix` `a9c97f77` | **Branch** proofs `current` or `selected` after changing the underlying rates. **Open** integration. Main's no-ticket equation fails at the released 7 0 1 false case with flag true. Choose a consistent rate definition and recheck dependents |
| `K : GridInvoice.WidthPolicy`, `Y : GridInvoice.Values`, `good : GridInvoice.Accepted grid K Y` | Amine `LightGridPlan` and W7 | **Branch** `gridAccepted K` uses `Capped.validated` and `WarmCore.Cube16B8.valid` with `Y = gridValues`. **Open** choose a policy meeting the room bound |
| `cuts : Thresholds` and `∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t` | W7 `w7-warm-loads` `34f89325`, Amine `LightFlight`, `LightStreamFlight` `f3cf179e` | **Branch** `LateFlight.flight` and generated `allStages`. **Open** instantiate `warmLateFlight%` after importing `TraceStreamsQ20` through `Q28`, using the same `late.cuts` and `late.flight`. Nine loads × three widths, each with six binding tests. The tracked Q19 example alone does not supply them |
| `depth : ℕ`, `base : Fin 28 → Fin 3 → ℕ → Menu` | Amine, W6 `w6-base-menus` `c70055e4` | **Branch** generated `Uniform2754LightBaseMenus`, `Sources.BaseMenus.base`. **Open** select depth for the bill. Load 3 uses unit slopes, 4–6 use new fits, 7–28 use archived fits. `three_valid` and `packed_valid` clamp bases and discharge positivity internally |
| `checked` rows for `2 ≤ t.val`, `b < 8`, `i < 3` | Amine `LightPlanRows`, `LightThreeSeven` `99df6eaa` | **Branch** `PackedPlan.ofBills` (`72187cdd`) takes the actual bills and uses reflexivity for every row. `mixed_totals_of_mirrors` reduces totals to load 3 and the 24 packed entries per later load with the selected cuts. For the alternative row route, upper-bound `(((mixedLoads cuts depth base t).inputs t).bill t b i).2` by `rows t b i`. All loads 3–28 use bases, including `FittedLoad.three`. Row 7 ignores bases. For load 3 that row is zero. Amine `ce285d48` adds `PackedPlan.ofSix`. Supply neutral slopes on four columns, the 18 checks below stage six, three grouped stage-six prices, then packed witnesses and row bounds at loads 4–28 |
| `totals` and `room` | Amine and W7 | **Open** sum 24 entries per active load to at most `cap t * 10^6`, then prove `GridInvoice.charge grid K gridValues + (∑ t, cap t)/10^9 ≤ batchedTargets.warm + batchedTargets.terminal`. The sum includes all 28 caps. Main allows 1069.202906 before the separate 0.123 |
| Alternative `PackedPlan.ofUpper` | Amine `LightPackedAssembly`, `LightPackedRoute` | **Branch** reduction. **Open** supply upper menus `r`, `same` on columns 0–3 and stages 0–6, `TerminalPrice` at stage zero, six `Stage` bounds, and the corresponding `TicketInputs.ofGrid` row checks, totals and room. These replace the exact fitted-row checks |
| Pending warm budget | W7 `w7-warm-invoice` `d2421a01`, change `fad86b0f` | **Branch** changes warm from 951.624 to 958.920. **Open** integration decision. This raises joint room to 1076.498906 and lowers `batchedReserve` from 247.4227285 to 240.1267285. Use a single target definition throughout |

### Replay and class propagation

**Open on the W7 overlay.** At `w7-warm-midpoint` `ebd7fd9f`, `ChainWarmProofTraceFinal` line 59 adds `[Fact Uniform2754.WarmReplay]` to `GridInvoice.invoice`. `ChainRadiusProofJointShiftJoined` line 52, `warmTotal`, calls it without a visible replay instance or parameter. The call flows through `joinedTotal`, `LightUnpackedRetained.retained_unpacked` and `packed_route_retained`. Main and the standalone Amine signatures do not request this class. On the combined route, supply the instance at the first use or propagate the condition and discharge it before final assembly.

* W7's `WarmReplay` in `ChainRimAccepted` requires the numerator to equal the rolling lookup for `c < 6`, `c+j ≤ 28`. `WarmReplayMidpoint.middleReplay` needs `midCheck (a,b) c h = true` for each ordered active cut and `c+h+loss (a,b) ≤ 28`. `WarmReplayEarly.earlyReplay` also needs the early `compareDigit` checks for `c < 6`, `c+h ≤ 28`. W7 `ff58ebc3` adds the signed digit generator, with 7 early and 39 late batches and kernel residue checks. **Open** connect checked digits to the final replay and install the instance.
* W7's alternative `ChainWarmProofCompleteWarm.batchedRetained` installs the local Fact from an explicit replay proof. It still takes `Current`, a loss deck `E`, `Due guide E` and `dutyPrice E ≤ batchedTargets.terminal`. These replace the packed-plan route if chosen.

## Deep accounts

W5 `w5-owner-followups` `376a17f5`, `Uniform2754OrderedDeepAccounts.deep_of_accounts`, reaches the exact `batchedDeep` target conditionally. Its witnesses are three tick tables `S,F,C`, two `PiecePrices` tables `p,late` and two partial prices `last,lastF`. Keep the same witnesses across these rows.

| Premise | Owner and evidence | Status |
|---|---|---|
| `hp : ProjectedCells proj` | W5 [projected_cells](../src/Uniform2754OrderedEndpointDebit.lean) | **Open**. For each projected `Link.Cell`, bound `cellWeight * physCost` by `EndTable.endTicks / 2^20`. The main reduction needs `Link.ProjectedSound proj T M` and `Link.BookedCovers proj T M O` |
| `hr : DeltaPriced` | W5 `OrderedDeltaCell`, `OrderedDeltaBooked.priced`, `OrderedDeltaSum` | **Open** schedule and unprojected cell coverage. Supply `Booked` for dates below 32 and `GridFit` for 32–35. **Branch** nonnegative charge and sum limit 993375/2^20 |
| `ht : OneTerminal` | W5 [datetwelve.py](../generators/rounded/datetwelve.py) `84b71a71` | **Main** generated `certifiedTerminal` uses `one_of_scalar OrderedAssign.dateTwelveSharp` for the suffix-36 terminal average at load 77 |
| `gap : BeforePaid gapFee` | W5 `OrderedGapFees.gapFee_covered` and `EarlyGap.paid` | **Open**. For active loads 29–73 and each date below 26, bound `smallGap` by the dated book entry divided by 2^20. **Branch** `gapFee_sum = 501814397` ticks. `OrderedGapPriceSheet.ledger_price` reduces `word57` to initial cover, six transitions, readiness, offers and a terminal price. This account is separate from D1 |
| `start : StartBound S p` | W3 `w3-deep-start` `edcd5228`, W5 `OrderedStartBound` | **Open** `cover` for active loads 29–73, dates below 26 and all pieces, plus `cost` against `S / 2^20` for active indices below 98. **Branch** `OrderedStartGeometry.fromRemaining` with the baseline schedule reduces this to `commonPrice * piece ≤ ticks / 2^20` outside `tooShort`. W3 supplies `rowCovers` and `invoiceBound` in `OrderedStartCover`. Choose a valid aligned cut. The latter still needs `WaveCap`, dated bin budgets and degree caps |
| `shortFine` and `short` | W5 `OrderedDeepAccounts` | **Open**. Bound `occurrenceCost (partialAt j 11) k (e+1)` by `lastF` on fine dates 26–31 and by `last` on endpoint dates 32–33 |
| `other` | W5 `OrderedDeepAccounts` | **Open**. At endpoints on dates 32–43 show `piece k (e+1) j m ≤ late k (e+1) j m` for `m : Fin 9` outside `j < 36 ∧ (j < 33 ∨ m.val ≤ 3)` |
| `fine`, `coarse` | W5 `OrderedDeepAccounts` | **Open** for `i < 98` on the respective destination predicates. Bound `weightBy * partBill` for `endpointPriceFine,lastF` on 26–31 and `coarseBase late,last` on 32–43 by `F k (i+1)/2^20` and `C k (i+1)/2^20` |
| `cap` | W5 `OrderedDeepTicks`, `OrderedDeepAmount` | **Open** for the chosen tables. `RepairTotal.ticks S + RepairTotal.ticks F + RepairTotal.ticks C ≤ 557441825`. **Branch** `deep_of_allocated` alternatively allows any `G` with `BeforePaid G` and a four-table cap of 1059256222. See the adjusted route below |

### Ordered receipt

W3 reports the following remaining inputs to `Start.Pooled.Receipt.paid` and `.saving`. The roster, integer grouping, bucket dot product and 119-tick overflow debit are reported checked. The receipt and final names still need integration.

- Bound ordinary cost over the 5,716 selected cells excluding overflow by `∑ i, X i * Y i` plus loss.
- Prove `X i ≤ U i / (2^160 * 64^(f i))` and `0 ≤ Y i ≤ V i * 64^(f i) / 2^100`. The latter includes the common price and unit cap.
- For each of 4,096 buckets j, bound the sum of `2^offset(U i) * V i` over indices assigned to j by the recorded bucket. Here `offset(x) = log2(x) - 11` uses truncated subtraction and the bucket index is `(x - 1) / 2^offset(x)` with integer division.
- Bound loss by the provisional 3 / 2²⁰ μG allowance.

The terminal premise for loads 29–53 is supplied by **Main** through [datetwelve.py](../generators/rounded/datetwelve.py). It generates `Uniform2754ChainRepairRoundLastEight`, where `Uniform2754.PriceBridge.OrderedReserve.certifiedTerminal : OneTerminal` follows from `OrderedAssign.dateTwelveSharp`.

### Adjusted gap schedule

W5 `376a17f5` supplies `portfolio_paid` for `BeforePaid Adjusted.invoice`. It needs a portfolio for each active width and load 29–73 with initial coverage, six transitions, readiness at step six, root offers and price, and offers and prices for dates 1–25. The opening module provides the initial ledger construction. **Open** supply the remaining witnesses.

Use `deep_of_allocated` with `G = Adjusted.invoice` for this route. `Adjusted.total` gives 501,217,897 ticks, leaving 558,038,325 of 1,059,256,222 for S, F and C. This gives 596,500 extra ticks compared with the `gapFee` route. Count exactly one schedule.

The final integration step is to supply the six top-level arguments together on one revision, verify the generated imports and run the strict axiom checks. The conditional reductions in this inventory should not be counted a second time as independent estimates.
