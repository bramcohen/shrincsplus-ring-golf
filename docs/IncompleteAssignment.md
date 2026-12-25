# From physical assignments to the Incomplete bill

**Target.** This note concerns checklist item 2.1.5, the `incomplete` price line, which the 2,753 line and the 2,752 candidate both keep ([CHECKLIST.md](CHECKLIST.md), item 2.1.5). Terms: [docs/GLOSSARY.md](GLOSSARY.md).

The remaining proof goal is `Assembly.Paid D`. The following dependencies separate the probability argument from the tables supplied for a particular D.

## Proofs

* [ForestBill](../src/Uniform2754IncompleteForestBill.lean) proves `paidOfCovers`. For each served length, an explicit forest must cover each secondary size by its list of terms. The area alternative covers the run directly. Each term needs weighted boxes with total weight at least one on the event. The cut case needs visibility, a coefficient bound for each degree other than one, and `PaysCut`. The terminal comparison `FixedSets` implies `PaysCut` by [paysOfFixed](../src/Uniform2754IncompletePrefixBill.lean). The path case needs a degree-zero mass bound and a probability bound per box.
* [CutDot](../src/Uniform2754IncompleteCutDot.lean) bounds a regular event with held history by a dot product. [RoleChord](../src/Uniform2754IncompleteRoleChord.lean) reduces the suffix estimate to a bound for each marked subset and selected set. [GuardFixed](../src/Uniform2754IncompleteGuardFixed.lean) supplies this comparison at cut 44 given the guard scalar inequalities and size bounds.
* At 36 and 40, [TerminalRaw](../src/Uniform2754IncompleteTerminalRaw.lean) proves `fixedOfRaw` for allowed cuts and at most 28 labels. This step uses the intermediate comparison `Raw`. For r marked labels in a selected set of size h the direct bill is the end fold at state (0,h,r), multiplied by r! (h−r)! / 2^(11h). The fold uses node zero of [rates](../src/Uniform2754IncompleteTerminalCurve.lean). The interpolation proof propagates the scalar inequalities through both orders of the word and repair stages.
* [TerminalChoices](../src/Uniform2754IncompleteTerminalChoices.lean) gives a menu for each ordinary contact. An initial center has remaining bit mass at most one. Each specified arrival time and type has mass at most one half. [TerminalMarker](../src/Uniform2754IncompleteTerminalMarker.lean) gives mass at most one for a specified repair marker.

### Terminal cuts 36 and 40

[TerminalBill](../src/Uniform2754IncompleteTerminalBill.lean) proves `fixedOfOrdered`. It reduces the physical comparison to `Ordered` by cancelling the common site factor and averaging over both word masks and the guard column. For every eligible set of h labels with r marked labels, r ≠ 1, the bound proved is an average charge at most r! (h−r)! times the end fold at (0,h,r).

* [TerminalDraw](../src/Uniform2754IncompleteTerminalDraw.lean) bounds the average guard charge for fixed survivors and at most four fresh labels. Only the fresh labels incur an ordering factor.
* [TerminalTable](../src/Uniform2754IncompleteTerminalTable.lean) proves that the total mass of the ordered histories over the common target words is exactly n! times the table entry, where n counts new arrivals. The entry retains the failure mask, survivor count and marked count.
* [TerminalWordFee](../src/Uniform2754IncompleteTerminalWordFee.lean) proves `wordFeeLe` for a family determined by the target word and the choices on incoming and arriving labels. At fixed failure mask and survivor count, the sum of target fees times comparison probabilities, run bit weights and arrival prices is bounded by the word table times r! (n−r)!, with r marked arrivals among n. [TerminalMultiplicity](../src/Uniform2754IncompleteTerminalMultiplicity.lean) counts the label orders compatible with a tagged history.
* [TerminalHandoff](../src/Uniform2754IncompleteTerminalHandoff.lean) identifies the next incoming centers with the previous survivors. [TerminalActiveMask](../src/Uniform2754IncompleteTerminalActiveMask.lean) shows that discarding silent labels preserves the failure mask.
* [TerminalRepairCover](../src/Uniform2754IncompleteTerminalRepairCover.lean) gives a layout for every slot in a list of distinct missed slots. Each label belongs to at most one such slot. [TerminalNamedRows](../src/Uniform2754IncompleteTerminalNamedRows.lean) bounds the sum over layouts and label subsets by a single ordering factor times the repair recurrence. [TerminalMonotone](../src/Uniform2754IncompleteTerminalMonotone.lean) compares that recurrence with the repair polynomial for the failure mask.
* [TerminalRowFold](../src/Uniform2754IncompleteTerminalRowFold.lean) combines the repair bounds for a family of shapes. Agreement on the repair labels must determine the family member. [TerminalRowCover](../src/Uniform2754IncompleteTerminalRowCover.lean) proves the weighted sum bound even when several layouts fit the same member.
* [TerminalStageSets](../src/Uniform2754IncompleteTerminalStageSets.lean) orders the label partition by stage. Cut 36 consumes the first word arrivals, first repairs, second word arrivals and second repairs. Cut 40 pays the initial centers before the final word arrivals and repairs. Both leave exactly the fresh guard labels.
* [TerminalGuardTails](../src/Uniform2754IncompleteTerminalGuardTails.lean) sums free suffixes and charges one quarter per specified two-bit guard tail. [TerminalBothTails](../src/Uniform2754IncompleteTerminalBothTails.lean) and [TerminalPhysicalTails](../src/Uniform2754IncompleteTerminalPhysicalTails.lean) prove membership for physical contacts. [TerminalPrefixProduct](../src/Uniform2754IncompleteTerminalPrefixProduct.lean) factors the remaining prefix prices between words.
* [TerminalMaskWord](../src/Uniform2754IncompleteTerminalMaskWord.lean) proves `runBillLe` after summing unused comparisons and the shared target. [TerminalWordStage](../src/Uniform2754IncompleteTerminalWordStage.lean) combines this with the repair bound for a continuation that can depend on the fixed history. [TerminalStageLimits](../src/Uniform2754IncompleteTerminalStageLimits.lean) proves the capacity conditions from disjoint incoming and remaining sets with at most 28 labels.
* [TerminalChainBill](../src/Uniform2754IncompleteTerminalChainBill.lean) and [TerminalPayChain](../src/Uniform2754IncompleteTerminalPayChain.lean) prove the fold bounds for families of labeled entries at 36 and 40, respectively. The continuation after the final word may be any nonnegative vector, including the guard seed. Entries must satisfy the word data conditions and the run choices and repair roles must distinguish family members.
* [TerminalLedgerExists](../src/Uniform2754IncompleteTerminalLedgerExists.lean) constructs a valid record for each physical realization. [TerminalLedgerFit](../src/Uniform2754IncompleteTerminalLedgerFit.lean) recovers a shape from its ordinary roles at fixed record and guard choice. [TerminalLedgerCover](../src/Uniform2754IncompleteTerminalLedgerCover.lean) sums the charges in such a record.
* [TerminalPointwise](../src/Uniform2754IncompleteTerminalPointwise.lean) covers every draw by a common finite family of records. [TerminalPrefixRows](../src/Uniform2754IncompleteTerminalPrefixRows.lean) shows that the repair layouts need only the first 44−B target bits. The guard pays for the final two. [TerminalTargetAverage](../src/Uniform2754IncompleteTerminalTargetAverage.lean) sums these prefixes and averages over both mask columns and the guard.

### Terminal theorem

[TerminalFixed](../src/Uniform2754IncompleteTerminalFixed.lean) proves `orderedBound` and `fixed36or40`. For either allowed cut and n ≤ 28, the only row data hypotheses of `fixed36or40` are `Differences A.roots`, `Matches spec32 lastCode` and `Enough A.rho`. There is no remaining physical assignment hypothesis for these cuts. The same module gives `fixedTerminal` and `roleTerminal` for 36, 40 and 44 with t ≤ 28. The individual theorem for cut 44 needs only its guard inequalities and the size bounds.

### Wave cuts 28 and 32

[WaveBoxes](../src/Uniform2754IncompleteWaveBoxes.lean) proves `Book.paysCut`. This is the interface for fractional choices. For every regular draw the total weight over all compatible offers must reach one. The set of owners can change from one offer to another. The proof uses [WaveOffer](../src/Uniform2754IncompleteWaveOffer.lean) to split off the future rank law and [WavePhysical](../src/Uniform2754IncompleteWavePhysical.lean) to sum across owner sets. For each fixed S and L, `Book.paid` asks for the unmarked bill described below. This avoids requiring every fractional choice to use every owner of an essential set.

[WaveMarks](../src/Uniform2754IncompleteWaveMarks.lean) constructs one selection rule per slot independent of the available counts. Its polynomial equals the price returned by the solver. The total selected weight reaches one for every feasible inventory. [WaveSplit](../src/Uniform2754IncompleteWaveSplit.lean) combines prices over actual subsets of early and late names, including the dependence of the next slot on earlier counts. [WaveDepart](../src/Uniform2754IncompleteWaveDepart.lean) sums ordinary return choices.

#### Labeled repair choices

[WaveMaskScheme](../src/Uniform2754IncompleteWaveMaskScheme.lean) compiles the solver into tests with a slot and a generation. Each test receives actual sets of early and late labels. `repairsLe` bounds the cost across all partitions by the repair factor for that monomial. [WaveCentralFee](../src/Uniform2754IncompleteWaveCentralFee.lean) proves `testFeeLe` for the proposed class and central fees. The geometric estimates that justify charging these fees to physical positions remain open.

[WaveStock](../src/Uniform2754IncompleteWaveStock.lean) proves coverage for the same choices. The hypothesis `Stocked` requires sufficient width, the inventory size bound and a pool of available labels per class that supports each subsequent choice. [WaveSlotDraw](../src/Uniform2754IncompleteWaveSlotDraw.lean) adds the outer and optional inner witnesses. [WaveMaskDraw](../src/Uniform2754IncompleteWaveMaskDraw.lean) gives coverage across the failed slots under a condition on the slots already processed and the labels already used. [WaveWordDraw](../src/Uniform2754IncompleteWaveWordDraw.lean) establishes this condition for an individual physical word. It requires a set of active ordinary labels, a joined but unvisited sibling at each failure, and no next arrival at the first three failed slots when the good flag is set. Each continuation sees the actual repair labels chosen so far.

[WaveWindow](../src/Uniform2754IncompleteWaveWindow.lean) derives the occupied area from the frontier and the known-site capacity. [WaveUnion](../src/Uniform2754IncompleteWaveUnion.lean) bounds that area by one clipped marker width per label. [WaveConflict](../src/Uniform2754IncompleteWaveConflict.lean) bounds the width attributable to a previously used label. [WavePhysicalStock](../src/Uniform2754IncompleteWavePhysicalStock.lean) constructs a feasible inventory when no central position is available. [WaveSiteSlot](../src/Uniform2754IncompleteWaveSiteSlot.lean) supplies both central alternatives, including removal of the outer witness from the inner pool. The passage from these labeled draws to weighted offers and the estimates on transitions between words remain open.

[WaveWitness](../src/Uniform2754IncompleteWaveWitness.lean) proves `physicalWord`. A regular event supplies a normalized stage with legal choices, the comparison mask on active labels, a good flag determined by actual fresh arrivals, and the coverage bound for each penalty. [WaveJoin](../src/Uniform2754IncompleteWaveJoin.lean) gives the handoff between consecutive words. Survivors become the next incoming centers. The following fresh ordinary labels and early repair labels are disjoint from all current owners. [WaveTransfer](../src/Uniform2754IncompleteWaveTransfer.lean) proves the capacity conditions and the charge for the late pool split into retained names and the two kinds of return.

#### Finite repair assignments

[WaveSlip](../src/Uniform2754IncompleteWaveSlip.lean) records each selection as a finite tree with branch tags, fractional weights and actual label sets. The tags keep distinct branches with the same labels separate. [WaveSlipCover](../src/Uniform2754IncompleteWaveSlipCover.lean) proves that fitting records have total weight at least one for any fixed penalty. [WaveFixedSum](../src/Uniform2754IncompleteWaveFixedSum.lean) sums the prices of the same records and all actual subsets of returning names. At fixed early and late sets and return count this sum is at most the monomial's repair factor. [WaveSlipHandoff](../src/Uniform2754IncompleteWaveSlipHandoff.lean) constructs the transfer for two fitting records. It accepts any subsequent set of labels and charges as new only those without an existing owner.

#### Proofs for the unmarked bill

[WaveFamily](../src/Uniform2754IncompleteWaveFamily.lean) proves `runFamilyLe`. Fix the incoming and fresh labels, failure mask, survivor count and good flag. For each fixed history the continuation may depend on that history but must have a common upper bound. The total run price times the continuation is at most this bound times the word table entry and the factorial of the number of fresh labels. The good flag tests the absence of fresh activations immediately following a failed slot among the first three slots. [WaveDelta](../src/Uniform2754IncompleteWaveDelta.lean) separates the complementary class by subtracting the good histories before bounding subfamilies.

[WaveTransition](../src/Uniform2754IncompleteWaveTransition.lean) proves `transitionLe`. It requires a continuation estimate for each history, summed over subsets of departed ordinary labels that return. [WaveMonomial](../src/Uniform2754IncompleteWaveMonomial.lean) identifies its repair factor with the labeled polynomial coefficient for any monomial in the list. The list retains exactly the nonzero coefficients in range.

[WaveStageFee](../src/Uniform2754IncompleteWaveStageFee.lean) proves `stageFeeLe` for a family of labeled records with fixed transition parameters. [WaveHistory](../src/Uniform2754IncompleteWaveHistory.lean) groups the histories by normalized choice and identifies the departed set. [WaveRecordSum](../src/Uniform2754IncompleteWaveRecordSum.lean) sums the repairs and both kinds of returns. The remaining continuation estimate fixes the stage, the repair and both actual return sets. Its bound is x! times `nextMass`, including the factorial for the next late set.

[WaveBlockNames](../src/Uniform2754IncompleteWaveBlockNames.lean) proves `blockNamesLe`. Given the transition bounds it sums the choices of early repairs, late repairs and next early labels over both block modes. The resulting charge is at most a! u! c! times `stepBlock`. [WaveEntry](../src/Uniform2754IncompleteWaveEntry.lean) proves `entryLe`. Summing the choices of incoming centers and oldest labels leaves the divisor k! in the slice and gives the unmarked bill.

[WaveSparse](../src/Uniform2754IncompleteWaveSparse.lean) proves that every fixed repair with nonzero price contributes a monomial retained in the sparse list. This uses the upper bound by the full polynomial before filtering.

[WaveBlockIndex](../src/Uniform2754IncompleteWaveBlockIndex.lean) sums indexed families across both the list and set coordinates of a block. [WaveBlockFee](../src/Uniform2754IncompleteWaveBlockFee.lean) applies this sum to labeled repairs and histories. [WaveEntryFee](../src/Uniform2754IncompleteWaveEntryFee.lean) proves `entryFeeLe` for both cuts. Given `EntryFits` for each record, the remaining price obligation fixes the block index, history, repair, both return sets and oldest set. The required continuation bound is `tailFee` for that index. Actual offers still need to supply these records, their continuation bound and the physical price comparison.

#### Linked records and the terminal payment

[WaveLeg](../src/Uniform2754IncompleteWaveLeg.lean) connects a stage, a repair and a transfer. The number of next late labels selects the penalty. [WaveLegSets](../src/Uniform2754IncompleteWaveLegSets.lean) recovers the next late set from the present late set, the late repairs, next early labels and two return sets. [WaveLegEntry](../src/Uniform2754IncompleteWaveLegEntry.lean) constructs `EntryFits` for every valid transfer with nonzero fixed repair price.

[WaveLegBill](../src/Uniform2754IncompleteWaveLegBill.lean) proves the entry bill given a continuation bound for a fixed transfer. Zero prices can be omitted from this sum. [WaveLegNext](../src/Uniform2754IncompleteWaveLegNext.lean) proves the continuation bound at 28 using the block price at 32 with incoming centers fixed. [WaveLegSeed](../src/Uniform2754IncompleteWaveLegSeed.lean) applies the unpaid terminal estimate after 32.

[WaveLegChain](../src/Uniform2754IncompleteWaveLegChain.lean) proves `Leg.bill28` and `Leg.bill32`. These bound the unmarked sum for a family of linked records with fixed early and late labels. They require valid stages and repairs, matching transfers, valid unpaid terminal entries and uniqueness up to terminal agreement. The physical task is to produce such records with coverage and to bound each offer charge by its record price. The data assumptions are `Terminal.Rates` and `SeedChecks`. The small numerical examples for the terminal normalization use synthetic values and leave all 435 actual seed comparisons deferred.

#### Physical record coverage

[WaveForced](../src/Uniform2754IncompleteWaveForced.lean) minimizes the terminal owner set subject to retaining every incoming center at 36. Every noncenter in that set belongs to a minimal terminal cover contained in it. [WaveForcedGuard](../src/Uniform2754IncompleteWaveForcedGuard.lean) transfers the four-label guard bound from this smaller cover. [WaveForcedParts](../src/Uniform2754IncompleteWaveForcedParts.lean) separates incoming centers from new arrivals before the first repair.

[WaveUnpaid](../src/Uniform2754IncompleteWaveUnpaid.lean) and [WaveEnding](../src/Uniform2754IncompleteWaveEnding.lean) construct valid entries for both unpaid words with their actual comparison masks. The remaining labels are exactly the new guard labels. [WaveLastLeg](../src/Uniform2754IncompleteWaveLastLeg.lean) identifies incoming centers with the survivors at 32. [WaveFirstLeg](../src/Uniform2754IncompleteWaveFirstLeg.lean) links the earlier transfer to the next early and late sets.

[WaveLegCover](../src/Uniform2754IncompleteWaveLegCover.lean) preserves repair weights in the image of each draw. [WaveLinked](../src/Uniform2754IncompleteWaveLinked.lean) proves `cover32` and `cover28`. Every regular draw has a finite family of matching records of total weight at least one. At 28 the choice of penalty may depend on the record already chosen at 32. The following construction turns the records into offers.

#### Offers and price comparison

[WaveCatalog](../src/Uniform2754IncompleteWaveCatalog.lean) takes the union of the finite families for regular draws and groups by owner and late sets. [WaveSnapshot](../src/Uniform2754IncompleteWaveSnapshot.lean) records the full target turns and each owner's relative site and turns from the cut, or from four steps later for a late owner. Relative positions use the canonical residue modulo 2049. Outside the owner set the role is blank. The rank test asks for a realizing draw with those data and the retained rank digits. It depends only on future ranks.

[WaveDesign](../src/Uniform2754IncompleteWaveDesign.lean) and [WaveRoute](../src/Uniform2754IncompleteWaveRoute.lean) construct the covered offers for the two cuts. At 32 the itinerary stores the same transfer twice and charges its weight once. The terminal entries are trimmed to their repair roles. [WaveRouteBill](../src/Uniform2754IncompleteWaveRouteBill.lean) proves that agreement identifies the itinerary when both transfers are fixed.

[WaveRefine](../src/Uniform2754IncompleteWaveRefine.lean) and [WavePay](../src/Uniform2754IncompleteWavePay.lean) reduce `PaysCut` to `Itinerary.Refinements`, monotone roots and the named checks. Fix one itinerary and the target bits up to 44. The sum of the unmarked offer amounts over any finite set of distinct realized shapes must be at most the itinerary price divided by 2^(44−B). The offer amounts already include the fractional repair weight. The following reduction removes the comparison masks.

#### Rank factors and helper bits

[WaveAligned](../src/Uniform2754IncompleteWaveAligned.lean) proves the observed masks on the active labels at each word. [WaveMaskFactor](../src/Uniform2754IncompleteWaveMaskFactor.lean) applies the independent rank columns and the mask marginal. [WaveRankBound](../src/Uniform2754IncompleteWaveRankBound.lean) bounds the probability of the offer test by its mask factors times the probability of the residual event on the final guard digits. This residual event still requires a physical realization.

[WaveBitFee](../src/Uniform2754IncompleteWaveBitFee.lean) separates those mask factors and all fractional weights from the record price. [WaveBitBound](../src/Uniform2754IncompleteWaveBitBound.lean) proves `Itinerary.paysBits`. Its remaining proof premise `BitBound` asks for the sum over distinct physical shapes at fixed itinerary and target turns before 44. Each term is the helper bit probability times the residual guard probability divided by four. The named data assumptions include the rank alphabet matches for both cuts.

[WaveEndLedger](../src/Uniform2754IncompleteWaveEndLedger.lean) merges the incoming centers with first arrivals for the terminal bit calculation. [WaveEndGuard](../src/Uniform2754IncompleteWaveEndGuard.lean) proves `endMean`, bounding the average terminal guard draw by the terminal bit price. The remaining physical bounds must connect realized shapes to this draw and pay the two earlier transfers.

[WaveEndFit](../src/Uniform2754IncompleteWaveEndFit.lean) and [WaveEndGroup](../src/Uniform2754IncompleteWaveEndGroup.lean) place each realized terminal shape in the guard draw. [WaveEndDraw](../src/Uniform2754IncompleteWaveEndDraw.lean) bounds the sum over distinct terminal shapes with fixed guard digits and target turns through slot 43. The factor 1/4 accounts for the last two target bits.

[WaveResidual](../src/Uniform2754IncompleteWaveResidual.lean) groups earlier shapes by a choice of terminal extension. [WaveBridge](../src/Uniform2754IncompleteWaveBridge.lean) averages over guard digits and proves `Itinerary.paysBridge` for cuts 28 and 32. The intermediate premise `BridgeBound` fixes the itinerary, target turns before 44 and one terminal shape. The total helper bit mass of distinct earlier snapshots extending to it must be bounded by its helper bit mass times the transfer fees, once at 32 and twice at 28. The named data checks are unchanged.

[WaveMarginal](../src/Uniform2754IncompleteWaveMarginal.lean) bounds the mass of distinct shapes by a product of bounds on individual role sets. This requires no independence of the sets. [WaveSeparate](../src/Uniform2754IncompleteWaveSeparate.lean) proves `bridgeOfSingle`. The terminal shape supplies the last two target turns and the roles outside the selected set are blank. Hence it suffices to prove `SingleBound` by giving each selected label a bound on its distinct snapshot roles whose product fits the transfer and terminal fees.

[WavePoint](../src/Uniform2754IncompleteWavePoint.lean) and [WaveSlipPoint](../src/Uniform2754IncompleteWaveSlipPoint.lean) factor each repair charge over its labels, using the actual set of returning labels. [WaveLegPoint](../src/Uniform2754IncompleteWaveLegPoint.lean) includes the ordinary runs and their return prices. [WavePathPoint](../src/Uniform2754IncompleteWavePathPoint.lean) proves that the product of `Itinerary.point` over the selected labels is exactly the path fee times terminal bit mass. The intermediate bound `RoleBound` asks for the sum of distinct snapshot roles of one label to fit this explicit price.

[WaveRewind](../src/Uniform2754IncompleteWaveRewind.lean) proves uniqueness of the earlier offset for fixed intervening helper turns. [WavePadding](../src/Uniform2754IncompleteWavePadding.lean) sums over these turns and [WavePadCover](../src/Uniform2754IncompleteWavePadCover.lean) allows multiple possible later roles. [WaveReframe](../src/Uniform2754IncompleteWaveReframe.lean) transports a later role to the earlier target frame. [WaveUnspent](../src/Uniform2754IncompleteWaveUnspent.lean) uses these facts to bound the observations of a terminal label by its terminal bit mass. This suffices for a label with no earlier charge.

#### Single uses and remaining labels

[WaveArrival](../src/Uniform2754IncompleteWaveArrival.lean) and [WaveRunHead](../src/Uniform2754IncompleteWaveRunHead.lean) identify the ordinary contact position and prescribed turns from the run. [WaveRunMass](../src/Uniform2754IncompleteWaveRunMass.lean) sums the free suffix and earlier turns. [WaveShiftMass](../src/Uniform2754IncompleteWaveShiftMass.lean) and [WaveRunOnly](../src/Uniform2754IncompleteWaveRunOnly.lean) apply the result even when the ordinary contact is in the second word.

[WaveSolo](../src/Uniform2754IncompleteWaveSolo.lean) and [WaveSoloRun](../src/Uniform2754IncompleteWaveSoloRun.lean) identify the exact prices in the single-use cases. [WaveRepeat](../src/Uniform2754IncompleteWaveRepeat.lean) proves `bridgeOfRemaining`. The open proof `RemainingBound` concerns a label used by a repair test or present in at least two of the selected parts (the word at 28 when present, the word at 32, and the terminal shape).

[WaveTestRule](../src/Uniform2754IncompleteWaveTestRule.lean) transports a predicate on repair tests through the policy and its selected lists. [WaveTestData](../src/Uniform2754IncompleteWaveTestData.lean) and [WaveRated](../src/Uniform2754IncompleteWaveRated.lean) prove that tests come from a failed slot with the actual class weights and generation limits. An inner test also requires the good flag and a slot before the fourth. [WavePick](../src/Uniform2754IncompleteWavePick.lean) associates a selected label with a test, preserving its price and early or late class.

[WaveSilent](../src/Uniform2754IncompleteWaveSilent.lean) proves that the generation-zero inner position with no ordinary arrival forces a helper turn. [WaveMarker](../src/Uniform2754IncompleteWaveMarker.lean) normalizes the offset even when it wraps around the ring. [WaveMarkMass](../src/Uniform2754IncompleteWaveMarkMass.lean) bounds the sum over free turns at a fixed position by one, or by one half when the turn is prescribed. [WaveMassCases](../src/Uniform2754IncompleteWaveMassCases.lean) combines bounds over possibly overlapping alternatives.

[WaveGrid](../src/Uniform2754IncompleteWaveGrid.lean) maps both earlier endpoints and the interior to a single integer interval of the stated size. [WaveBandMass](../src/Uniform2754IncompleteWaveBandMass.lean) sums over this interval, and [WaveCentralMass](../src/Uniform2754IncompleteWaveCentralMass.lean) handles the central tests. [WavePickPrice](../src/Uniform2754IncompleteWavePickPrice.lean) identifies the selected test price and snapshot time within the transfer.

[WaveTestMass](../src/Uniform2754IncompleteWaveTestMass.lean) proves the no-return price bound, and [WaveTestSnap](../src/Uniform2754IncompleteWaveTestSnap.lean) identifies the observations covered by the test. [WaveRepairOnly](../src/Uniform2754IncompleteWaveRepairOnly.lean) and [WaveRepairSolo](../src/Uniform2754IncompleteWaveRepairSolo.lean) transport this bound to the itinerary. [WavePaired](../src/Uniform2754IncompleteWavePaired.lean) reduces the estimate to labels appearing in at least two selected parts.

#### Continuous runs and returns

[WaveSurvivor](../src/Uniform2754IncompleteWaveSurvivor.lean) proves that a surviving run with a fixed tail costs its bit price times the tail mass. [WaveLastSurvivor](../src/Uniform2754IncompleteWaveLastSurvivor.lean) identifies this tail at 36 with the terminal center. [WaveTailView](../src/Uniform2754IncompleteWaveTailView.lean) projects an itinerary at 28 to one at 32. [WaveFirstSurvivor](../src/Uniform2754IncompleteWaveFirstSurvivor.lean) groups observations by this projected role and [WaveSkip](../src/Uniform2754IncompleteWaveSkip.lean) covers labels absent from the first word.

[WaveReturnOnly](../src/Uniform2754IncompleteWaveReturnOnly.lean) proves `bridgeOfReturns`. The intermediate bound `ReturnBound` fixes one label used in the first word of the itinerary and selected again in the later class Z of that transfer. Its distinct observed roles must fit its point price. The proof at 28 uses the result at 32. This reduction introduces no new table checks.

[WaveLanding](../src/Uniform2754IncompleteWaveLanding.lean) and [WaveAnchor](../src/Uniform2754IncompleteWaveAnchor.lean) retain the actual date and position of a later contact. [WaveTrueBand](../src/Uniform2754IncompleteWaveTrueBand.lean) and [WaveLatePrice](../src/Uniform2754IncompleteWaveLatePrice.lean) charge late markers at their actual generation. [WaveEndTarget](../src/Uniform2754IncompleteWaveEndTarget.lean) proves that fresh terminal roles land in the alternate band. [WaveTailPrice](../src/Uniform2754IncompleteWaveTailPrice.lean) covers all late roles of the second word, including names first seen in the terminal shape.

[WaveOneBack](../src/Uniform2754IncompleteWaveOneBack.lean) and [WaveChainBack](../src/Uniform2754IncompleteWaveChainBack.lean) prove `bridgeOfLegs`. The intermediate bound `Leg.OneBack` fixes the later position, suffix bits and full target turns for one transfer. The earlier roles must have total mass at most the single-label transfer price times the fixed later role mass. [WaveNine](../src/Uniform2754IncompleteWaveNine.lean) rules out a gap of fewer than nine turns after an ordinary departure within two sites of the target.

[WaveFiberRead](../src/Uniform2754IncompleteWaveFiberRead.lean) counts possible earlier bit strings for a fixed later site. The starts in a single residue class have relative mass at most ⌈2^m / 2049⌉ / 2^m after m turns. [WaveOrdinaryBack](../src/Uniform2754IncompleteWaveOrdinaryBack.lean) and [WaveReturnPrice](../src/Uniform2754IncompleteWaveReturnPrice.lean) use the nine-turn gap to charge at most 1/512 times the run price and later mass.

[WaveMarkGap](../src/Uniform2754IncompleteWaveMarkGap.lean) proves the corresponding gap for repair markers. At exactly nine turns only coordinate zero can return. [WaveGridSpan](../src/Uniform2754IncompleteWaveGridSpan.lean) separates the endpoints at generation d−1 from the interior at generation d. [WaveGroupBack](../src/Uniform2754IncompleteWaveGroupBack.lean) counts consecutive starts together. [WaveWidthPrice](../src/Uniform2754IncompleteWaveWidthPrice.lean) bounds the combined price by 3 · 2^d / 2048.

[WaveTestBack](../src/Uniform2754IncompleteWaveTestBack.lean) proves the return bound for central and band tests. [WaveRepairBack](../src/Uniform2754IncompleteWaveRepairBack.lean) identifies the observed marker for a selected repair label. [WavePaid](../src/Uniform2754IncompleteWavePaid.lean) combines these proofs to give `paysWave` at cuts 28 and 32 for n ≤ 28, monotone upper roots and the named data checks below.

#### Alternative with fixed owners

This alternative is independent of `paysWave`.

[WaveCover](../src/Uniform2754IncompleteWaveCover.lean) proves `fixedOfAllocation` for an allowed early cut with at most 28 labels, monotone upper roots and the scalar checks below. The remaining physical task is to build an `Allocation` for each nonempty selected set S. For a shape e, its selection probability may be split across several late sets L ⊆ S. Each label of L must have first lag at least four. With I = |S|−|L| and J = |L|, the sum for L of the allocated weights times target and helper bit probabilities must be at most I! J! times the sum of the exact fold divided by k! over states with k+a = I and u+c+d = J.

* [WaveCharge](../src/Uniform2754IncompleteWaveCharge.lean) bounds the site and marker products by charging offsets zero and four. The allocation is independent of the marked subset.
* [WaveCounts](../src/Uniform2754IncompleteWaveCounts.lean) and [WavePool](../src/Uniform2754IncompleteWavePool.lean) count late sets containing j of the r marked labels. The ordering factors yield r! (I+J−r)! times the product of the two binomial coefficients in the wave entry.
* [WaveMass](../src/Uniform2754IncompleteWaveMass.lean) sums over the states. [WaveRaw](../src/Uniform2754IncompleteWaveRaw.lean) lifts the grouped price comparisons through that sum to both chord endpoints.

[WaveMasks](../src/Uniform2754IncompleteWaveMasks.lean) and [WaveProjection](../src/Uniform2754IncompleteWaveProjection.lean) retain the guard draw and the comparison columns at 28, 32, 36 and 40. At cut 32 the column at 28 is unrestricted. [WaveAverage](../src/Uniform2754IncompleteWaveAverage.lean) turns a fractional cover for each mask outcome into an allocation by averaging.

[WaveChain](../src/Uniform2754IncompleteWaveChain.lean) proves that it suffices to use `shortBill`. Each transition draws all L reused names from a single class of size y+L and retains y. Its ordering factor is (y+L)! / y!. [WaveSlice](../src/Uniform2754IncompleteWaveSlice.lean) includes the corresponding entry states in the full sum. Showing that the physical choices satisfy these restrictions remains part of constructing the cover.

## All five cuts

[WaveAllCuts](../src/Uniform2754IncompleteWaveAllCuts.lean) proves `CutChecks.pays`. For t ≤ 28 it supplies `PaysCut` for every allowed cut. The route selects `paysWave` at 28 and 32 and `fixedTerminal` at 36, 40 and 44. The hypotheses in `CutChecks` are monotonicity of the upper roots and the named checks on roots, repair fees, seed words and code tables.

## Path estimate

[PathPaid](../src/Uniform2754IncompletePathPaid.lean) proves `Checks.box` for any box with the history conditions in [PathBox](../src/Uniform2754IncompletePathBox.lean). The target condition may use directions before t. Both the target and each helper may use the initial ⌊(t−1)/4⌋+1 rank words. The helper histories can retain later directions. The theorem applies at every t from 1 through 44 and load from 4 through 28.

* [PathRule](../src/Uniform2754IncompletePathRule.lean) and [PathChain](../src/Uniform2754IncompletePathChain.lean) prove the backward induction for the stored recurrence. [PathDirect](../src/Uniform2754IncompletePathDirect.lean) applies the terminal guard estimate after refreshing the target suffix and every guard rank. Earlier history survives the refresh.
* [PathSend](../src/Uniform2754IncompletePathSend.lean) separates the comparison at the last turn of a hop from the retained rank words. [PathDigit](../src/Uniform2754IncompletePathDigit.lean) averages out all other rank coordinates. [PathInputs](../src/Uniform2754IncompletePathInputs.lean) proves that the comparison probability equals half of one plus half the tie probability. The tie probability is the sum of the squares of the sixteen digit frequencies.
* [PathAdvance](../src/Uniform2754IncompletePathAdvance.lean) charges either a joined site or one helper with a matching sibling and a successful comparison. [PathJoined](../src/Uniform2754IncompletePathJoined.lean) bounds the joined sites for each fixed helper draw.
* [PathDual](../src/Uniform2754IncompletePathDual.lean) and [PathDiscount](../src/Uniform2754IncompletePathDiscount.lean) charge a discount m across eleven turns. A layer with width M and at most C reachable terminal sites adds at most max(0, m−qM) C to the price. [PathSpan](../src/Uniform2754IncompletePathSpan.lean) bounds the terminal contribution by 2m + e(W−m), where W is the final width, m ≤ W and e bounds the terminal count. Shorter intervals take m = 0.
* [PathScreen](../src/Uniform2754IncompletePathScreen.lean), [PathScan](../src/Uniform2754IncompletePathScan.lean) and [PathBook](../src/Uniform2754IncompletePathBook.lean) use those prices to rule out intervals of site counts. Each row checks both the present and predecessor bound. [PathWindow](../src/Uniform2754IncompletePathWindow.lean) uses only later rows to price the terminal windows.

### Weighted prefix covers

[PrefixRows](../src/Uniform2754IncompletePrefixRows.lean) proves `paidOfPrefixes`. It separates the suffix checks from the two prefix cases. Explicit forests supply covers by size and term. An area row supplies one cover for the run event. [PrefixFamily](../src/Uniform2754IncompletePrefixFamily.lean) needs degree zero for a path and every degree except one for a cut.

[PrefixArea](../src/Uniform2754IncompletePrefixArea.lean) proves `Stem.areaCover` given a weighted primary cover by rooted histories. [PrefixOccupancy](../src/Uniform2754IncompletePrefixOccupancy.lean) bounds the number of unpaid sites after h levels by a residual interval price, with zero unpaid at level 46. [PrefixBonus](../src/Uniform2754IncompletePrefixBonus.lean) expands the resulting area bound over subsets of spots. [PrefixBundle](../src/Uniform2754IncompletePrefixBundle.lean) covers each licensed subset by injective assignments to helpers and proves the history requirements for either suffix route from `Stem.Known`.

[PrefixSum](../src/Uniform2754IncompletePrefixSum.lean) bounds the marked charge by the primary mass times a finite sum. Each subset contributes its tilt weight, the sum over injective assignments of products of helper rates, and an elementary symmetric coefficient on the subset. This uses a zero price at stamp zero in each positive required degree. [PrefixScale](../src/Uniform2754IncompletePrefixScale.lean) allows overlapping primary histories with nonnegative fractional weights.

The [threshold test](../tools/incomplete_prefix_occupancy_check.py) covers 11,527 triples of helper count, date and length before the width choice. There are 11,162 nonterminal windows requiring `ResidualCheck` and 365 terminal cases. The tests do not discharge the Lean data checks.

### Explicit secondary forests

[PrefixShape](../src/Uniform2754IncompletePrefixShape.lean) projects a clipped trail to a set of distinct spots. Its size is unchanged and its helpers can be assigned injectively. For a nonempty set the latest occupied generation plus one determines a level b. [PrefixRescale](../src/Uniform2754IncompletePrefixRescale.lean) applies `Many.rescale` at that level. The new gap is the old gap divided by 2^(h−b), rounded down.

[PrefixIndex](../src/Uniform2754IncompletePrefixIndex.lean) proves that it suffices to cover each nonempty group by a term indexed by its level. The list can omit empty groups. Every listed term must still pay its own bound. [PrefixPrimary](../src/Uniform2754IncompletePrefixPrimary.lean) transfers a weighted cover at a fixed frame to both the area event and a forest group at that frame.

[PrefixReplay](../src/Uniform2754IncompletePrefixReplay.lean) defines a backward recurrence. The state records the remaining length and degree, previous reach plus gap, current reach and whether a latest-level spot is still needed. [PrefixGroup](../src/Uniform2754IncompletePrefixGroup.lean) bounds the group's total elementary symmetric coefficient by this recurrence. The [replay test](../tools/incomplete_prefix_replay_check.py) compares 981 small cases with direct enumeration.

[PrefixTerm](../src/Uniform2754IncompletePrefixTerm.lean) proves `PrimaryCover.term`. The primary bound applies to each spot set separately after summing histories and injective assignments. The marker check compares the recurrence with the term's stored coefficient for each required degree. These are separate inputs. The recurrence proof does not certify the generated marker tables. [PrefixExtract](../src/Uniform2754IncompletePrefixExtract.lean) also proves a coefficient bound at nonnegative prices for the area calculation, including the constant term at price zero.

### Prices for secondary assignments

[PrefixPinned](../src/Uniform2754IncompletePrefixPinned.lean) proves `Stem.pinnedRates` from an exposure date per helper. At a possible hit one can pay for up to eleven fresh bits, or use the last known site. [PrefixWords](../src/Uniform2754IncompletePrefixWords.lean) bounds the number of hits by exchanging the following bit window with an arbitrary word. [PrefixResidues](../src/Uniform2754IncompletePrefixResidues.lean) counts complete turns around the ring and allows one further hit if the offset falls within the remainder. Impossible hits can have price zero. [PrefixLatest](../src/Uniform2754IncompletePrefixLatest.lean) supplies the exposure date and site agreement for each helper named by the primary marks, even when a name occurs more than once.

[PrefixConsume](../src/Uniform2754IncompletePrefixConsume.lean) splits the injective assignment sum according to whether a specified helper is used and at which spot. [PrefixRoll](../src/Uniform2754IncompletePrefixRoll.lean) removes the reused helpers one at a time. A bound on the remaining assignments supplies the base case. [PrefixFresh](../src/Uniform2754IncompletePrefixFresh.lean) provides one such bound by allowing independent assignments.

[PrefixEnvelope](../src/Uniform2754IncompletePrefixEnvelope.lean) combines coefficient extraction with the reuse product, dividing out the fresh factor at a reused spot. [PrefixQuote](../src/Uniform2754IncompletePrefixQuote.lean) proves `PrimaryCover.quoted` for a chosen extraction price at each required degree. The price may be zero at degree zero. The [product test](../tools/incomplete_prefix_invoice_check.py) covers 350 small marked assignment bills.

### Concrete primary cover

[PrefixCharges](../src/Uniform2754IncompletePrefixCharges.lean) proves `Stem.paidOfCharges`. Given the suffix checks, the remaining obligations are `Stem.Charges` on every served row. The theorem constructs the histories, spot assignments and weighted cover. It does not assume coverage of the physical event.

* [PrefixCatalog](../src/Uniform2754IncompletePrefixCatalog.lean) takes one layout per observed run and secondary frame, then removes duplicates. A layout stores the first and secondary frames, the gap start and both lists of primary marks.
* [PrefixSnapshot](../src/Uniform2754IncompletePrefixSnapshot.lean) records sites through date t and turns and rank digits strictly before t, where t = j+1. Target and helper records form a joint snapshot. [PrefixReplayView](../src/Uniform2754IncompletePrefixReplayView.lean) proves that matching snapshots preserve the first-failure condition.
* [PrefixActual](../src/Uniform2754IncompletePrefixActual.lean) uses every pair of a layout and a snapshot with unit weight. It proves the primary cover and supplies the exposure, rank and rate conditions. [PrefixAutomatic](../src/Uniform2754IncompletePrefixAutomatic.lean) uses the latest pin for an old helper and 1/2048 for a fresh helper.
* [PrefixConcrete](../src/Uniform2754IncompletePrefixConcrete.lean) takes `ExplicitChecks`. Supply the latest-level index map, a bound on each weighted column sum by twice the primary price, the zero-stamp condition and the marker recurrence bound. [PrefixDirect](../src/Uniform2754IncompletePrefixDirect.lean) takes `AreaChecks`. Supply the residual window when needed, a normalized tilt, the zero-stamp condition and bounds on the marked sums for each required degree.

[PrefixPopulation](../src/Uniform2754IncompletePrefixPopulation.lean) bounds the sum of snapshot masses for one layout by the probability of the first-failure event with the stated frame and marks. [PrefixForget](../src/Uniform2754IncompletePrefixForget.lean) shows that removing the earlier helper restrictions while retaining all marks gives an upper bound on each spot rate.

### From snapshots to stopped moments

[PrefixGrouped](../src/Uniform2754IncompletePrefixGrouped.lean) sums the snapshot probabilities for each layout after relaxing the rates. [PrefixGroupedArea](../src/Uniform2754IncompletePrefixGroupedArea.lean) applies the same reduction separately to each marked subset.

[PrefixPlanBill](../src/Uniform2754IncompletePrefixPlanBill.lean) groups layouts by the first frame, gap start, left length and mark pattern. The ordered list of helper names distinguishes layouts within a group. Given a common bound on their costs times their probabilities in terms of the individual helper fees, summing the group charges at most one ordered moment times the common factor.

[PrefixPaidRoll](../src/Uniform2754IncompletePrefixPaidRoll.lean) bounds the product of a moment and a column sum using a stored moment ceiling for each degree. Each old helper can take at most one spot. The remaining spots use distinct fresh helpers charged at 1/2048. The minimum degree survives the removal of old helpers and can be set to the number of spots or to zero. [PrefixScalar](../src/Uniform2754IncompletePrefixScalar.lean) bounds the resulting recursion by a product of independent prices for the old helpers.

These reductions still need the probability bound for each layout and the stored moment certificates. The Python comparisons use small rational examples.

### Layout probability and column costs

[Injections](../src/Uniform2754IncompleteInjections.lean) now proves the individual history estimate for any list of valid marks. The earlier theorem for a full split follows by forgetting the split. This lets [PrefixListed](../src/Uniform2754IncompletePrefixListed.lean) cover each population using the first failure and the marked sites alone. The cover is a union bound because stopped histories may overlap.

[PrefixLayoutCharge](../src/Uniform2754IncompletePrefixLayoutCharge.lean) proves the layout probability bound. Its ledger has one row for each target and stopped history, with zero weight for a different first frame. Averaging over targets leaves a factor of twice the return price times the ledger charge for the distinct helper names.

[PrefixMenuColumns](../src/Uniform2754IncompletePrefixMenuColumns.lean) needs one common ceiling per plan for the return factor times the stopped moment times the column cost. The proof picks a layout attaining the largest cost in the group, so it also applies when the costs depend on the helper names.

[PrefixColumnProduct](../src/Uniform2754IncompletePrefixColumnProduct.lean) gives a sufficient bound on the moment times the column cost. For r spots and a minimum degree c ≤ r, multiply the premium by p^(r−c) and one factor p+B per old helper. Here B bounds that helper’s summed rates on the spots. Stored ceilings for the frame ledger, the helper rate bounds and the sum over plans remain to be supplied.

### Combining first frames

[PrefixAllRows](../src/Uniform2754IncompletePrefixAllRows.lean) defines the ledger for all targets and equates its moments to the averages of the stopped moments. [PrefixOutline](../src/Uniform2754IncompletePrefixOutline.lean) retains the gap start, split position and pattern. For a fixed outline, distinct plans have different first frames. A stopped term contributes to just one frame, so [PrefixFrameMoment](../src/Uniform2754IncompletePrefixFrameMoment.lean) bounds the sum of their moments by a single unfiltered moment.

[PrefixOutlineTotal](../src/Uniform2754IncompletePrefixOutlineTotal.lean) applies this bound to the largest layout cost in each outline. The remaining moment input is `Layout.Stored`. Supply an upper bound on the average stopped moment for each degree from zero through q.

* [PrefixScalarColumns](../src/Uniform2754IncompletePrefixScalarColumns.lean) takes a bound on the sum of spot rates per old helper and an outline ceiling on the product including the return price. It extracts twice the premium at the number of spots.
* [PrefixScalarArea](../src/Uniform2754IncompletePrefixScalarArea.lean) takes a positive marker value and an outline ceiling on the tilted product. It extracts twice the premium at zero, then divides by the marker value raised to the requested degree.

The bounds still require the outline sums and stored moment certificates. No generated table checks are asserted here.

### Primary invoices

[PrefixPaidInvoices](../src/Uniform2754IncompletePrefixPaidInvoices.lean) proves `Stem.paidOfInvoices`. It takes the suffix checks, one stored moment certificate per row, and primary invoices for each gap length. This is a conditional reduction. The numerical ceilings and the marker bounds still require certificates.

For an explicit forest, [PrefixForestInvoice](../src/Uniform2754IncompletePrefixForestInvoice.lean) uses the latest level, zero-stamp test and marker bound from the earlier forest checks. For every allowed spot set of size c, [PrefixMixedColumns](../src/Uniform2754IncompletePrefixMixedColumns.lean) accepts scalar and degree allowances per outline. Sum the scalar allowances against the row’s scalar field and each degree allowance against its degree field. Each layout can use either route.

* The scalar route bounds the product of p plus the helper’s summed spot rate for each old helper, multiplied by the return price.
* The degree route uses [PrefixReuseBasis](../src/Uniform2754IncompletePrefixReuseBasis.lean) to expand the old-helper recurrence. At a leaf with b fresh spots and d old names, the coefficient of degree e is one when d+b=e+c and zero otherwise. Only e in the range from zero through q−c contributes when c ≤ q. When c exceeds q the sum is empty.

[PrefixFollow](../src/Uniform2754IncompletePrefixFollow.lean) bounds each old-helper rate by reachability from its latest mark. [PrefixSiteCap](../src/Uniform2754IncompletePrefixSiteCap.lean) uses a nonnegative threshold plus the sum of excess rates over the secondary sites to bound any c-spot choice. It supplies sufficient conditions for either route.

For an area row, [PrefixAreaInvoice](../src/Uniform2754IncompletePrefixAreaInvoice.lean) takes the residual check and normalized tilt. For each required marker degree r, supply the zero-stamp test, a positive extraction value x, and outline ceilings whose sum is at most the stored area times the marker entry times x^r. [PrefixAreaCeiling](../src/Uniform2754IncompletePrefixAreaCeiling.lean) gives a sufficient product bound using only the latest marked spots for the helper bonuses.

### Pricing outlines without target histories

[PrefixPaidTables](../src/Uniform2754IncompletePrefixPaidTables.lean) gives `Stem.paidOfTables`. For each row and gap length choose a finite set S containing the outline of every realized layout. The price comparisons over S use the gap length, helper count, row data and outline fields. They do not use tickets or release histories. The stopped moment and suffix hypotheses remain separate.

[PrefixTagged](../src/Uniform2754IncompletePrefixTagged.lean) pairs the route with the first-occurrence rank of each mark. For each rank take the largest level and the coordinate at that level. Marks for one helper at the same level must agree on the coordinate. [PrefixFinalSpots](../src/Uniform2754IncompletePrefixFinalSpots.lean) proves that this construction recovers the complete list of latest spots in helper order.

[PrefixForestTable](../src/Uniform2754IncompletePrefixForestTable.lean) uses one invoice per active spot count c, shared across all latest levels and all allowed c-element subsets. For each outline, choose a nonnegative threshold at each spot and bound either the scalar cost or all required degree coefficients. Both sets of allowances are nonnegative, so adding extra outlines to S is safe if the larger sums fit the row.

[PrefixAreaTable](../src/Uniform2754IncompletePrefixAreaTable.lean) sums the explicit tilted rate over S for each required marker degree. Its proof uses nonnegativity of the rate to include unrepresented outlines.

### Enumerating both sides of the gap

[PrefixPaidEnumeration](../src/Uniform2754IncompletePrefixPaidEnumeration.lean) instantiates the finite cover in `paidOfTables`. Choose a minimum level m between zero and the smaller of five and 11−(4+k)−t, with natural subtraction. [PrefixMinAge](../src/Uniform2754IncompletePrefixMinAge.lean) proves that all actual marks meet this cutoff.

[PrefixEnumerate](../src/Uniform2754IncompletePrefixEnumerate.lean) ranges over gap starts from zero through 2048−L. Enumerate a left trail with gap L−1 and a reflected right trail with gap L. Their combined length is at most q+2. [PrefixTwoReturns](../src/Uniform2754IncompletePrefixTwoReturns.lean) proves this length bound by showing that there can be at most one repeated mark on each side of the midpoint. Enumerate sets of zero, one or two level-ten returns. Keep legal matches with at most q distinct helpers. [PrefixReturnCode](../src/Uniform2754IncompletePrefixReturnCode.lean) reconstructs the order, degree and return exponent from the route and return set.

[PrefixReplayTotal](../src/Uniform2754IncompletePrefixReplayTotal.lean) bounds a nonnegative outline sum by the sum over starts of products of two side prices. It requires a bound on the combined cost of all return sets for each pair of trails. Each side price is a backward recurrence over the previous and current endpoints with q+2 steps available. The right side may use the full step bound by monotonicity. This is a proof of an upper bound. It does not evaluate the full enumeration or certify the stored side prices.

### Charging returns on the two sides

[PrefixRestricted](../src/Uniform2754IncompletePrefixRestricted.lean) keeps the return sets for which the bit charge satisfies the source and alias bound and the last spots are a permutation of the surviving tiles. Both conditions hold for every actual layout. [PrefixPaidReduced](../src/Uniform2754IncompletePrefixPaidReduced.lean) therefore allows price tables over this smaller set.

[PrefixPricePairs](../src/Uniform2754IncompletePrefixPricePairs.lean) bounds the sum over returns for one pair of trails. First extend the product of last-use bonuses to all spots, using that each bonus is at least one. Then expand the product of `aliasFee z + p * sourcePrice z` over all subsets. Each permitted set contributes at most its corresponding term. A spot below the generation cutoff gives a zero charge.

[PrefixSideRates](../src/Uniform2754IncompletePrefixSideRates.lean) uses the resulting spot charges in the two backward recurrences. For positive scalar price p the bonus is one plus the reuse ceiling divided by p. For the area bound the bonus is `Extra.bonus`, and the scale and base multiply the sum over starts. This bound allows p equal to zero. Neither theorem evaluates the stored prices.

### Degree prices and mixed invoices

[PrefixScalarInvoice](../src/Uniform2754IncompletePrefixScalarInvoice.lean) supplies an explicit invoice when the scalar side bound fits the allowance. [PrefixAreaSideTable](../src/Uniform2754IncompletePrefixAreaSideTable.lean) supplies the area table from the residual and marker checks and a comparison for each required degree.

[PrefixDegreeTrail](../src/Uniform2754IncompletePrefixDegreeTrail.lean) bounds the limited reuse recursion by the coefficient of degree e in the product of X plus the site ceiling at each spot. The recursion carries a count i of X factors already used. Choosing X increments i and choosing the ceiling preserves i. Removing the limit on the number of ceiling factors increases the sum or leaves it unchanged.

[PrefixDegreeTotal](../src/Uniform2754IncompletePrefixDegreeTotal.lean) sums this bound for routes with distinct helpers. Only the empty return set contributes. The right recurrence supplies the terminal values of the left recurrence, which combines all splits of the degree between the sides. Both recurrences apply the generation cutoff and use at most q+2 steps.

[PrefixMixedInvoice](../src/Uniform2754IncompletePrefixMixedInvoice.lean) separates the degree prices of distinct helpers from the scalar cost of layouts with repeated helpers. It allows separate site ceilings for the two cases. [PrefixPairedCover](../src/Uniform2754IncompletePrefixPairedCover.lean) keeps a smaller cover in which every return pays through its own source and at most one return uses each direction.

### Four flags for repeated helpers

[PrefixPairFlags](../src/Uniform2754IncompletePrefixPairFlags.lean) uses two directions, with a source flag and a return flag for each. A nonempty mask balances if each direction has either both flags or neither. The direction is measured on the original tile, including for a trail enumerated using reflected intervals. The terminal masks correspond to 6, 9 and 15 when the four bits denote the zero endpoint, the other endpoint, the low return and the high return in that order.

[PrefixFlagPrice](../src/Uniform2754IncompletePrefixFlagPrice.lean) charges p plus the reuse ceiling on each unmarked spot. A marked source pays p times its source price. Its return pays the alias price times one plus the ceiling divided by p. The source carries no reuse bonus because the later spot survives. The marked spots determine the return set by selecting level 10.

[PrefixFlagExpansion](../src/Uniform2754IncompletePrefixFlagExpansion.lean) expands the recurrence over all subsets of marked spots, rejecting any repeated flag. [PrefixFlagTotal](../src/Uniform2754IncompletePrefixFlagTotal.lean) bounds the repeated-helper scalar sum by this recurrence on the two sides. The right side supplies one terminal value for each of the 16 possible masks at the end of the left side.

[PrefixSideTable](../src/Uniform2754IncompletePrefixSideTable.lean) proves `paidOfSides`. For each row and gap, supply a generation cutoff and the applicable side comparisons. Each active explicit size can use either the scalar bound alone or the flag and degree bounds together. The area branch uses the tilt comparison at a positive evaluation point for each required degree. The proof still takes the suffix and stopped moment checks as inputs. No stored recurrence values are certified here.

[ForestLevels](../src/Uniform2754IncompleteForestLevels.lean) assigns a term to each level in increasing order. For a list of length `Secondary.height t L`, the entry at index i pays level i+1. The proof supplies the level map and discharges the zero label price for all required positive degrees on the reference grid. The [index check](../tools/incomplete_forest_levels_check.py) covers 43,210 marker lookups over 508 distinct keys for loads 4 through 28. The marker inequalities and primary side prices remain inputs.

[ForestGrid](../src/Uniform2754IncompleteForestGrid.lean) checks the power inequality between each marker price and its adjacent eighth-root nodes. [ForestRows](../src/Uniform2754IncompleteForestRows.lean) verifies all 243 positive levels and degrees in the range 1 ≤ j ≤ 9 and 2 ≤ r ≤ 28. Level zero uses the zero label price. The [interpolation test](../tools/incomplete_forest_chord_check.py) also checks sample coefficient sums.

[ForestChord](../src/Uniform2754IncompleteForestChord.lean) proves that the power inequality is preserved by finite sums and products. [ForestReplayChord](../src/Uniform2754IncompleteForestReplayChord.lean) propagates the inequality through the entire marker recurrence. [ForestSupport](../src/Uniform2754IncompleteForestSupport.lean) shows that the constant coefficient ignores marker prices and that every coefficient above the number of steps vanishes.

[ForestMark](../src/Uniform2754IncompleteForestMark.lean) and [ForestCharges](../src/Uniform2754IncompleteForestCharges.lean) give the single-level and full recurrence bounds on the reference grid. [ForestChecked](../src/Uniform2754IncompleteForestChecked.lean) uses one term per level. At size c, `MarkerChecks` requests the constant coefficient at node 4 and two node bounds with their chord comparison for each required degree from 2 through c. It needs no comparison above c. The actual node bounds and the primary side comparison remain inputs.

### Packing marker coefficients

[ForestWeights](../src/Uniform2754IncompleteForestWeights.lean) verifies that all four marker nodes at each of ten levels use integer weights after scaling by 2^64. [ForestPolynomial](../src/Uniform2754IncompleteForestPolynomial.lean) evaluates the product of the marker factors at an integer base x. When x exceeds the value at one, every coefficient fits in a single base-x digit. [ForestExtract](../src/Uniform2754IncompleteForestExtract.lean) divides digit r by the rth power of the common denominator to recover the rational recurrence. The [packing test](../tools/incomplete_forest_pack_check.py) compares the digits with direct coefficient extraction.

[ForestScan](../src/Uniform2754IncompleteForestScan.lean) groups allowed arcs by their left endpoint, starting at the current endpoint plus the gap allowance and scanning downward. [ForestOffsets](../src/Uniform2754IncompleteForestOffsets.lean) proves that the next scan length is the difference between successive right endpoints. The [scan test](../tools/incomplete_forest_scan_check.py) checks individual thresholds and complete small recurrences.

[ForestMemo](../src/Uniform2754IncompleteForestMemo.lean) verifies a table by the initial values, empty scans and one equality per additional endpoint. [ForestRead](../src/Uniform2754IncompleteForestRead.lean) reads the rational node price from a packed word. [ForestSamples](../src/Uniform2754IncompleteForestSamples.lean) checks the base with a second scan at one. Alternatively, [ForestRoom](../src/Uniform2754IncompleteForestRoom.lean) bounds that scan by a power of the total arc weight, so [ForestSingle](../src/Uniform2754IncompleteForestSingle.lean) needs just one table per node and key at its specified base. These results still require the table entries.

### Small marker tables

[ForestFirst](../src/Uniform2754IncompleteForestFirst.lean) proves that at height one and gap zero the only contributing size is L+1. [ForestSmall](../src/Uniform2754IncompleteForestSmall.lean) gives the first-level prices and shows that all four nodes use the same weights 0 and 1 at height two. The [first-level test](../tools/incomplete_forest_first_check.py) checks that all eight used height-one keys have gap zero.

[ForestEval](../src/Uniform2754IncompleteForestEval.lean) computes the height-two rows using lists. [ForestEvalEq](../src/Uniform2754IncompleteForestEvalEq.lean) proves agreement with the packed recurrence. [ForestTwo](../src/Uniform2754IncompleteForestTwo.lean) checks 348 packed entries for lengths 1 through 8 at gap zero and 5 through 8 at gap one. [ForestTwoPrice](../src/Uniform2754IncompleteForestTwoPrice.lean) gives every coefficient for each node through size 28. Regenerate with `python3 -B tools/incomplete_forest_two.py --write`.

### Thresholds by gap start

[StartThreshold](../src/Uniform2754IncompleteStartThreshold.lean) proves the scalar side bound with thresholds that depend on the gap start, size and source spot. The start belongs to the outline and therefore stays fixed for each invoice. The [threshold test](../tools/incomplete_start_threshold_check.py) checks the sum of the largest rates by cutting at the last selected rate. It includes cases where two starts have disjoint sets of optimal thresholds.

[StartPairs](../src/Uniform2754IncompleteStartPairs.lean) freezes the threshold at the start of each pair of trails. [StartChoice](../src/Uniform2754IncompleteStartChoice.lean) lets repeated helpers and distinct helpers use separate thresholds at each start. Either the scalar comparison or the combined flag and degree comparisons suffice.

[StartTable](../src/Uniform2754IncompleteStartTable.lean) proves `paidOfStarts` for rows using the reference suffix. It takes the stored moment bounds and a table for each required length. The explicit branch uses the start-dependent primary prices and a marker certificate per level. The area branch uses the exact residue formula.

[RateLayers](../src/Uniform2754IncompleteRateLayers.lean) groups excess payments by generation. [RateInterval](../src/Uniform2754IncompleteRateInterval.lean) counts reachable slots by splitting the circular interval at 2049. [RateCeiling](../src/Uniform2754IncompleteRateCeiling.lean) uses the counts to price a given threshold. [RateCut](../src/Uniform2754IncompleteRateCut.lean) proves that cutting at a generation charges the earlier hits at full price and the remaining count at the threshold. Cutting at the height gives a zero threshold. The [numerical test](../tools/incomplete_rate_counts_check.py) checks wrapped intervals and the cutoff formula.

### Reflection across the gap

[RateMirror](../src/Uniform2754IncompleteRateMirror.lean) proves that reversing both coordinates preserves the exact follow multiplicity and the number of hits in each generation. [RateReverse](../src/Uniform2754IncompleteRateReverse.lean) transports a scalar bonus by using the original threshold at the reflected source. [SideMirror](../src/Uniform2754IncompleteSideMirror.lean) proves the identities for clipped intervals and basic prices. The [numerical test](../tools/incomplete_side_mirror_check.py) checks the intervals, counts, threshold charges and weighted trail sums.

### Backward side prices

[SideSuffix](../src/Uniform2754IncompleteSideSuffix.lean) uses a table indexed by the current endpoint r and the minimum permitted left endpoint a. The entry at a covers the entry at a+1 plus the contributions of tiles starting at a. Each such tile with endpoint s uses the entry at (s,r+g+1) for the rest of the trail, where g is the permitted gap on this side. [SideBound](../src/Uniform2754IncompleteSideBound.lean) proves the table bounds replay at any depth. The [numerical test](../tools/incomplete_side_suffix_check.py) compares the recurrence with forward enumeration on 1,500 small instances.

[SideArcs](../src/Uniform2754IncompleteSideArcs.lean) builds the cumulative table from nonnegative integer charges with a common positive scale. Each charge covers the tile price times the sum of eligible charges at its endpoint. An endpoint at the stop uses the scale itself. The [rounding test](../tools/incomplete_side_arcs_check.py) checks 500 comparisons against exact rational totals.

[SideReplayMirror](../src/Uniform2754IncompleteSideReplayMirror.lean) pairs the eligible tiles at each step to prove equality of the two weighted sums under reflection. [SideScale](../src/Uniform2754IncompleteSideScale.lean) compares the sum of paired integer charges against the scalar budget multiplied by the square of the common scale. The rounding test also checks 100 paired bills with different left and right gap limits.

[SideStates](../src/Uniform2754IncompleteSideStates.lean) extends the backward scan to a terminal price and transition charges indexed by an extra state. Any transition that preserves pointwise inequalities can use this bound. The [state test](../tools/incomplete_side_states_check.py) compares the forward and backward sums across both sides for 300 flag and 300 degree examples.

[SideTotal](../src/Uniform2754IncompleteSideTotal.lean) proves that the scalar sum uses the same replay on both sides after reflection. The first side uses gap L−1 and the second uses gap L. [SideChoice](../src/Uniform2754IncompleteSideChoice.lean) gives `Backward.scalarEntries`, which takes integer transition charges per side and start, plus one comparison of the sum of paired charges. These checks suffice for the scalar branch of `StartChoice`.

[SideKernels](../src/Uniform2754IncompleteSideKernels.lean) identifies the flag and degree transitions with the general scan. [SidePair](../src/Uniform2754IncompleteSidePair.lean) bounds the cost of both trails using an intermediate price for each state. [SideMixed](../src/Uniform2754IncompleteSideMixed.lean) gives `Backward.mixedEntries` for the second branch of `StartChoice`. The flag comparison uses the scalar budget. Each required degree uses its own budget.

[AreaLayer](../src/Uniform2754IncompleteAreaLayer.lean) sums the quotient and remainder of the exact follow count over a layer with at most 2049 slots. [AreaBonus](../src/Uniform2754IncompleteAreaBonus.lean) proves `areaByLayer` by charging all slots at the interior price and correcting both endpoints. The [test](../tools/incomplete_area_layers_check.py) compares 3,000 weighted sums and 200 rational bonuses against direct enumeration.

[AreaWidth](../src/Uniform2754IncompleteAreaWidth.lean) proves that each layer below `Secondary.height t L` has at most 513 slots. Theorems `atCut` and `areaAtHeight` apply the cutoff and area formulas at that height without an extra width check.

[AreaArcs](../src/Uniform2754IncompleteAreaArcs.lean) proves `Backward.areaEntries` from two integer transition tables per start and required mark count, the residual check, the zero-label condition and the final comparison after scaling. The tables use the exact follow bonus with the original spot coordinates.

[SideReuse](../src/Uniform2754IncompleteSideReuse.lean) proves that a scalar entry for a larger count and height can serve a smaller one. The new minimum age must be at least the quoted minimum, and the threshold used at the smaller count must equal the one from the quoted count. The [test](../tools/incomplete_side_reuse_check.py) checks 4,000 restrictions.

[SideDistance](../src/Uniform2754IncompleteSideDistance.lean) bounds the possible advance of one tile and proves that a side outside the travel limit has zero replay. [SideZero](../src/Uniform2754IncompleteSideZero.lean) gives `Backward.emptyChoice` for every pair below the required distance. In particular, `fiveChoice` covers minimum age five, length five and loads up to eight for every price and height. The [distance test](../tools/incomplete_side_distance_check.py) checks all eleven age bounds and 10,220 pairs of stops.

[SideUnits](../src/Uniform2754IncompleteSideUnits.lean) bounds a return charge in units of 1/2048. If a cutoff comes after the count is exhausted, the remaining count is truncated to zero. [SideFraction](../src/Uniform2754IncompleteSideFraction.lean) expresses nonnegative prices using natural numerators. [SideCross](../src/Uniform2754IncompleteSideCross.lean) bounds a transition by cross multiplication. The [test](../tools/incomplete_side_integer_check.py) checks 5,000 cases including late cutoffs.

[SideInteger](../src/Uniform2754IncompleteSideInteger.lean) proves `Backward.integerEntry` from a cutoff per source and an integer comparison per eligible transition. The [generator](../tools/incomplete_side_witness.py) emits JSON for a single stop. Use `python3 -B tools/incomplete_side_witness.py 0 5 7 6 1024 1/1000` for minimum age 0, length 5, height 7, count 6 and left stop 1024. For the matching right stop use 1019 and add `--right`. The triples in `cuts` give generation, coordinate and cutoff. The quadruples in `arcs` give current endpoint, generation, coordinate and charge. Omitted entries are zero. The [independent test](../tools/incomplete_side_witness_check.py) also checks the omitted charges. These scripts do not certify the data in Lean.

### Kernel evaluation of a side

[SideEval](../src/Uniform2754IncompleteSideEval.lean) computes rows in decreasing order of the endpoint. Each step adds the new endpoint, removes tiles whose starts exceed the current reach and reads the retained rows at the next permitted start. [SidePending](../src/Uniform2754IncompleteSidePending.lean) proves the sweep retains every eligible endpoint.

[SideNumbers](../src/Uniform2754IncompleteSideNumbers.lean) computes charges using integer arithmetic for prices in thousandths. [SideIndex](../src/Uniform2754IncompleteSideIndex.lean) checks the inverse endpoint lookup for all sources ending before 2048. [SideSample](../src/Uniform2754IncompleteSideSample.lean) computes a left stop of 2043 from the parameters alone with `decide +kernel`. It checks the numerical recurrence. The comparison with the layout bound is a separate proof.

[SideList](../src/Uniform2754IncompleteSideList.lean) proves that a row read covers the sum over any eligible set of distinct right endpoints. The proof allows extra entries in the generated row because every charge is a natural number.

[SideBridge](../src/Uniform2754IncompleteSideBridge.lean) maps a source to its right endpoint and proves injectivity below 2048. The theorem `Backward.generatedBound` bounds replay at any depth by the generated row divided by the scale, given that each generated fee covers the corresponding tile price times an arbitrary natural charge.

[SidePricing](../src/Uniform2754IncompleteSidePricing.lean) proves `generatedSide` for the concrete integer price and `splitQuote` for combining the two sides. The scan uses a full generation while the remaining count exceeds the hits at that generation. It stops at the first rate that fills the count or the minimum rate. Opposite sides use disjoint eligible intervals, so the left and reflected right thresholds can be combined into one function. The [split test](../tools/incomplete_side_split_check.py) checks the separation at lengths one through eight.

[SideBlock](../src/Uniform2754IncompleteSideBlock.lean) computes both sides of each start with the appropriate gap limits. `SideEval.join` adds adjacent blocks, allowing separate kernel checks. `centerBlock` checks the product at start 1021 for length five, height seven, count six, minimum age zero, price 1/1000 and scale 2^256.

[SideTotals](../src/Uniform2754IncompleteSideTotals.lean) gives `Backward.generatedChoice`. For a price p/1000, a positive scale and length, and L·2^h ≤ 2048, it suffices to bound `SideEval.block m L h c p scale 0 (2049-L)` by the scalar budget times the square of the scale. This uses both sides at every start. The two sample checks cover individual starts only.

[SideWide](../src/Uniform2754IncompleteSideWide.lean) computes return prices for several stop distances in one natural number, with distance zero in the low digit. [SideWidePack](../src/Uniform2754IncompleteSideWidePack.lean) proves the formulas for repeated ones, consecutive distances and digitwise bitwise AND. [SideWideFlags](../src/Uniform2754IncompleteSideWideFlags.lean) proves that for digits at least 17 bits wide, the flag in bit 16 implements truncated subtraction on 16-bit inputs and reduction modulo 2049 on inputs below 4098. The [numerical check](../tools/incomplete_side_wide_check.py) compares packed prices with scalar prices.

[SideWideResidue](../src/Uniform2754IncompleteSideWideResidue.lean) proves that the residue at distance d and level i is −(d·2^i + 1024) modulo 2049. [SideWideHits](../src/Uniform2754IncompleteSideWideHits.lean) recovers the scalar interval count including wraparound. [SideWideRates](../src/Uniform2754IncompleteSideWideRates.lean) proves `ratesEq` for up to 2048 distances, digit width at least 17, j ≤ 10, L·2^h ≤ 2048 and c ≤ 28. One vector serves every x, with stop (2x+1)·2^(10−j) + d. This equality covers the return units before multiplication by the running side values.

[SideRoot](../src/Uniform2754IncompleteSideRoot.lean) proves `sharedSideEq` for stops below 2048. Minimum ages 0 and 1 can use the same internal sweep. Every internal query has a positive threshold, and an endpoint with positive start has age at least one. The final row reads at zero, so that step uses the requested minimum age.

[SidePlanes](../src/Uniform2754IncompleteSidePlanes.lean) multiplies packed values by rates using one mask per rate bit. [SidePlaneBits](../src/Uniform2754IncompleteSidePlaneBits.lean) proves `productEq` when the input values fit the selected width and the rates have zeros outside the selected bit range. [SidePlaneRound](../src/Uniform2754IncompleteSidePlaneRound.lean) proves `roundUpEq` for upward division by a power of two. Its size hypothesis includes the rounding increment, so the addition cannot carry into a neighboring digit.

[SidePlaneRange](../src/Uniform2754IncompleteSidePlaneRange.lean) proves that a price with c < 2^top has no bits below j+1−h (natural subtraction) or at and above j+top. [SidePlaneLanes](../src/Uniform2754IncompleteSidePlaneLanes.lean) proves `lanePrices`. When t counts share a length and height, digit d·t+k in the interleaved vector contains the scalar price at distance d for count k.

[SideSweep](../src/Uniform2754IncompleteSideSweep.lean) defines a sweep in decreasing endpoint order, including the ordered list of live endpoints, row size checks and the `Chain` of intermediate equalities to be verified. [SideSweepDot](../src/Uniform2754IncompleteSideSweepDot.lean) recovers the middle coefficient of a product using the radix theorem. [SideSweepIsolate](../src/Uniform2754IncompleteSideSweepIsolate.lean) proves `pairedTotalEq` for two interleaved vectors. The digit width must hold each input and the stride across all lanes must hold n² times the largest pairwise product. These arithmetic results leave the comparison between the sweep and the scalar recurrence as a separate obligation.

The [batch generator](../tools/incomplete_side_batch.py) writes one Lean module to standard output. For example, `python3 -B tools/incomplete_side_batch.py FirstFull 5 5 1,4 1,5 1,6 1,7 --bits 69 --work 71 --budget 360000000` selects L = 5, p = 5 thousandths and four count caps. The numbers in each pair are the minimum age and cap. Use minimum age 1 to return both roots in order 0, 1. Ages 2 and 3 each return a single root. Divide each integer output by 2^(2·bits) for its scaled value.

The generator chooses the digit width from the work width, ten extra bits for the charge and the coefficient shift. At least two lanes are reserved for the final product. The budget controls estimated work per segment. Reducing it shortens each kernel check. In the generated module `Left.chain` and `Right.chain` verify every proposed boundary with `decide +kernel`, `ok` checks the row flags, and `calculated` verifies the final list of products. A smaller `--stop` changes the reversal index and is for tests only. These checks establish the computed values. Applying them to a bill additionally requires the scalar comparison and its size conditions.

[SideCoefficient](../src/Uniform2754IncompleteSideCoefficient.lean) bounds the scalar fee by rounding the base coefficient and the coefficient per return unit upward separately. The theorem `costSize` allows ten extra bits for the result when 1 ≤ p ≤ 12, the shift is at least 15, and the rate is below 32768. [SideCostVector](../src/Uniform2754IncompleteSideCostVector.lean) proves that packed rounding computes this charge digit by digit.

[SideOrdered](../src/Uniform2754IncompleteSideOrdered.lean) proves that a cached price lookup equals pricing the cumulative row at the next threshold, and that dropping higher breakpoints preserves all remaining lookups. [SideLive](../src/Uniform2754IncompleteSideLive.lean) proves that trimming retains precisely the eligible endpoints of a sorted list and that the collected charges remain sorted.

[SideFrame](../src/Uniform2754IncompleteSideFrame.lean) compares two frames by their answers to all remaining queries. [SideChain](../src/Uniform2754IncompleteSideChain.lean) proves `replayEq`. Any verified segment chain from the empty frame to row zero has the same final flag and both root outputs as the uninterrupted sweep. This permits different segment budgets without changing the result.

[SideDigits](../src/Uniform2754IncompleteSideDigits.lean) and [SideTally](../src/Uniform2754IncompleteSideTally.lean) show that each row subtotal fits if the full row passes its digit check and the intermediate additions have sufficient space. [SideCollect](../src/Uniform2754IncompleteSideCollect.lean) expresses a collected digit as a sum indexed by live endpoints. [SideOriginal](../src/Uniform2754IncompleteSideOriginal.lean) describes the corresponding scalar sum and proves its endpoint list has no duplicates. [SideSubsum](../src/Uniform2754IncompleteSideSubsum.lean) compares two such sums by matching each positive term to a distinct endpoint.

[SideLane](../src/Uniform2754IncompleteSideLane.lean) states the local assumptions in `Lane.Valid` for one distance in one lane. [SideActive](../src/Uniform2754IncompleteSideActive.lean) maintains the eligible endpoints. [SideRowCover](../src/Uniform2754IncompleteSideRowCover.lean) matches the scalar charges to the shifted digits. [SideReady](../src/Uniform2754IncompleteSideReady.lean) propagates that comparison through the rows. [SideRootBound](../src/Uniform2754IncompleteSideRootBound.lean) proves `firstRoot` and `secondRoot` for any checked chain satisfying the local assumptions. The second root requires that the scalar fee at 1024 is always zero.

[SideDigitVec](../src/Uniform2754IncompleteSideDigitVec.lean) proves `guardIff`. The bit test is equivalent to a bound on the vector length and a bound on every digit. [SidePackedPrice](../src/Uniform2754IncompleteSidePackedPrice.lean) handles the shorter vectors of remaining distances, proves the per-digit charge bound, and identifies the rounded result. [SideEligibility](../src/Uniform2754IncompleteSideEligibility.lean) verifies that masking leaves each eligible digit unchanged. [SideDecode](../src/Uniform2754IncompleteSideDecode.lean) proves that decoding any positive endpoint below 2048 recovers its index and that a positive minimum age excludes endpoint 1024.

[SideBatch](../src/Uniform2754IncompleteSideBatch.lean) defines the price and size functions for a batch. [SideBatchCost](../src/Uniform2754IncompleteSideBatchCost.lean) proves `pointFee` for every eligible endpoint and lane. [SideBatchBound](../src/Uniform2754IncompleteSideBatchBound.lean) supplies `Lane.Valid` from the batch grid and proves `sideLe`. A checked batch therefore bounds the original scalar side at every stop through the batch limit. A lane configured at minimum age 1 supports both age 0 and age 1 outputs.

[SideBatchTotal](../src/Uniform2754IncompleteSideBatchTotal.lean) proves `Batch.blockLe`. For a batch ending at 2048−L with at least two lanes, the two checked sides and their root size checks bound the full scalar block by the calculated integer amount. The grid size and width conditions imply that the dot product fits across the lanes.

To prove the scalar inequalities, first compile the generated numerical module. Invoke the generator again with the same arguments and `--link ModuleName`, where `ModuleName` is the Lean import of that replay. Compile this second file with the replay, `Uniform2754IncompleteSideCertificate` and `Uniform2754IncompleteSideBatchTotal` on the import path. The proof links the specialized functions to `Batch`, verifies the grid and both root size checks, and proves `bound0`, `bound1`, and so on in output order. Each conclusion bounds the original scalar block by the corresponding entry in `output`. Short tests omit the full block theorems.

[SideCertificate](../src/Uniform2754IncompleteSideCertificate.lean) packages each checked block bound as a `Key`. The generator emits `key0`, `key1` and so on in output order with `--link`. [SideKeyMono](../src/Uniform2754IncompleteSideKeyMono.lean) proves that raising the minimum age, lowering the count cap and lowering the height can only decrease the block sum. Use `Key.restrict` with the height, age and cap inequalities in that order. For unchanged height, `Key.weaken` takes just the age and cap inequalities.

[SideKeyScale](../src/Uniform2754IncompleteSideKeyScale.lean) converts the natural numbers in a `Key` to the rational rate and scalar used by `Backward.generatedChoice`. The rate is the stored price divided by 1000. The scalar is the checked amount divided by the square of the scale. The module proves positivity, the signed width bound and the two rational comparisons.

[SideMenu](../src/Uniform2754IncompleteSideMenu.lean) supplies a checked key for each count from two through q. Start with `Menu.empty` at q = 1. Extend a prefix through count r with a single key at cap r. The old counts keep their keys and the new counts use `Key.weaken`. Use `Menu.take` to select a shorter prefix for a row with smaller q.

[SideKey](../src/Uniform2754IncompleteSideKey.lean) turns a `Key` into a primary price with zero degree coefficients. For any q, `Backward.keyChoice a q` proves `StartChoice` for `a.primary`. A menu supplies the required key at count c by applying it to c and proofs of 2 ≤ c and c ≤ q.

### Regenerating D1 source modules

Run [tools/d1_generate_all.sh](../tools/d1_generate_all.sh) with a destination directory before building D1. For example, from the repository root run

```sh
tools/d1_generate_all.sh src
(cd src && shasum -a 256 -c ../docs/d1_generated.sha256)
```

For a separate build tree, replace `src` in both commands with its Lean source directory. The script runs Python in isolated mode and generates 57 modules in a temporary tree from the generators and the handwritten alphabet and pooled-load tables. It compares the entire output set with the [SHA-256 manifest](d1_generated.sha256) before copying files. It prints one module name per line in alphabetical order. Lake lists the tracked sources only. The build tree must also contain the generated modules so the Lean imports resolve. Git ignores the generated files in the local source directory.

### Building the D1 scalar catalog

Run `tools/d1_generate.sh OUT` with a dedicated output directory. It writes Lean source files and prints one module name per line in build order. Compile the modules against the project library with OUT on the Lean search path and each generated olean available before its dependents. The script itself runs no builds. Repeating the command replaces generated files of the same names.

Each of 70 replay modules is followed by its comparison proof. [SideCatalog](../src/Uniform2754IncompleteSideCatalog.lean) separates the numerical fields from their proofs. The generated `D1Catalog` collects 402 quotes, and `Uniform2754.SideEval.D1.bound` in `D1Bound` gives a start choice for every admissible restriction of each quote with the same price, scale exponent and integer amount. `D1Root` imports this bound and the `paidOfStarts` assembly theorem. A total cost bound additionally requires the row choices, stored moment bounds, forest or area checks and the weighted total.

### D1 load allowances

[D1Ledger](../src/Uniform2754IncompleteD1Ledger.lean) assigns integer allowances by load in units of 10⁻⁸ µG. The first three are zero because the invoice serves loads four through 28. Lean checks that their sum is 50,759,109,631 units, or 507.59109631 µG. The theorem `ofCells` proves the 508.13 µG limit given explicit bounds on each weighted row and a check that the integer row allowances fit each load. The allowances specify targets. The sum check alone establishes no bound on a physical row.

[D1Cells](../src/Uniform2754IncompleteD1Cells.lean) supplies the 2,025 integer row targets for the 42 mixed and 12 scalar keys. The estimates use 150 selected populations across the 81 date and tier pairs. For intermediate loads the pilot scales the cell estimate by its largest moment ratio under the class interpolation bound. The targets round up with a 0.5% margin and a minimum of one unit. The remaining units are distributed proportionally by largest remainder. These estimates guide allocation only. Every cell still requires a proof against its integer target. The kernel checks the sum at each load. The date is j + 1 and the load is i + 1. The three entries for each date are in tier order. The other cells have target zero.

[D1Assembly](../src/Uniform2754IncompleteD1Assembly.lean) states the conditional theorem `Stem.D1.bound` for `totalCost gapRows ≤ 50813 / 100`. The generated root imports both this theorem and the scalar catalog. To apply the theorem, supply a family of rows D and the following fields of `Stem.D1.Inputs D`.

* `grid` fixes the terminal roots and repair price.
* `traces` gives a nonnegative cover of the stopped histories for every moment degree, a bound on its average and a comparison after scaling. `TraceBudget.stored` then supplies the stored moments.
* `lengths` chooses an admissible minimum age per length. An explicit forest needs a checked key or a proof of insufficient travel for each reachable count, the prescribed number of levels and the marker inequalities. An area row needs the residual check when applicable, a tilt and the scaled side inequalities for each required degree.
* `row` bounds each weighted row of D by its fixed target. The same D must supply all four fields. The theorem handles unserved cells, derives the physical comparison and sums the targets.

### Using the exact D1 formulas

[D1Residual](../src/Uniform2754IncompleteD1Residual.lean) applies the checked sweep heights to an arbitrary width via `spanBounds`. This supplies the residual comparison used by area rows, including widths other than powers of two.

[D1Exact](../src/Uniform2754IncompleteD1Exact.lean) defines a `Plan` with checked windows, forest or area choices, primary prices for reachable counts, allowed routes, tilts and positive prices and evaluation points. Its row uses the exact node bills in each marker chord. For area rows it sets the outside multiplier to one and uses the nonnegative part of the exact charge divided by the evaluation point raised to the marking degree. When the maximum travel permits a pair, `menuOffer` uses a checked scalar key and `mixedOffer` uses the flag and degree sums at two nonnegative thresholds. Each count can choose either price. Comparing scalar prices alone against an archive that also used mixed prices can underestimate the increase in cost.

[D1Direct](../src/Uniform2754IncompleteD1Direct.lean) takes the moment from the full stopped-history ledger. `exactPaid` gives the physical comparison for these rows. The theorem `Stem.D1.direct` needs a family of plans and `Within`, the 2,025 weighted row inequalities for that family. The exact formulas avoid separate certificate assumptions for moment and marker bounds. Evaluating or bounding those formulas is still necessary to prove `Within`.

[SideEnvelope](../src/Uniform2754IncompleteSideEnvelope.lean) allows each side of a paired scan to use its own upper bounds on transition costs. The proof uses nonnegativity of the continuation at each reachable endpoint to lower the transition costs without changing either table.

[SideMixedTable](../src/Uniform2754IncompleteSideMixedTable.lean) proves that one mixed table for a fixed length supplies a start choice at every smaller height and count cap, larger minimum age, and residual degree within its range. The right table uses the reflected paid bound while retaining the original edge flag. The table still requires certified flag and degree sums.

[SideVectorRead](../src/Uniform2754IncompleteSideVectorRead.lean) proves that a successful packed sweep pays for any list of distinct eligible endpoints, separately in every chosen digit. The proof identifies the exact stored price list in each active row, so the price operator can depend on other digits. It also checks the terminal seed.

[SideVectorBound](../src/Uniform2754IncompleteSideVectorBound.lean) transfers the digit bounds to both interval orientations. For each state, a nonnegative weighted sum of the digits bounds its continuation price. The proof of `Projection.table` requires the local transition comparison and terminal comparison for those weights.

[SideDegreeVector](../src/Uniform2754IncompleteSideDegreeVector.lean) proves two ways to project a packed sweep onto a continuation. Degree coefficients use a shift by one lane and a continuation that vanishes beyond the cutoff. Flag coefficients use disjoint union and shift by inserting a fresh edge flag. Each construction gives a state table from the lane guard checks, terminal seed and per-endpoint coefficient inequalities.

[SideGeometric](../src/Uniform2754IncompleteSideGeometric.lean) proves that adding the empty flag set to the terminal payoff covers both the balanced flag charge and the degree sum evaluated at the same positive price. The inequality holds for any finite set of degrees and the same threshold on both branches. It lets a single marked sweep handle both terms of a mixed offer.

[SideGeometricKey](../src/Uniform2754IncompleteSideGeometricKey.lean) constructs a start choice and bounds its primary mass by the certified single price times the row premium. This comparison holds for every moment vector. [SideSamples](../src/Uniform2754IncompleteSideSamples.lean) shows that the cumulative row at a checked segment boundary can also supply the continuation for a first interval.

[SideBoundary](../src/Uniform2754IncompleteSideBoundary.lean) allows a separate charge for intervals that start at zero. Every continuation after the first step has a positive lower endpoint, so the extra charge disappears from those continuations. At the root only the sum over boundary intervals remains.

[SideFlagDot](../src/Uniform2754IncompleteSideFlagDot.lean) proves the cross-lane convolution formula for 128-bit fields. Four fields separate adjacent positions, enough for all products even after summing over the complete grid.

Run `python3 -B tools/d1_mixed_generate.py OUT` to write the reduced numerical book. It emits 42 four-lane flag checks and seven scalar batches with their seven link modules, followed by `D1MixedRoot`. The root theorem `Uniform2754.SideEval.Wide.D1MixedRoot.checked` collects all 409 numerical checks and scalar bounds. The scalar batches contain twelve keys. Each flag check replays both sides, samples the first-interval source contribution at powers of two, checks root widths and evaluates the nine disjoint empty or balanced products. Its output is the numerator over 2^152. These checks establish the numerical recurrences. Connecting the flag computations to geometric offers and checking the combined row bills are separate obligations.

[SideMarkBoundary](../src/Uniform2754IncompleteSideMarkBoundary.lean) combines source prices with the interior flag table. [SideFlagShift](../src/Uniform2754IncompleteSideFlagShift.lean) proves that moving a mark to its new lane cannot spill into the next group of four. [SideFlagMix](../src/Uniform2754IncompleteSideFlagMix.lean) proves the packed shift, addition and upward rounding equal the componentwise operation under the width bounds.

[SideFlagCost](../src/Uniform2754IncompleteSideFlagCost.lean), [SideFlagLane](../src/Uniform2754IncompleteSideFlagLane.lean) and [SideFlagPay](../src/Uniform2754IncompleteSideFlagPay.lean) bound the four-lane operator and prove the integer price inequality at each eligible endpoint. [SideFlagFast](../src/Uniform2754IncompleteSideFlagFast.lean) identifies the optimized implementation with that operator. Pass `--link` to `tools/incomplete_mixed_batch.py` with the same module name, length, age, cap and price to generate the corresponding operator equality, sweep verification, intermediate snapshots and convolution identity. The link module imports the numerical replay.

[SideFlagPrice](../src/Uniform2754IncompleteSideFlagPrice.lean) compares the integer charges with the rational prices. [SideFlagIndex](../src/Uniform2754IncompleteSideFlagIndex.lean) and [SideFlagGeometry](../src/Uniform2754IncompleteSideFlagGeometry.lean) interpret every successful sweep as a four-state flag table in either orientation. [SideFlagSource](../src/Uniform2754IncompleteSideFlagSource.lean) checks price rounding and digit sums for first intervals. The generated link identifies the packed boundary output with this sum via the snapshot at each power of two.

[SideFlagEdge](../src/Uniform2754IncompleteSideFlagEdge.lean) identifies the initial source charge. [SideFlagRun](../src/Uniform2754IncompleteSideFlagRun.lean) packages a successful replay and its paired integer sum. [SideFlagRoot](../src/Uniform2754IncompleteSideFlagRoot.lean) bounds the initial price by the combined mark and source weights. The optional `--link` output of `tools/incomplete_mixed_batch.py` exposes both runs and their sum. [SideFlagJoin](../src/Uniform2754IncompleteSideFlagJoin.lean) proves that the paired payoff is the sum of nine products of replay digits divided by 2^152.

[SideFlagTable](../src/Uniform2754IncompleteSideFlagTable.lean) constructs a state table from a successful replay for either orientation. Its initial price is bounded by the sum of the plain and boundary terms for any nonnegative terminal payoff.

[SideFlagPair](../src/Uniform2754IncompleteSideFlagPair.lean) combines the reflected and forward tables at each admissible start. Its right table feeds the forward payoff, and the resulting price is bounded by the paired score.

[SideFlagKey](../src/Uniform2754IncompleteSideFlagKey.lean) sums all starts and constructs `Geometric.Key` with value `R.total T / 2^152` from two valid runs. Applying `Geometric.Key.offer` then gives a bound for every admissible moment vector.

Run `python3 -B tools/d1_mixed_generate.py --links OUT` after generating the numerical book. Compile the printed modules in order with the numerical modules available. The 42 mixed links each prove [Evidence](../src/Uniform2754IncompleteSideFlagEvidence.lean) for one output. `D1MixedStatement` lists the claims independently of the replay data, and `D1MixedEvidence.checked` combines their proofs.

[SideFlagOffer](../src/Uniform2754IncompleteSideFlagOffer.lean) converts each mixed evidence field to a valid primary choice. For every moment vector the mass is bounded by the normalized numerator times the premium at the quoted price.

[SideTariff](../src/Uniform2754IncompleteSideTariff.lean) puts scalar and mixed replays in one format. At a smaller height or count cap and a greater minimum age, the same numerator and price still bound the primary mass.

[D1ShortForest](../src/Uniform2754IncompleteD1ShortForest.lean) proves that an interval replay with at least two moves and at most the length in moves contributes zero when the allowed gap is at most 5/16 of a step. Coarse intervals end at a half step, and two finer moves leave more than one allowed gap uncovered.

[D1ShortMarker](../src/Uniform2754IncompleteD1ShortMarker.lean) specializes the short replay bound to every marker node at lengths up to eight for dates one through 28 and loads four through 28.

[D1ShortChord](../src/Uniform2754IncompleteD1ShortChord.lean) proves that grid rounding and chord interpolation preserve a zero marker.

[D1Count](../src/Uniform2754IncompleteD1Count.lean) uses a certified tariff for counts above the length. Smaller counts still have a valid primary choice. Their zero bill requires a proof that the corresponding marker sum vanishes.

[D1Bill](../src/Uniform2754IncompleteD1Bill.lean) turns count charges into a plan. Its per-length bound uses the selected replay bill times the marker sum for forest lengths. For low counts, `markerZero` proves the sum vanishes at every level. Other lengths use the area term.

[D1Stored](../src/Uniform2754IncompleteD1Stored.lean) packs a ledger's moments into nonnegative rationals before applying the stopped-history identity. This keeps the conversion proof independent of the size of the concrete ledger.

[D1PaidBill](../src/Uniform2754IncompleteD1PaidBill.lean) proves `paidBills` by summing the per-length comparisons with exact stopped moments and applying both load factors. It still requires a family of bills and the weighted comparison for every served cell.

The reduced price book uses `Uniform2754IncompleteD1Catalog`, not the older
`D1Catalog` from `tools/d1_generate.sh`. It lists 42 mixed prices and 24 scalar
prices from 12 lanes. Its `coverage` theorem checks that lengths one through six
have an age-zero price with count cap 28. This does not prove the prices.

To check just the reduced book, start at the root of a disposable checkout with
the [pinned Mathlib cache](../README.md#building) available. The first command
redirects the catalog from standard output. Skip it if `tools/d1_generate_all.sh src`
already wrote the catalog. The remaining generators write into the directory
given on the command line; keep their outputs out of Git.

```sh
python3 -B tools/d1_tariffs.py > src/Uniform2754IncompleteD1Catalog.lean
python3 -B tools/d1_mixed_generate.py src
python3 -B tools/d1_mixed_generate.py --links src
python3 -B tools/d1_tariffs.py --proof src
lake env python3 -B tools/build.py --check-imports D1PriceProof
lake env python3 -B tools/build.py D1PriceProof
```

Only the catalog is needed from the 57 files in [d1_generated.sha256](d1_generated.sha256).
The numerical book also emits `D1MixedRoot`, but `D1PriceProof` uses the individual
checks through `D1MixedEvidence` and the seven scalar links instead. The last
command checks `Uniform2754.D1.checkedPrices : Checked prices`, the proposition
called [`hasPrices`](../src/Uniform2754IncompleteD1Select.lean). It does not check
the per-cell hypotheses of [`checkedInvoice`](../src/Uniform2754IncompleteD1CellCheck.lean).

[D1Pick](../src/Uniform2754IncompleteD1Pick.lean) constructs a cheapest eligible primary charge from the checked catalog at lengths one through six. A proposed upper bound may use any eligible price in the catalog.

[D1Select](../src/Uniform2754IncompleteD1Select.lean) constructs a charge from the checked catalog or uses the zero-marker case. It allows counts up to the length at seven and eight, where the catalog needs no prices.

[D1Schedule](../src/Uniform2754IncompleteD1Schedule.lean) fills a bill using certified window counts, admissible routes, a normalized tilt and a primary charge for each reachable count. A schedule supplies numerical parameters and route indices.

[D1Invoice](../src/Uniform2754IncompleteD1Invoice.lean) reduces the total to `Covered` for each served cell and `hasPrices` for the catalog. Each cell may use a different schedule. The comparisons with the 2,025 integer targets are still required.

[D1EmptyCases](../src/Uniform2754IncompleteD1EmptyCases.lean) checks the travel test for nine cells. [D1Empty](../src/Uniform2754IncompleteD1Empty.lean) proves `Covered` for each of them given the catalog, since no contributing length reaches the endpoint.

[D1BillPrice](../src/Uniform2754IncompleteD1BillPrice.lean) bounds a selected count price by the cost of any eligible catalog entry at a dominating moment vector. It also proves that unreachable and low-count entries cost zero.

[D1Packed](../src/Uniform2754IncompleteD1Packed.lean) computes the outer forest sum on packed natural numbers. It updates the five running premiums at each count using upward division. The loop needs separately verified upper moments and marker inputs.

[D1Premium](../src/Uniform2754IncompleteD1Premium.lean) proves that one step of the integer recurrence preserves an upper bound on every remaining moment divided by the corresponding price power. Its comparison to `premium` works with any positive scale.

[D1Outer](../src/Uniform2754IncompleteD1Outer.lean) proves the aggregate comparison for the packed forest loop. `Inputs` records the moment and term inequalities in descending count order. The proof applies uniformly to all positive loads.

[D1ByCount](../src/Uniform2754IncompleteD1ByCount.lean) reorders the forest sum by count, starting at two, and separates the area total.

[D1CellBudget](../src/Uniform2754IncompleteD1CellBudget.lean) combines the forest and area charges at a common scale of 2^444. The bound uses 192 bits for weighted moments, 156 for catalog quotes and 96 for marker bounds.

[D1CellCheck](../src/Uniform2754IncompleteD1CellCheck.lean) applies the weighted integer check to each served cell outside the nine zero cases. `checkedInvoice` requires catalog evidence and one `CellCheck` per remaining row, including its moment, marker and area bounds.

[D1Coarse](../src/Uniform2754IncompleteD1Coarse.lean) proves a replay identity for adjacent heights. Removing paths that use the finest generation leaves exactly the coarser replay with the gap and previous endpoint divided by two.

[D1Telescope](../src/Uniform2754IncompleteD1Telescope.lean) shows that the sum of node bills up to a given height equals one replay at that height for every positive count.

[D1RootSlack](../src/Uniform2754IncompleteD1RootSlack.lean) and [D1TrimChord](../src/Uniform2754IncompleteD1TrimChord.lean) bound the sum of rounded chords by the chord of the sums after scaling the former by $1-2^{-64}$. Each input must be zero or at least one.

[D1LargeReplay](../src/Uniform2754IncompleteD1LargeReplay.lean) checks the size condition for every replay. [D1GroupedNodes](../src/Uniform2754IncompleteD1GroupedNodes.lean) and [D1GroupedMarker](../src/Uniform2754IncompleteD1GroupedMarker.lean) combine lower levels sharing one route and retain a separate route for the finest level.

[D1Sweep](../src/Uniform2754IncompleteD1Sweep.lean) proves that positive left endpoints uniquely determine their arcs. Advancing the lower threshold by one removes at most one contribution from the replay.

[D1SweepBound](../src/Uniform2754IncompleteD1SweepBound.lean) bounds a replay by a decreasing sequence of cumulative charges. Each feasible move must fit the drop at its left endpoint.

[D1Midpoint](../src/Uniform2754IncompleteD1Midpoint.lean) bounds exponent 7 using exponents 6 and 8. A factor of $(1-2^{-64})^r$ on the exponent-7 replay absorbs grid rounding for the $r$ marks.

[D1Lane](../src/Uniform2754IncompleteD1Lane.lean) verifies digitwise addition and multiplication by a scalar when each resulting digit fits. The shifted update adds a multiple of the previous coefficient.

[D1FeeWord](../src/Uniform2754IncompleteD1FeeWord.lean) represents repeated fee updates by multiplication with powers of $1+r2^w$. The digit of degree $d$ recovers the ordered charge after multiplication by $d!$. [D1LaneSum](../src/Uniform2754IncompleteD1LaneSum.lean) checks that a weighted sum preserves those digits when the result fits.

[D1ProfileWord](../src/Uniform2754IncompleteD1ProfileWord.lean) represents a four-tier fee profile by a product of four powers. For at most 28 labels, each coefficient is bounded by $9^{28}<2^{89}$.

[D1ProfileSum](../src/Uniform2754IncompleteD1ProfileSum.lean) verifies a weighted sum of packed profiles using one bound on total weight. [D1ProfileRows](../src/Uniform2754IncompleteD1ProfileRows.lean) expresses the stored moment as a sum over stopped histories with the degree scaling factored out.

[D1Fresh](../src/Uniform2754IncompleteD1Fresh.lean) factors the initial binomial weight into a population factor and a coefficient independent of population size. It tracks fresh draws and the change of count at a reset.

[D1HistoryBound](../src/Uniform2754IncompleteD1HistoryBound.lean) bounds a stopped moment by one packed coefficient given a partition of histories, bounds on each group’s mass, and a dominating profile for every history in that group.

[D1Transfer](../src/Uniform2754IncompleteD1Transfer.lean) proves that reweighting by the ratio of available ordered draws commutes with fresh draws and restores the population factor after a reset.

[D1TraceAmount](../src/Uniform2754IncompleteD1TraceAmount.lean) bounds each stored moment directly by the selected trace sum and its degree scaling. It uses the date injection before averaging over tickets.

[D1RouteProfile](../src/Uniform2754IncompleteD1RouteProfile.lean) factors each selected trace price into a nonnegative route weight and a fee profile. The route weight uses the rank calendar and vanishes for illegal traces.

[D1RouteSum](../src/Uniform2754IncompleteD1RouteSum.lean) writes the two route averages and the trace sum as a single sum over triples. Each mass includes the two averaging denominators.

[D1ReleaseFee](../src/Uniform2754IncompleteD1ReleaseFee.lean) moves the product of release fees into the trace weight. Each fee is at least one, so charging all labels covers every selected subset.

[D1RouteBound](../src/Uniform2754IncompleteD1RouteBound.lean) uses a shared table of route groups to bound all degrees of a row. The group charges may include release fees. Each entry requires both a mass bound and a comparison with the decoded fees.

[D1Rebate](../src/Uniform2754IncompleteD1Rebate.lean) bounds the decoded cost using the actual prior fees of unreimbursed releases. For a rebate set contained in the recent window the remaining profile has rates 1, 2 and 8 determined by the recent and rebate counts.

[D1CaseFee](../src/Uniform2754IncompleteD1CaseFee.lean) constructs the shared route table from the recent and rebate counts and one mass inequality per group. The degree comparisons follow from the decoded release bound.

[D1RebateSlots](../src/Uniform2754IncompleteD1RebateSlots.lean) maps each discounted extra release date to a distinct final flag in positions 1 through 3. This bounds the number of rebates by the high count even for the shortest rows.

[D1PadRebate](../src/Uniform2754IncompleteD1PadRebate.lean) allows the numerical high count to exceed the number of discounted labels, up to the recent count. Adding labels to the rebate set only decreases the fee product, so the original charge still suffices.

[D1DiscountDates](../src/Uniform2754IncompleteD1DiscountDates.lean) assigns each discounted extra date a distinct recent label with that final observation date and absolute offset at least two. The flag count then bounds every degree for that trace.

[D1TraceState](../src/Uniform2754IncompleteD1TraceState.lean) computes the active count, inventory and flags by following the physical move of a legal trace. This projection needs no rank masks.

[D1FinalCount](../src/Uniform2754IncompleteD1FinalCount.lean) proves that the final count equals the number of recent labels. Every active label has a final observation, and no pending pair can survive past the last date.

[D1TraceFees](../src/Uniform2754IncompleteD1TraceFees.lean) minimizes the remaining release charge over rebate sets of the size indicated by the final flags. The minimum covers every degree and is bounded by the actual discounted charge.

[D1GroupIndex](../src/Uniform2754IncompleteD1GroupIndex.lean) groups the minimized charges by recent count and high-rate count. One upper bound per class suffices for every stored moment degree.

[D1ExactLayer](../src/Uniform2754IncompleteD1ExactLayer.lean) proves the prefix induction with an exact terminal class. The same integer forward layers can price every pair of counts without charging a state to several classes.

[D1ChosenRebate](../src/Uniform2754IncompleteD1ChosenRebate.lean) allows the transition to choose a particular eligible label, such as the outer lane of a pending pair. Its final observation recovers the discount date, so those choices fit the final flags.

[D1Tariff](../src/Uniform2754IncompleteD1Tariff.lean) recovers each class mass as a ticket average by cancelling the two raw route cardinalities. The tariff is nonnegative and ignores the unused rank vectors.

[D1Terminal](../src/Uniform2754IncompleteD1Terminal.lean) shows that a positive ticket charge forces a legal trace in the specified class. At its terminal state the accrued rank cost and remaining release fees cover the charge.

[D1StoredFee](../src/Uniform2754IncompleteD1StoredFee.lean) compares the product of terminal release charges with the fees held by the lanes. An inactive lane must retain its prior fee unless it received a rebate.

[D1Carry](../src/Uniform2754IncompleteD1Carry.lean) proves that untouched lanes keep their fee guarantees, while a chosen late release can carry a unit fee. The proof recovers its offset from the ticket site.

[D1Funding](../src/Uniform2754IncompleteD1Funding.lean) initializes the rank, count, flag and fee invariants from the exact set of matching owners. Every lane starts with a unit fee and the rebate record starts empty.

[D1FundedBound](../src/Uniform2754IncompleteD1FundedBound.lean) proves the initial and terminal obligations for supported frames. The terminal proof combines the selected rebate set, retained lane fees, rank cost and exact class payout.

[D1PairBudget](../src/Uniform2754IncompleteD1PairBudget.lean) conditions on the three turns for a pending pair. All histories are covered and the eight weighted branches sum to the three mode prices for any continuation.

[D1Advance](../src/Uniform2754IncompleteD1Advance.lean) advances the funded frame along a legal physical move. It carries the inactive lane guarantees and updates rank masks, count and rebate flags given the local release and budget conditions.

[D1ModeCost](../src/Uniform2754IncompleteD1ModeCost.lean) separates the mode weight from the continuation after thinning. Averaging the pending pair charges recovers that continuation, and the case without a pending pair uses mode zero.

[D1TurnCost](../src/Uniform2754IncompleteD1TurnCost.lean) fixes an active survivor subset and exposes the parent and pending turns. For either pending status the weighted continuations sum to the exact cost for that subset.

[D1TurnList](../src/Uniform2754IncompleteD1TurnList.lean) lists the two or eight possible turn branches for a fixed survivor subset. [D1TurnPrice](../src/Uniform2754IncompleteD1TurnPrice.lean) proves their costs sum to the remaining continuation.

[D1TurnSum](../src/Uniform2754IncompleteD1TurnSum.lean) sums the explicit turn branches over every survivor subset. The result is the original frame weight times the one-step continuation, including marked and unmarked lanes.

[D1TurnHit](../src/Uniform2754IncompleteD1TurnHit.lean) selects the branch determined by the actual ticket turns. It proves membership, history coverage, the survivor set and the mode of a pending pair.

[D1TurnCover](../src/Uniform2754IncompleteD1TurnCover.lean) combines local lists of action children into a single prefix cover. Each realized turn needs one covering child and each turn branch has its own budget.

[D1IdleCost](../src/Uniform2754IncompleteD1IdleCost.lean) separates the normalized idle contribution from the two kinds of activation. The idle term retains the rank multiplier and the target continuation.

[D1IdleMove](../src/Uniform2754IncompleteD1IdleMove.lean) shows that legal idle steps satisfy the recurrence guard and select the same test and move, including the compulsory final check.

[D1ActionPrice](../src/Uniform2754IncompleteD1ActionPrice.lean) cancels the common mode factor and the fixed-point denominators in direct and paired moves. The remaining coefficients are the near and far rates for each test, or the product of the two pair rates.

[D1Activation](../src/Uniform2754IncompleteD1Activation.lean) separates direct and paired activation costs for each choice of lane pools. It applies the age tests and removes the first label from the second pool when both are the same.

[D1PoolPrice](../src/Uniform2754IncompleteD1PoolPrice.lean) bounds the sum of point prices over candidate labels and the product sum over ordered pairs of distinct labels. It removes exactly one second slot when the two pools coincide.

[D1ActionSums](../src/Uniform2754IncompleteD1ActionSums.lean) sums the individual direct and pair charges over eligible labels and bounds both sums by the corresponding activation terms.

[D1PinCost](../src/Uniform2754IncompleteD1PinCost.lean) bounds the probabilities of direct and paired helper conditions by their point rates and retained fees. The same conditions imply the required age tests.

[D1Convex](../src/Uniform2754IncompleteD1Convex.lean) proves that falling factorials of the population remaining after a reset have increasing first differences. A secant between two populations bounds every intermediate value.

[D1Anchors](../src/Uniform2754IncompleteD1Anchors.lean) proves that nonnegative sums of the reset factors inherit monotonicity and increasing first differences. It bounds a class mass from two anchor prices or a single upper price after restoring the population factor.

[D1Population](../src/Uniform2754IncompleteD1Population.lean) factors each history term into a final population factor and an ordered draw count for lanes released at reset. The resulting finite sum admits both the interpolated and upper-only bounds.

[D1AnchorPlan](../src/Uniform2754IncompleteD1AnchorPlan.lean) lists 150 population anchors for 81 date and width pairs. The bracket selection supplies an upper anchor for every load through 28 and a lower anchor when available.

[D1SelectedPrice](../src/Uniform2754IncompleteD1SelectedPrice.lean) converts upper prices on the selected populations into a price for each load. It uses the upper population alone when the lower anchor is absent or the requested count is too large for it.

[D1AnchorMoment](../src/Uniform2754IncompleteD1AnchorMoment.lean) supplies the grouped moment bound from class envelopes with certified prices only at the selected loads. The prefix argument must show coverage and the shape of each normalized class coefficient.

[D1PinWeight](../src/Uniform2754IncompleteD1PinWeight.lean) lifts the ticket probability bounds to the full product history, replacing either one lane or two distinct lanes.

[D1Products](../src/Uniform2754IncompleteD1Products.lean) proves that products of nonnegative increasing convex coefficients have the same properties. [D1Factors](../src/Uniform2754IncompleteD1Factors.lean) uses this to carry the population factor through ordered draws, a reset, scaling and sums of continuations. The coefficient has the required shape on all natural numbers. Its equality with the continuation is needed only for loads through 28, where the reset for dates through 27 uses group 7. The theorem `anchorLoad` in [D1AnchorPlan](../src/Uniform2754IncompleteD1AnchorPlan.lean) checks that every selected load lies in this range.

[D1LaneRates](../src/Uniform2754IncompleteD1LaneRates.lean) separates the number of available lanes from the rate per lane before and after the reset. [D1DirectFactors](../src/Uniform2754IncompleteD1DirectFactors.lean) factors direct moves. [D1RootFactors](../src/Uniform2754IncompleteD1RootFactors.lean) extends the binomial sum to a common upper limit using zero terms, so the root inherits a single increasing coefficient that is convex from the terminal count onward.

[D1DoubleFactors](../src/Uniform2754IncompleteD1DoubleFactors.lean) handles the two draws of a paired move, including the case where the second draw has no available slot. [D1ActivationFactors](../src/Uniform2754IncompleteD1ActivationFactors.lean) and [D1ModeFactors](../src/Uniform2754IncompleteD1ModeFactors.lean) combine the actions and thinning choices. [D1StepFactors](../src/Uniform2754IncompleteD1StepFactors.lean) proves that a whole step preserves the factorization for loads through 28 and dates through 27 when the reset count and group satisfy their invariants.

[D1FamilyFold](../src/Uniform2754IncompleteD1FamilyFold.lean) sets the continuation to zero on states that violate the reset invariants. This preserves the class factorization and gives an upper bound by the unrestricted rational recurrence. [D1FamilyCover](../src/Uniform2754IncompleteD1FamilyCover.lean) bounds the ticket average by the restricted recurrence when the invariants hold for every positive completion. [D1RootBound](../src/Uniform2754IncompleteD1RootBound.lean) shows that the resulting coefficient can be checked against the unrestricted recurrence at selected populations.

[D1Envelope](../src/Uniform2754IncompleteD1Envelope.lean) combines the physical cover for each relevant population with selected upper bounds for the unrestricted recurrence. The resulting `ClassEnvelope` supplies the hypotheses for `anchorMoments`.

[D1FeeUpdate](../src/Uniform2754IncompleteD1FeeUpdate.lean) separates the stored fees of the lanes used on a turn from the other lane fees. The resulting product identity pays for the new funding record and cancels the old fees in the transition allowance.

[D1BranchRebate](../src/Uniform2754IncompleteD1BranchRebate.lean) proves that the rebate test after reset agrees with the trace calculation and that entering a recipient at the current date preserves all previous recipients.

[D1ExposedRoot](../src/Uniform2754IncompleteD1ExposedRoot.lean) constructs the initial exposure and identifies the move mode for a waiting pair. [D1FixedLane](../src/Uniform2754IncompleteD1FixedLane.lean) tracks agreement on the lane site after a prescribed turn. [D1WaitingSet](../src/Uniform2754IncompleteD1WaitingSet.lean) identifies the waiting set and proves that the turn fixes the sites of busy lanes while leaving all other lane conditions unchanged.

[D1PhysicalCover](../src/Uniform2754IncompleteD1PhysicalCover.lean) derives the frame proof and its reset conditions from a funded cover. Positive completions ensure the busy lanes are counted, and each transition preserves the group condition after reset.

[D1LiveFrame](../src/Uniform2754IncompleteD1LiveFrame.lean) records the funding, exposed lane conditions and shared observation dates for all positive completions of a frame. Every initial owner and lane subset gives such a frame.

[D1ChildCover](../src/Uniform2754IncompleteD1ChildCover.lean) combines lists of child frames and adds their budgets. [D1LaneCover](../src/Uniform2754IncompleteD1LaneCover.lean) sums those budgets over candidate lanes and ordered pairs, with empty covers for unavailable moves.

[D1MoveCover](../src/Uniform2754IncompleteD1MoveCover.lean) combines the available activation choices. [D1BranchCover](../src/Uniform2754IncompleteD1BranchCover.lean) adds the idle action and combines turn cases under the one-step budget.

[D1PhysicalAssembly](../src/Uniform2754IncompleteD1PhysicalAssembly.lean) reduces the physical input to one cover per turn from a live frame. Together with the bounds at selected populations, these covers imply `ClassEnvelope`.

[D1EmptyTurn](../src/Uniform2754IncompleteD1EmptyTurn.lean) discharges turns without a positive completion. [D1PhysicalMoves](../src/Uniform2754IncompleteD1PhysicalMoves.lean) identifies the direct and paired moves of the physical trace. [D1DirectCover](../src/Uniform2754IncompleteD1DirectCover.lean) combines the four direct outcomes and accounts for the discount on departure.

[D1SharedSite](../src/Uniform2754IncompleteD1SharedSite.lean) uses the common owner and earlier turns to show that every parent ticket in a turn case gives the same target sites for both kinds of activation.

[D1TurnFacts](../src/Uniform2754IncompleteD1TurnFacts.lean) identifies the pending status, surviving lanes, mode and mask split for a realized turn. The marked and unmarked survivors account for the whole surviving set.

[D1ChoiceCover](../src/Uniform2754IncompleteD1ChoiceCover.lean) reduces the turn budget to child covers for idle, direct and paired moves. Eligibility records the date, survivor count, minimum age and lane exclusions for each choice.

[D1Available](../src/Uniform2754IncompleteD1Available.lean) proves that a legal trace with the recorded dormant conditions has an eligible move. The direct and paired site constraints imply the age tests, and the paired lanes are distinct.

[D1ChoiceData](../src/Uniform2754IncompleteD1ChoiceData.lean) factors the turn budget into the current weight and the cost for the observed mode. [D1LiveChoice](../src/Uniform2754IncompleteD1LiveChoice.lean) applies the eligibility proof to every positive completion of a live frame.

[D1LeafCases](../src/Uniform2754IncompleteD1LeafCases.lean) combines the three types of child cover for one turn. [D1LeafAssembly](../src/Uniform2754IncompleteD1LeafAssembly.lean) shows that only turn cases with a positive completion need those covers. The live frame supplies the lane inventory, final-date constraint and eligibility proof.

[D1TraceJoin](../src/Uniform2754IncompleteD1TraceJoin.lean) shows that a common choice and parent turn determine the next trace entry. [D1RecoverTurn](../src/Uniform2754IncompleteD1RecoverTurn.lean) recovers the original turn from its lane conditions. [D1CaseJoin](../src/Uniform2754IncompleteD1CaseJoin.lean) proves the forward and reverse implications for the unpinned part of a child frame.

[D1PinnedChoice](../src/Uniform2754IncompleteD1PinnedChoice.lean) pins the selected lanes to the sites required by a direct or paired move. [D1RecoverChoice](../src/Uniform2754IncompleteD1RecoverChoice.lean) recovers the move from the next trace entry and the pins. [D1ChildMatch](../src/Uniform2754IncompleteD1ChildMatch.lean) combines these facts with the parent turn to identify exactly which positive completions the child frame covers.

[D1LeafPrice](../src/Uniform2754IncompleteD1LeafPrice.lean) charges the selected sites against the available lane fees and point rates. [D1ChildAllowance](../src/Uniform2754IncompleteD1ChildAllowance.lean) defines the child factor and proves its weighted allowance fits the price of its move.

[D1SingleChild](../src/Uniform2754IncompleteD1SingleChild.lean) uses one child for a move with a positive completion and no children otherwise. [D1MoveFor](../src/Uniform2754IncompleteD1MoveFor.lean) reconstructs the physical move from the common frame data and the choice.

[D1LeafBound](../src/Uniform2754IncompleteD1LeafBound.lean) matches the charge of each constructed child to the direct, paired or idle budget. [D1LiveLeaf](../src/Uniform2754IncompleteD1LiveLeaf.lean) reduces `physicalLeaves` to preserving `LiveFrame` on the explicit successor of each realized move.

[D1FixedChild](../src/Uniform2754IncompleteD1FixedChild.lean) identifies the lanes involved in the move and fixes their next sites. [D1ObservedStep](../src/Uniform2754IncompleteD1ObservedStep.lean) proves agreement on the touched lanes and the new active set.

[D1SharedHelpers](../src/Uniform2754IncompleteD1SharedHelpers.lean) proves agreement on the pending pair and the helper set used to update rank masks. [D1NextView](../src/Uniform2754IncompleteD1NextView.lean) combines these equalities with the common active set and observation dates.

[D1MakeView](../src/Uniform2754IncompleteD1MakeView.lean) constructs the exposure from the rank and count invariants. [D1LiveAgreement](../src/Uniform2754IncompleteD1LiveAgreement.lean) proves that every positive completion of a successor recovers the same choice and agrees on the data for its next frame.

[D1Promote](../src/Uniform2754IncompleteD1Promote.lean) promotes a funded successor to a live frame. [D1RealizedMove](../src/Uniform2754IncompleteD1RealizedMove.lean) checks the same physical move on the tickets used by the rank invariant. [D1FeeCap](../src/Uniform2754IncompleteD1FeeCap.lean) allows replacement to discard surplus fees. [D1FundStep](../src/Uniform2754IncompleteD1FundStep.lean) and [D1FundSuccessor](../src/Uniform2754IncompleteD1FundSuccessor.lean) use the fee bound, the unchanged lanes and the release conditions to advance funding for every positive completion.

[D1TurnFees](../src/Uniform2754IncompleteD1TurnFees.lean) and [D1ChoiceFees](../src/Uniform2754IncompleteD1ChoiceFees.lean) update the fees of active, waiting and newly selected lanes. [D1FeeBalance](../src/Uniform2754IncompleteD1FeeBalance.lean) bounds their product and proves all other fees unchanged. [D1FeePos](../src/Uniform2754IncompleteD1FeePos.lean) proves positivity. [D1WaitingGap](../src/Uniform2754IncompleteD1WaitingGap.lean) identifies the two waiting offsets and the unit fee of an active departure.

[D1PaidOffset](../src/Uniform2754IncompleteD1PaidOffset.lean) and [D1BusyGap](../src/Uniform2754IncompleteD1BusyGap.lean) identify the fee or selected rebate for each physical offset. [D1ReleaseGap](../src/Uniform2754IncompleteD1ReleaseGap.lean) combines the cases for a touched lane that is free at the next date.

[D1StoredNext](../src/Uniform2754IncompleteD1StoredNext.lean) verifies stored lane payments after release. [D1Physical](../src/Uniform2754IncompleteD1Physical.lean) constructs the child frames and covers every turn for dates through 27. [D1Anchored](../src/Uniform2754IncompleteD1Anchored.lean) uses that cover to bound the packed moments given selected anchor charges, rounding and digit capacity.

[D1PackedParts](../src/Uniform2754IncompleteD1PackedParts.lean) separates the 352-bit moment fields from the packed count terms. [D1SixLengths](../src/Uniform2754IncompleteD1SixLengths.lean) proves that only lengths one through six can contribute to the forest sum. [D1TermWalk](../src/Uniform2754IncompleteD1TermWalk.lean) scans them in descending order, skips zero charges and combines 156-bit scaled quotes with 96-bit scaled markers. The profile sum uses `weightedLaneSum` so that the side-plane and profile proofs can be imported together.

[D1ThreeNodes](../src/Uniform2754IncompleteD1ThreeNodes.lean) bounds the chord using replay estimates at exponents 4, 6 and 8 and a squared comparison for the midpoint. [D1MarkerCap](../src/Uniform2754IncompleteD1MarkerCap.lean) combines the grouped lower levels and the exact last level into one scaled marker bound.

[D1MomentFields](../src/Uniform2754IncompleteD1MomentFields.lean) verifies all scaled degrees against the reverse-order moment word, including degrees zero and one for the area premium. [D1AreaFields](../src/Uniform2754IncompleteD1AreaFields.lean) splits the area charge into a premium cap and a scaled dot product at each length. [D1AnchoredCell](../src/Uniform2754IncompleteD1AnchoredCell.lean) constructs a `CellCheck` from the anchor-backed moment fields, the term rows, the area bound and the final integer inequality.

[D1SweepTable](../src/Uniform2754IncompleteD1SweepTable.lean) bounds the forest replay from local inequalities at live endpoints. [D1SweepWord](../src/Uniform2754IncompleteD1SweepWord.lean) encodes count and degree together and proves that each packed update covers a marked transition. [D1SweepCut](../src/Uniform2754IncompleteD1SweepCut.lean) justifies truncation above the last count and [D1SweepRoom](../src/Uniform2754IncompleteD1SweepRoom.lean) reduces the capacity conditions to bitmask checks. [D1WordTable](../src/Uniform2754IncompleteD1WordTable.lean) turns those updates into the local inequalities.

[D1SweepIndex](../src/Uniform2754IncompleteD1SweepIndex.lean) defines the reachable range of a sweep line and the lookup for a positive endpoint. [D1SweepLine](../src/Uniform2754IncompleteD1SweepLine.lean) turns a line of checked updates into a packed table. [D1SweepLocate](../src/Uniform2754IncompleteD1SweepLocate.lean) reconstructs the slot from its endpoint by stripping factors of two and handles clipping at the right boundary.

[D1AnchorForward](../src/Uniform2754IncompleteD1AnchorForward.lean) uses `Frame.coarseValue_push` and the sparse form of `Frame.envelope_step` to bound `anchorCost` from a checked forward pass. Each final group pays its mass once for each class it contains. [D1ForwardBook](../src/Uniform2754IncompleteD1ForwardBook.lean) supplies a `ClassEnvelope` from one such pass per selected population and bounds every intermediate load by interpolation.

[D1ZeroMoves](../src/Uniform2754IncompleteD1ZeroMoves.lean) lets zero-weight transitions omit the successor state from the destination list. [D1IncomingUnits](../src/Uniform2754IncompleteD1IncomingUnits.lean) bounds initial and outgoing rational weights by integer ceilings. [D1IntegerForward](../src/Uniform2754IncompleteD1IntegerForward.lean) checks the incoming sums in units of 2⁻²⁵⁶. [D1IntegerBook](../src/Uniform2754IncompleteD1IntegerBook.lean) supplies the selected anchor bounds for the moment word.

[D1RankOrder](../src/Uniform2754IncompleteD1RankOrder.lean) proves that sorting the masks preserves the rank price and that dates from 8 through 31 can reuse a single alphabet. [D1RankColumn](../src/Uniform2754IncompleteD1RankColumn.lean) extracts one digit from every alphabet word in parallel.

[D1Taylor](../src/Uniform2754IncompleteD1Taylor.lean) and [D1TaylorProduct](../src/Uniform2754IncompleteD1TaylorProduct.lean) multiply factorial-weighted anonymous counts by a reversed factorial kernel. Field `q+j` equals `q! j!` times the binomial sum for `j` survivors. [D1TaylorStrict](../src/Uniform2754IncompleteD1TaylorStrict.lean) omits the all-survive term directly. [D1TaylorRows](../src/Uniform2754IncompleteD1TaylorRows.lean) packs separate count rows at stride `2q+1` and proves both extraction identities under an explicit size bound.

[D1Pascal](../src/Uniform2754IncompleteD1Pascal.lean) counts marked and anonymous survivors together. [D1SplitClass](../src/Uniform2754IncompleteD1SplitClass.lean) and [D1CloseReward](../src/Uniform2754IncompleteD1CloseReward.lean) show that at block closure the combined mask list determines each reward unless all centers survive, when the split is unique. [D1CloseStep](../src/Uniform2754IncompleteD1CloseStep.lean) therefore replaces the split enumeration by one binomial sum. [D1ThinDot](../src/Uniform2754IncompleteD1ThinDot.lean) and [D1ThinStrictDot](../src/Uniform2754IncompleteD1ThinStrictDot.lean) evaluate weighted sums of the full and strict transforms against rational continuation values.

[D1SurvivorShift](../src/Uniform2754IncompleteD1SurvivorShift.lean) shifts a strict survivor count to the destination center count. [D1StrictChannel](../src/Uniform2754IncompleteD1StrictChannel.lean) and [D1CloseChannels](../src/Uniform2754IncompleteD1CloseChannels.lean) collect the incoming weights before applying the strict binomial transform. [D1StrictMoves](../src/Uniform2754IncompleteD1StrictMoves.lean) bounds each shift, and [D1CloseNumerator](../src/Uniform2754IncompleteD1CloseNumerator.lean) gives exact integer numerators over 2¹²⁸. [D1CloseProduct](../src/Uniform2754IncompleteD1CloseProduct.lean) proves the resulting formula for the actual closing step, keeping all-survive contributions separate.

[D1MassPass](../src/Uniform2754IncompleteD1MassPass.lean) bounds the root cost by the final payout after a sequence of nonnegative forward transfers. Each transfer can combine all incoming contributions before rounding.

[D1RankBelow](../src/Uniform2754IncompleteD1RankBelow.lean) proves that the packed four-column comparison counts the same words as `below`. [D1RankTable](../src/Uniform2754IncompleteD1RankTable.lean) verifies every 12-bit field by splitting the table recursively. The three RankData modules certify 31,280 entries in all. Run `python3 tools/d1_rank_columns.py` to compare the generated tables to the checked-in modules, or add `--write` to regenerate them.

[D1RankFast](../src/Uniform2754IncompleteD1RankFast.lean) substitutes the certified counts into the inclusion-exclusion sum. [D1RankPrice](../src/Uniform2754IncompleteD1RankPrice.lean) proves that sorting the masks and reducing dates 8 through 31 to their position in the first middle block preserves the price.

[D1RankPacked](../src/Uniform2754IncompleteD1RankPacked.lean) factors out masks that impose no restriction, sorts the remaining masks and sums their products over 192-bit rows. [D1RankRows](../src/Uniform2754IncompleteD1RankRows.lean) justifies bisecting the literal to read rows in a balanced tree.

[D1RankExpand](../src/Uniform2754IncompleteD1RankExpand.lean) proves that summing with run multiplicities agrees with summing the expanded table. `D1RankRunData` verifies expansion for all three alphabets, reducing 1,955 rows to 689 runs. Run `python3 tools/d1_rank_runs.py --write` to regenerate the run data.

[D1RankCache](../src/Uniform2754IncompleteD1RankCache.lean) checks every field in a packed search table. The lookup computes the original function on misses, so correctness is independent of the pattern generator. [D1RankCachedCount](../src/Uniform2754IncompleteD1RankCachedCount.lean) uses 1,348 checked products to compute the inclusion-exclusion sum. Regenerate the tables with `python3 tools/d1_rank_cache.py --write`.

[D1SplitShift](../src/Uniform2754IncompleteD1SplitShift.lean) separates the selected active lanes from the anonymous survivors. [D1SplitChannels](../src/Uniform2754IncompleteD1SplitChannels.lean) sums the strict binomial transfer for each selection and keeps the term where all anonymous lanes survive separate.

[D1MoveCap](../src/Uniform2754IncompleteD1MoveCap.lean) bounds the shift for every move by the center count plus 98. [D1MoveUnits](../src/Uniform2754IncompleteD1MoveUnits.lean) expresses amounts in units of 2⁻¹⁷⁶ and gives the exact diagonal contribution when every lane survives.

[D1RankKeySum](../src/Uniform2754IncompleteD1RankKeySum.lean) computes a price from a packed input with at most seven masks. The kernel checks the calculation using integer operations. [D1RankProject](../src/Uniform2754IncompleteD1RankProject.lean) proves that inserting the projected masks into packed fields preserves their multiset and [D1RankKeyCost](../src/Uniform2754IncompleteD1RankKeyCost.lean) restores the contribution from zero masks.

[D1RankOracle](../src/Uniform2754IncompleteD1RankOracle.lean) proves `rankOracle = rankPrice` for all inputs and supplies `rankAtKeyEq` for packed masks before date 32. The three RankPriceData modules verify 2,903 prices. The cache falls back to the verified calculation on a miss. Run `python3 tools/d1_rank_prices.py --write` to regenerate the price data.

[D1SplitLayer](../src/Uniform2754IncompleteD1SplitLayer.lean) groups the forward step by selections of active lanes. [D1SplitProduct](../src/Uniform2754IncompleteD1SplitProduct.lean) gives the exact strict transform for each destination in units of 2⁻¹⁷⁶, plus the contribution where every anonymous lane survives.

[D1ScaledRows](../src/Uniform2754IncompleteD1ScaledRows.lean) reads a strict binomial transform from one product of packed rows. Interpreting field `k` with weight `q! / k!` leaves all stored values integral, including after rounding. [D1ScaleFields](../src/Uniform2754IncompleteD1ScaleFields.lean) applies different small integer multipliers to the fields with one mask per multiplier bit.

[D1FastKernel](../src/Uniform2754IncompleteD1FastKernel.lean) verifies strict binomial transfers on packed 704-bit fields for up to 28 lanes. [D1RowAudit](../src/Uniform2754IncompleteD1RowAudit.lean) checks field bounds and row padding before applying [D1FieldLe](../src/Uniform2754IncompleteD1FieldLe.lean) to compare the product with the proposed rounded output.

[D1RowEstimate](../src/Uniform2754IncompleteD1RowEstimate.lean) computes an upper estimate by multiplying the packed product by a rounded reciprocal, then checks the estimate with exact arithmetic. [D1StartCheck](../src/Uniform2754IncompleteD1StartCheck.lean) checks the initial strict transform for loads 0 through 28 and widths 16, 32 and 64. [D1StartIncoming](../src/Uniform2754IncompleteD1StartIncoming.lean) extracts the bound for each starting center count and each smaller survivor count.

[D1FirstMass](../src/Uniform2754IncompleteD1FirstMass.lean) bounds the original first step from `initial r` by `firstEval r` for every nonnegative continuation. [D1EarlyZero](../src/Uniform2754IncompleteD1EarlyZero.lean) discharges the activation terms at date zero. The remaining terms combine the certified strict rows with the all-survive contribution.

[D1FirstMatrix](../src/Uniform2754IncompleteD1FirstMatrix.lean) connects the first transfer to the remaining forward passes. [D1BatchCharge](../src/Uniform2754IncompleteD1BatchCharge.lean) combines strict contributions from several source rows before applying the transform, so one checked product bounds the total incoming charge.

[D1CloseBatch](../src/Uniform2754IncompleteD1CloseBatch.lean) and [D1SplitBatch](../src/Uniform2754IncompleteD1SplitBatch.lean) apply the checked packed transform to closing and nonclosing dates. They combine rows reaching the same destination before rounding, leaving the all-survive terms separate.

[D1FinalMove](../src/Uniform2754IncompleteD1FinalMove.lean) reduces the final date to the all-survive term. For two dates, [D1ShortRate](../src/Uniform2754IncompleteD1ShortRate.lean) identifies the mask key and the payout class. `D1ShortData` checks 29 integer charges for each width at load 28. Run `python3 tools/d1_short_rows.py --write` to regenerate them.

[D1ShortAnchor](../src/Uniform2754IncompleteD1ShortAnchor.lean) proves the two-date anchor bound at each of the three widths and load 28. Its `shortChecked` theorem bounds `anchorCost` by the certified class charge divided by 2²⁵⁶. Other loads up to 28 are covered by the unrounded `shortAnchor` formula.

[D1UpperScale](../src/Uniform2754IncompleteD1UpperScale.lean) clears the denominator of the load-28 price exactly when the plan has no additional anchors. [D1UpperMoment](../src/Uniform2754IncompleteD1UpperMoment.lean) proves the two price obligations of the moment certificate independently of the route model. It verifies the empty plans for last date 1 at all three widths. The corresponding anchor bounds come from `shortChecked`.

[D1ClassFold](../src/Uniform2754IncompleteD1ClassFold.lean) computes the class sum by natural number recursion. When the cost vanishes outside high count 1, the sum reduces to one term per positive count.

[D1MomentAudit](../src/Uniform2754IncompleteD1MomentAudit.lean) checks each reversed 352-bit moment field by integer cross multiplication. [D1SingleProfile](../src/Uniform2754IncompleteD1SingleProfile.lean) evaluates the packed polynomial when only high count 1 contributes. [D1SingleAudit](../src/Uniform2754IncompleteD1SingleAudit.lean) proves the resulting room and rational field inequalities for the class sum.

[D1Amplitude](../src/Uniform2754IncompleteD1Amplitude.lean) derives the normalized multiplier from the pooled numerator and proves the first-date rate. `D1Single16`, `D1Single32` and `D1Single64` check all 68 nonempty first-date moment words at the supplied price and pooled numerators. Run `python3 -B tools/d1_single_moments.py` to compare those inputs and words with regenerated ones. The route-level assembly still needs to connect these literals to the corresponding definitions.

[D1SingleBank](../src/Uniform2754IncompleteD1SingleBank.lean) identifies each checked word with its `Load.pooled` numerator, width, amplitude and short anchor data. [D1SingleBounds](../src/Uniform2754IncompleteD1SingleBounds.lean) proves coverage of the nonempty first-date cells and the rational field bounds for `firstWord` given the single-class profile identity.

[D1QuietDates](../src/Uniform2754IncompleteD1QuietDates.lean) proves that activation weights vanish through date 3 for widths from 2 through 64. [D1QuietReward](../src/Uniform2754IncompleteD1QuietReward.lean) reduces a nonfinal step with no pending pair to its idle reward. [D1QuietSplit](../src/Uniform2754IncompleteD1QuietSplit.lean) and [D1QuietStep](../src/Uniform2754IncompleteD1QuietStep.lean) collect equal survivor splits into one binomial sum when the active list is empty or consists of identical marks on every center.

[D1QuietMarks](../src/Uniform2754IncompleteD1QuietMarks.lean) tracks the common mask of active lanes and the masks retired by a split. [D1QuietTarget](../src/Uniform2754IncompleteD1QuietTarget.lean) verifies the resulting state for a nonfinal date in the first block. [D1QuietFlow](../src/Uniform2754IncompleteD1QuietFlow.lean) proves that its value is the binomial sum divided by two to the center count, with zero value at an empty center.

[D1QuietEnds](../src/Uniform2754IncompleteD1QuietEnds.lean) proves the initial state and final payout formulas for last dates 1 through 3. The final masks combine the surviving block marks with all retired marks, and the payout class is the initial positive count paired with 1.

[D1QuietCode](../src/Uniform2754IncompleteD1QuietCode.lean) and [D1QuietCarry](../src/Uniform2754IncompleteD1QuietCarry.lean) encode retired and surviving masks in four-bit fields and prove that decoding preserves their multiplicities. [D1QuietTail](../src/Uniform2754IncompleteD1QuietTail.lean) evaluates the remaining first-block prices with integer binomial sums. [D1QuietScale](../src/Uniform2754IncompleteD1QuietScale.lean) verifies the common power-of-two denominator used at each step.

[D1QuietValue](../src/Uniform2754IncompleteD1QuietValue.lean) identifies the scaled tail recurrence with the unrestricted payout. [D1QuietNumbers](../src/Uniform2754IncompleteD1QuietNumbers.lean) computes the class bounds from these values. [D1QuietCache](../src/Uniform2754IncompleteD1QuietCache.lean) proves that 33 tail entries per last date suffice to check all three widths at load 28.

`D1QuietCache2` and `D1QuietCache3` check all 66 shared tail prices. The six `D1QuietData` modules check the load-28 anchor tables at last dates 2 and 3 for widths 16, 32 and 64. Run `python3 -B tools/d1_quiet_rows.py` to compare with regenerated data.

[D1QuietBill](../src/Uniform2754IncompleteD1QuietBill.lean) sums the scaled first-block payout over the initial center distribution. [D1QuietAnchor](../src/Uniform2754IncompleteD1QuietAnchor.lean) bounds `anchorCost` by any table passing the integer check. [D1QuietTable](../src/Uniform2754IncompleteD1QuietTable.lean) supplies this check at dates 2 and 3 for all three widths.

The six generated `D1Single` modules for last dates 2 and 3 check 148 additional moment words. `D1QuietBank` proves that the selected `quietWord` passes the check using the actual anchor data, pooled loads and width factors. `python3 -B tools/d1_single_moments.py` checks the generated sources for all three dates.

[D1QuietBounds](../src/Uniform2754IncompleteD1QuietBounds.lean) verifies load coverage, empty additional plans, anchor prices, room and each rational moment inequality for last dates 2 and 3. The field inequalities use the single-class profile identity as a hypothesis.

[D1JumpLeaf](../src/Uniform2754IncompleteD1JumpLeaf.lean) writes the nonfinal block closure as a polynomial in the survivor count. [D1JumpWord](../src/Uniform2754IncompleteD1JumpWord.lean) propagates it through two earlier dates. [D1JumpDigits](../src/Uniform2754IncompleteD1JumpDigits.lean) and [D1JumpCache](../src/Uniform2754IncompleteD1JumpCache.lean) verify extraction of all 29 coefficients in 192-bit fields. `D1JumpTable` checks 33 rows generated by `tools/d1_jump_rows.py`.

[D1JumpState](../src/Uniform2754IncompleteD1JumpState.lean), [D1JumpMasks](../src/Uniform2754IncompleteD1JumpMasks.lean), [D1JumpFlow](../src/Uniform2754IncompleteD1JumpFlow.lean) and [D1JumpClose](../src/Uniform2754IncompleteD1JumpClose.lean) track the states and price of the first nonfinal block. [D1JumpDot](../src/Uniform2754IncompleteD1JumpDot.lean), [D1JumpValue](../src/Uniform2754IncompleteD1JumpValue.lean) and [D1JumpFirst](../src/Uniform2754IncompleteD1JumpFirst.lean) express the resulting continuation as a weighted sum over the survivor count. [D1JumpWide](../src/Uniform2754IncompleteD1JumpWide.lean) widens the fields to 576 bits for the initial weights. [D1JumpUnits](../src/Uniform2754IncompleteD1JumpUnits.lean) and [D1JumpPass](../src/Uniform2754IncompleteD1JumpPass.lean) prove that the rounded matrix bounds the continuation given room for the initial weights.

[D1JumpRoom](../src/Uniform2754IncompleteD1JumpRoom.lean) verifies the capacity needed for every initial load through 28 at all three widths. [D1JumpRun](../src/Uniform2754IncompleteD1JumpRun.lean) proves `jumpAnchor` for last dates 4 through 27. It bounds the original anchor cost by the explicit matrix at date 4 applied to the remaining continuation.

[D1FourthNumbers](../src/Uniform2754IncompleteD1FourthNumbers.lean) computes the two possible height prices after the first block when the last date is 4. Each of the three widths has 58 kernel-checked 272-bit entries, ordered by count and then by height. Run `python3 -B tools/d1_fourth_rows.py` to check the generated modules or add `--write` to regenerate them.

[D1FullAudit](../src/Uniform2754IncompleteD1FullAudit.lean) checks all allowed count and height pairs against the moment fields. `D1FourthBank` covers all 75 date 4 rows at loads 4 through 28 using both heights. Run `python3 -B tools/d1_fourth_moments.py` to verify the generated modules or add `--write` to regenerate them.

[D1FourthState](../src/Uniform2754IncompleteD1FourthState.lean) identifies the final class and price for each entry of the date 4 matrix. [D1FourthBill](../src/Uniform2754IncompleteD1FourthBill.lean) sums the rational payouts and [D1FourthAnchor](../src/Uniform2754IncompleteD1FourthAnchor.lean) rounds each class once. [D1FourthBounds](../src/Uniform2754IncompleteD1FourthBounds.lean) proves the three anchor bounds, the empty interpolation plan and the 75 moment inequalities for the full count and height profile.

[D1TerminalClass](../src/Uniform2754IncompleteD1TerminalClass.lean) proves that all last-step modes have the same final class. [D1TerminalValue](../src/Uniform2754IncompleteD1TerminalValue.lean) combines their weights and [D1TerminalBill](../src/Uniform2754IncompleteD1TerminalBill.lean) gives the integer price in units of 2⁻⁷⁸. [D1ChargeWord](../src/Uniform2754IncompleteD1ChargeWord.lean) and [D1TerminalSum](../src/Uniform2754IncompleteD1TerminalSum.lean) recover the summed rational payout for each count and height from a packed word under a total mass bound.

[D1FifthPair](../src/Uniform2754IncompleteD1FifthPair.lean) eliminates all direct activations at date 4. [D1FifthStep](../src/Uniform2754IncompleteD1FifthStep.lean) splits the transition into binomial thinning and a fresh pair on the diagonal. [D1FifthFlow](../src/Uniform2754IncompleteD1FifthFlow.lean) identifies the exact charges and successor states when the last date is 5, 6 or 7.

[D1FifthNumbers](../src/Uniform2754IncompleteD1FifthNumbers.lean) combines the idle contribution at each count with the pair contribution from two counts below it. The kernel checks 29 prices per width after rounding the combined charge once. Run `python3 -B tools/d1_fifth_rows.py` to check the tables or add `--write` to regenerate them.

[D1FifthTable](../src/Uniform2754IncompleteD1FifthTable.lean) verifies that the zero-count entry vanishes at every width. `D1FifthBank` supplies the single-height moment audits for all 75 date 5 rows. The generator `tools/d1_single_moments.py` also checks these rows.

[D1FifthValue](../src/Uniform2754IncompleteD1FifthValue.lean) prices the two remaining steps at a common denominator of 2²⁰². [D1FifthCollect](../src/Uniform2754IncompleteD1FifthCollect.lean) groups the pair and idle paths by final count. [D1FifthAnchor](../src/Uniform2754IncompleteD1FifthAnchor.lean) and [D1FifthBounds](../src/Uniform2754IncompleteD1FifthBounds.lean) bound the anchor for every count through 28 and prove the moment inequalities under the single-height profile identity.

[D1ScatterShift](../src/Uniform2754IncompleteD1ScatterShift.lean) extracts selected fields and shifts them to their destinations. [D1ScatterCheck](../src/Uniform2754IncompleteD1ScatterCheck.lean) checks the selectors and multiplicities once per routing table. Its `checkedRead` theorem applies the resulting matrix to any packed row satisfying the input and carry bounds. [D1ScatterTest](../src/Uniform2754IncompleteD1ScatterTest.lean) checks both shift directions, repeated destinations, a missing duplicate and an oversized input field.

[D1MaskStep](../src/Uniform2754IncompleteD1MaskStep.lean) factors a rational step into a scalar move sum and a reusable mask table. It resets the source before counting survivors. [D1MaskRoute](../src/Uniform2754IncompleteD1MaskRoute.lean) indexes the table by phase, center capped at four, selected active count, check and source marks. [D1MaskPay](../src/Uniform2754IncompleteD1MaskPay.lean) sorts the result for an open step and applies the closing price before clearing marks. [D1UniformStep](../src/Uniform2754IncompleteD1UniformStep.lean) also gives the shorter binomial formula for an empty or fully marked center with identical active marks.

[D1ScatterPay](../src/Uniform2754IncompleteD1ScatterPay.lean) preserves the sum of rational payments over a list of destinations, including repeated entries. [D1MaskLookup](../src/Uniform2754IncompleteD1MaskLookup.lean) checks the table separately from its input masses. [D1MaskBatch](../src/Uniform2754IncompleteD1MaskBatch.lean) skips zero-weight moves. [D1MaskApply](../src/Uniform2754IncompleteD1MaskApply.lean) proves the open transition formula and the closing dot product with the rank prices.

[D1RouteSort](../src/Uniform2754IncompleteD1RouteSort.lean) proves a kernel-evaluable insertion sort agrees with the mask sort. [D1RouteAudit](../src/Uniform2754IncompleteD1RouteAudit.lean) checks the routing selectors against the actual split list and verifies the destination of every split. [D1RouteKey](../src/Uniform2754IncompleteD1RouteKey.lean) reduces the number of distinct checks. [D1RouteRun](../src/Uniform2754IncompleteD1RouteRun.lean) applies a verified table to any guarded open row.

`D1MaskDict` groups masks by phase and active count. The four phases have 1, 5, 40 and 287 states. [D1RouteIndex](../src/Uniform2754IncompleteD1RouteIndex.lean) identifies the applicable check for each open move, and `D1OpenBank` proves that all 102 choices pass the routing audit. Run `python3 -B tools/d1_mask_routes.py` to verify the generated tables or add `--write` to regenerate them.

[D1OpenLayer](../src/Uniform2754IncompleteD1OpenLayer.lean) rewrites the total rational step for an entire row of masks using the verified routing tables. [D1RouteShape](../src/Uniform2754IncompleteD1RouteShape.lean) verifies the active count of every dictionary entry. [D1RouteRow](../src/Uniform2754IncompleteD1RouteRow.lean) shows that reserving 12 bits per field suffices to separate all contributions while routing the row.

[D1RateDot](../src/Uniform2754IncompleteD1RateDot.lean) extracts a packed dot product with reversed prices. [D1MaskRate](../src/Uniform2754IncompleteD1MaskRate.lean) and [D1MaskClose](../src/Uniform2754IncompleteD1MaskClose.lean) identify the price for each move. [D1CloseRow](../src/Uniform2754IncompleteD1CloseRow.lean) and [D1CloseLayer](../src/Uniform2754IncompleteD1CloseLayer.lean) prove that summing the closing fold over a packed source row requires only one dot product per scalar move, subject to the field capacity and active length bounds.

[D1RateLimit](../src/Uniform2754IncompleteD1RateLimit.lean) and [D1PriceLimit](../src/Uniform2754IncompleteD1PriceLimit.lean) bound the price by 2^52 using the sixteen possible subsets. [D1DictCap](../src/Uniform2754IncompleteD1DictCap.lean) checks that each eligible dictionary has 1 to 89 lanes. [D1CloseDict](../src/Uniform2754IncompleteD1CloseDict.lean) therefore needs only 65 spare bits for the closing dot product. [D1RowCeiling](../src/Uniform2754IncompleteD1RowCeiling.lean) proves that a single upward rounding of a weighted packed sum covers every destination lane.

[D1Parcel](../src/Uniform2754IncompleteD1Parcel.lean) represents each contribution by a destination, active length, integer weight and packed word. [D1ParcelSum](../src/Uniform2754IncompleteD1ParcelSum.lean) and [D1OpenParcels](../src/Uniform2754IncompleteD1OpenParcels.lean) prove the sum equals the open step scaled by 2^128 when the reset center is at most 30. [D1ParcelRoot](../src/Uniform2754IncompleteD1ParcelRoot.lean) and [D1CloseParcels](../src/Uniform2754IncompleteD1CloseParcels.lean) give the closing identity at scale 2^176 with a single empty mask.

[D1ParcelCap](../src/Uniform2754IncompleteD1ParcelCap.lean) bounds the routed words. [D1ParcelRound](../src/Uniform2754IncompleteD1ParcelRound.lean) and [D1ParcelBill](../src/Uniform2754IncompleteD1ParcelBill.lean) prove that one upward rounding covers a list of contributions to a common destination. [D1ParcelGroup](../src/Uniform2754IncompleteD1ParcelGroup.lean) preserves multiplicity when grouping by a numeric key. [D1ParcelBatch](../src/Uniform2754IncompleteD1ParcelBatch.lean) checks full state and active length equality within each group as well as field capacity. [D1ParcelCollect](../src/Uniform2754IncompleteD1ParcelCollect.lean) proves the combined bound for nonnegative continuations. [D1ParcelPrune](../src/Uniform2754IncompleteD1ParcelPrune.lean) allows zero contributions to be dropped.

[D1PackedMove](../src/Uniform2754IncompleteD1PackedMove.lean) selects opening or closing contributions and checks source bounds. [D1PackedDate](../src/Uniform2754IncompleteD1PackedDate.lean) proves that a checked update bounds the rational step on every nonnegative continuation. [D1PackedRun](../src/Uniform2754IncompleteD1PackedRun.lean) iterates the update through the last date, including a partial final block.

[D1PackedRoot](../src/Uniform2754IncompleteD1PackedRoot.lean) and [D1PackedSeed](../src/Uniform2754IncompleteD1PackedSeed.lean) convert the first four dates’ matrix into packed rows. [D1PackedFit](../src/Uniform2754IncompleteD1PackedFit.lean) derives the input capacity bound from the first update. [D1PackedEnd](../src/Uniform2754IncompleteD1PackedEnd.lean) collects final classes. [D1PackedAnchor](../src/Uniform2754IncompleteD1PackedAnchor.lean) bounds every anchor price by the rounded class total divided by 2^256, conditional on a successful run check.

[D1PackedCore](../src/Uniform2754IncompleteD1PackedCore.lean) and [D1PackedInput](../src/Uniform2754IncompleteD1PackedInput.lean) keep the executable update and its initial rows separate from the heavier rational comparison proofs. Numerical certificates can import the smaller dependency set.

[D1PackedBins](../src/Uniform2754IncompleteD1PackedBins.lean) packs the final class totals into 384-bit fields after checking total mass. [D1PackedSlice](../src/Uniform2754IncompleteD1PackedSlice.lean) verifies one initial count at a time. [D1SliceValue](../src/Uniform2754IncompleteD1SliceValue.lean) and [D1SliceAnchor](../src/Uniform2754IncompleteD1SliceAnchor.lean) combine these checks by summing the corresponding fields over all initial counts before the final division by the lane factorial.

[D1SliceSingle](../src/Uniform2754IncompleteD1SliceSingle.lean) specializes a checked price table to the single-height cost on the required classes. [D1PackedPartsCheck](../src/Uniform2754IncompleteD1PackedPartsCheck.lean) permits splitting each initial count further by survivor index and checks that concatenating the index lists gives the full range. [D1PartsValue](../src/Uniform2754IncompleteD1PartsValue.lean) and [D1PartsAnchor](../src/Uniform2754IncompleteD1PartsAnchor.lean) sum the separate bounds over that partition.

### Checking the date-six D1 anchors

The date-six run uses the three widths 16, 32 and 64 at load 28. Generate its certificates separately from the 57 source modules above. From the repository root, run

```sh
mkdir -p .build/d1-six
python3 -I -B tools/d1_slices.py .build/d1-six all > .build/d1-six/modules
(cd .build/d1-six && shasum -a 256 -c ../../docs/d1_slices.sha256)
```

The [generator](../tools/d1_slices.py) prints the 34 module names in dependency order. Build them in that order with the ordinary D1 object files and the new output directory on `LEAN_PATH`. The [manifest](d1_slices.sha256) covers only generated Lean sources. These optional numerical checks have no Lake glob entries.

Each initial count from 0 to 28 contributes one checked class total per width. At width 64 the generator partitions the survivor indices for smaller kernel checks. The three tables compare all 29 counts and four heights with the final factorial ceilings. `SliceSixthAnchor` proves `sixthPrices` on the required classes. `SliceSixthBounds` combines the 75 moment checks for loads 4 through 28, conditional on the single-height profile identity. The separate area and marker estimates are still required to certify a complete cell.

[D1SurvivorWord](../src/Uniform2754IncompleteD1SurvivorWord.lean) and
[D1SurvivorField](../src/Uniform2754IncompleteD1SurvivorField.lean) pack the
strict part of one binomial column in a single product. The top term is
removed before multiplication so the diagonal can use its own moves.
[D1SurvivorValue](../src/Uniform2754IncompleteD1SurvivorValue.lean) and
[D1SurvivorChunk](../src/Uniform2754IncompleteD1SurvivorChunk.lean) prove
the weighted evaluation with zero padding. In
[D1SurvivorMove](../src/Uniform2754IncompleteD1SurvivorMove.lean),
`strictParcelsEq` routes the mask once per move and fixed active survivor
count. With 42 spare bits and at most 30 centers this accounts for all
strict survivor indices, leaving the diagonal to the original fold.

[D1ThinColumn](../src/Uniform2754IncompleteD1ThinColumn.lean) includes the
diagonal in a packed binomial column.
[D1ThinHorner](../src/Uniform2754IncompleteD1ThinHorner.lean) sums all such
columns by Horner evaluation at `1 + 2^(n*w)`. Each step shifts the tail by
one row and adds it to the unshifted tail and the current source row.
For each lane and survivor index `j`, the resulting digit is
`T[j] = ∑ i, choose i j * x[i]`.
[D1ThinOld](../src/Uniform2754IncompleteD1ThinOld.lean) proves that
`(c-j) T[j] - (j+1) T[j+1]` gives the transform with an extra factor
`c-i` on each source supported on `i ≤ c`. This identity uses exact
digits before any rounding.

[D1ThinClip](../src/Uniform2754IncompleteD1ThinClip.lean) retains the first
`r` rows at each Horner step. This gives the same digits below row `r` as
the full transform. In particular, four rows suffice whenever only
survivor counts zero through three contribute.

[D1StripeMask](../src/Uniform2754IncompleteD1StripeMask.lean) repeats a
selector for each copy of a count row.
[D1StripeScale](../src/Uniform2754IncompleteD1StripeScale.lean) combines
five such selectors to multiply each column by its own factor below 32.
[D1StripePair](../src/Uniform2754IncompleteD1StripePair.lean) specializes
this to the available old slots. Two applications, with the busy count
incremented on the second, produce the falling factorial of order two.
The two steps use ten spare bits in total.

[D1StripeShift](../src/Uniform2754IncompleteD1StripeShift.lean) masks out
source columns that would overflow before shifting by the number of
fresh draws. [D1SlotNorm](../src/Uniform2754IncompleteD1SlotNorm.lean)
shows that multiplying each mass at count `c` by `(q-c)!` absorbs the
falling factorial of fresh draws into this shift.
[D1SlotReset](../src/Uniform2754IncompleteD1SlotReset.lean) uses a
reversed dot product to reset the count to the busy population `h`.
On supported rows its result is the sum of the original masses
multiplied by `(q-h)!`.

[D1DrawWord](../src/Uniform2754IncompleteD1DrawWord.lean) first multiplies
by the falling factorial of the old slots and then shifts the count for
fresh draws. [D1DrawNorm](../src/Uniform2754IncompleteD1DrawNorm.lean)
tracks the factorial normalization from source to destination, allowing a
common denominator for rounded input.
[D1DrawSingle](../src/Uniform2754IncompleteD1DrawSingle.lean) and
[D1DrawPair](../src/Uniform2754IncompleteD1DrawPair.lean) recover the
single and ordered pair totals in `activate` from this operation and the
point rates under `uniformAt`. A draw past the population limit contributes
zero.

[D1ShiftMask](../src/Uniform2754IncompleteD1ShiftMask.lean) shifts a common
selector to account for the busy slots and
[D1FreshMask](../src/Uniform2754IncompleteD1FreshMask.lean) computes the
fresh cutoff with one low-bit mask per row.
[D1FastDraw](../src/Uniform2754IncompleteD1FastDraw.lean) proves that the
resulting `fastDraw` agrees with `drawWord` for every positive field width.

[D1CloseProbe](../src/Uniform2754IncompleteD1CloseProbe.lean) reduces
the closing price to five cases. Skip and append depend only on the
combined marks. Updating an old cohort of size one, two or three uses
one further case for each size.
[D1ProbeRow](../src/Uniform2754IncompleteD1ProbeRow.lean) gives the
corresponding row identity and proves invariance under repartition for
the first two prices. [D1ProbePay](../src/Uniform2754IncompleteD1ProbePay.lean)
writes the entire closing step as a sum of these five prices, each times
a payment that is independent of the supplied marks.

[D1ProbeRoute](../src/Uniform2754IncompleteD1ProbeRoute.lean) sums the
five prices over the mask routes of the previous step.
[D1ProbeFloor](../src/Uniform2754IncompleteD1ProbeFloor.lean) and
[D1ProbeFit](../src/Uniform2754IncompleteD1ProbeFit.lean) show that
the active marks always fit the destination center count for these moves.
[D1ProbeLayer](../src/Uniform2754IncompleteD1ProbeLayer.lean) then proves
`probeLayer`, an exact identity for an open step followed by a close.
The right side applies five price sums to the source row, so it does
not require a table of intermediate mask masses.

[D1BlockDigit](../src/Uniform2754IncompleteD1BlockDigit.lean) identifies a
column of a packed row with its digit in the whole table.
[D1BlockDot](../src/Uniform2754IncompleteD1BlockDot.lean) uses a reversed
price vector to evaluate all columns by one product.
[D1ShiftDot](../src/Uniform2754IncompleteD1ShiftDot.lean) instead extracts
one packed row at a time and sums the scaled rows. It needs only a field
bound and room for the sum of products in each column.

[D1ProbeCount](../src/Uniform2754IncompleteD1ProbeCount.lean) counts the
active subsets that retain exactly `h` marks.
[D1ProbeUnion](../src/Uniform2754IncompleteD1ProbeUnion.lean) proves
that every such subset makes the same contribution to each of the two
union prices, provided an old check retains the full cohort.
[D1ProbeSupport](../src/Uniform2754IncompleteD1ProbeSupport.lean) proves
that those two prices alone suffice for closing states above three
centers. Each other price has zero payment away from its own center
count.

[D1ProbeLimit](../src/Uniform2754IncompleteD1ProbeLimit.lean) bounds each
price summed over routes by `2^56` for at most four active marks.
[D1ProbeDot](../src/Uniform2754IncompleteD1ProbeDot.lean) uses this bound
and the dictionary size to prove that 63 spare bits suffice to evaluate
the prices for every packed column.
[D1ProbePacked](../src/Uniform2754IncompleteD1ProbePacked.lean) proves
`packedProbeLayer`, the two-date identity with these packed prices.

[D1SparseShift](../src/Uniform2754IncompleteD1SparseShift.lean) skips
prices for empty rows.
[D1ProbeSparse](../src/Uniform2754IncompleteD1ProbeSparse.lean) uses
the union formula where applicable and
[D1ProbeSelect](../src/Uniform2754IncompleteD1ProbeSelect.lean) skips
payments for mismatched center counts.
[D1ProbeCore](../src/Uniform2754IncompleteD1ProbeCore.lean) keeps
the numerical calculation separate from the payment proofs.
[D1ProbeCoreEq](../src/Uniform2754IncompleteD1ProbeCoreEq.lean) verifies
that `fastProbe` returns the same packed word as `probeDot`.

[D1SlotSeed](../src/Uniform2754IncompleteD1SlotSeed.lean) packs the
four-date output by count after factorial normalization.
[D1SlotStart](../src/Uniform2754IncompleteD1SlotStart.lean) identifies its
evaluation with `jumpMatrix`.
[D1SeedLoads](../src/Uniform2754IncompleteD1SeedLoads.lean) checks that all
25 required width and load combinations fit in 448 bits per field.
[D1SeedPlan](../src/Uniform2754IncompleteD1SeedPlan.lean) verifies that
this list covers the anchor plan and proves the starting bound
`plannedStart` for dates 4 through 27.

[D1SeedShift](../src/Uniform2754IncompleteD1SeedShift.lean) scales the
packed seed rows to a common thinning denominator of `2^28`.
[D1SeedThin](../src/Uniform2754IncompleteD1SeedThin.lean) applies the
all-center transform to positive centers, and
[D1SeedSplit](../src/Uniform2754IncompleteD1SeedSplit.lean) separates
full survival for cohorts of size at most three.
[D1SeedIdle](../src/Uniform2754IncompleteD1SeedIdle.lean) and
[D1SeedIdleSum](../src/Uniform2754IncompleteD1SeedIdleSum.lean) recover
the exact idle term at date four for rows ending at dates 5 through 7.

[D1SeedPair](../src/Uniform2754IncompleteD1SeedPair.lean) shifts the
seed rows by two counts and weights them by the pair rate.
[D1SeedWait](../src/Uniform2754IncompleteD1SeedWait.lean) verifies the
corresponding payment with its new factorial scale.
[D1SeedAdvance](../src/Uniform2754IncompleteD1SeedAdvance.lean) combines
the pair and idle payments in `seedNext`.
[D1SevenStart](../src/Uniform2754IncompleteD1SevenStart.lean) bounds the
load-28 anchor at date seven by this packed calculation followed by
the three remaining steps.

[D1YoungMove](../src/Uniform2754IncompleteD1YoungMove.lean) lists
moves independently of the consumed count at dates below eight.
[D1YoungSlots](../src/Uniform2754IncompleteD1YoungSlots.lean) proves
that old draws are disabled there.
[D1YoungRaw](../src/Uniform2754IncompleteD1YoungRaw.lean) and
[D1YoungActive](../src/Uniform2754IncompleteD1YoungActive.lean) restore
the fresh-slot factors, including zero and one available slot.
[D1YoungMode](../src/Uniform2754IncompleteD1YoungMode.lean) and
[D1YoungPay](../src/Uniform2754IncompleteD1YoungPay.lean) recover the
sum of rewards over all modes for any price and continuation.

[D1YoungFactor](../src/Uniform2754IncompleteD1YoungFactor.lean) combines successive ordered draws into one falling factorial for the requested count. [D1YoungFit](../src/Uniform2754IncompleteD1YoungFit.lean) bounds the new center and the number of active marks, including partially marked centers. [D1YoungRoute](../src/Uniform2754IncompleteD1YoungRoute.lean) separates the count from the destination on dates five and six when the last date is seven. [D1YoungEnd](../src/Uniform2754IncompleteD1YoungEnd.lean) gives the terminal numerator with denominator 2^82 for centers up to 32. [D1YoungScalar](../src/Uniform2754IncompleteD1YoungScalar.lean) absorbs each preceding move into 132 further bits of denominator.

[D1SevenKernel](../src/Uniform2754IncompleteD1SevenKernel.lean) calculates a numerator from the incoming marks and the additional count requested, independently of the starting count. [D1YoungReward](../src/Uniform2754IncompleteD1YoungReward.lean) proves the identity for one move and [D1YoungStep](../src/Uniform2754IncompleteD1YoungStep.lean) sums over the retained marks and anonymous survivors. [D1SevenTail](../src/Uniform2754IncompleteD1SevenTail.lean) proves that the three dates starting at five have value equal to this numerator times the ordered draw factor divided by 2^346 for the matching terminal class, and zero otherwise.

[D1SevenLimit](../src/Uniform2754IncompleteD1SevenLimit.lean) proves that at most four further lanes can be drawn. [D1SevenBook](../src/Uniform2754IncompleteD1SevenBook.lean) specifies five coefficients per center for the idle and waiting states and a further five for marked centers of size at most three. [D1SevenRatio](../src/Uniform2754IncompleteD1SevenRatio.lean) cancels the ordered draw factor against the incoming factorial, leaving a single factorial for the requested final count.

[D1SevenRead](../src/Uniform2754IncompleteD1SevenRead.lean) and [D1SevenWait](../src/Uniform2754IncompleteD1SevenWait.lean) convert idle and pending seed payments to table entries. [D1SevenCollect](../src/Uniform2754IncompleteD1SevenCollect.lean) brings the sums to the common denominator 2^470 times the remaining factorial and 28! at load 28. [D1SevenAnchor](../src/Uniform2754IncompleteD1SevenAnchor.lean) proves that a table satisfying `SevenReady` gives an upper price for every eligible final class at load 28 and date seven, with one ceiling after summation.

[D1SevenCache](../src/Uniform2754IncompleteD1SevenCache.lean) tabulates the date-six continuation when the active list is empty and the retired list is empty or contains only the date-five mark. The other cases use the original step. [D1SevenRows](../src/Uniform2754IncompleteD1SevenRows.lean) proves `SevenReady` from the cache checks and five coefficients for each applicable mode at each center.

#### Rebuilding the date-seven tables

Generate the tables outside the source tree after generating the ordinary D1 inputs.

```sh
mkdir -p .build/d1-seven
python3 -I -B tools/d1_seven.py .build/d1-seven all > .build/d1-seven/modules
(cd .build/d1-seven && shasum -a 256 -c ../../docs/d1_seven.sha256)
```

The [generator](../tools/d1_seven.py) prints 28 module names in dependency order.
Build them in that order with the output directory and the ordinary D1 object files
on `LEAN_PATH`. Each width has 372 date-six cache entries and 310 date-five
coefficients. The row proofs check both sets against the recurrence in Lean.
The price checks cover all 29 counts and four heights. `SliceSeventhAnchor`
proves `seventhPrices` and `SliceSeventhBounds` supplies `seventhPlan` and
`seventhBounds`. The latter covers 75 moment words for loads four through
28 under the single-height profile equality.

[D1MiddleSeed](../src/Uniform2754IncompleteD1MiddleSeed.lean) proves that the date-four transition into a later block uses the same draws and retained marks as the date-seven seed calculation, with flags cleared in the continuation. [D1MiddleStart](../src/Uniform2754IncompleteD1MiddleStart.lean) applies the resulting bound to final dates eight through thirteen for the checked loads.

[D1MiddleCore](../src/Uniform2754IncompleteD1MiddleCore.lean) carries flags between dates and applies the rank price at a block boundary. [D1MiddleScalar](../src/Uniform2754IncompleteD1MiddleScalar.lean) accounts for an extra 48 bits in the denominator. [D1MiddleReward](../src/Uniform2754IncompleteD1MiddleReward.lean) and [D1MiddleFold](../src/Uniform2754IncompleteD1MiddleFold.lean) verify the resulting integer recurrence through date seven for centers up to 34, away from the reset and final dates.

[D1EighthCore](../src/Uniform2754IncompleteD1EighthCore.lean) represents terminal classes with at most three occupied levels. [D1EighthEnd](../src/Uniform2754IncompleteD1EighthEnd.lean) proves the terminal numerator for centers up to 34. [D1EighthTail](../src/Uniform2754IncompleteD1EighthTail.lean) combines dates five through eight, giving a common denominator of 2^624 and the ordered draw factor.

[D1ClassLanes](../src/Uniform2754IncompleteD1ClassLanes.lean), [D1ClassShift](../src/Uniform2754IncompleteD1ClassShift.lean) and [D1ClassUnit](../src/Uniform2754IncompleteD1ClassUnit.lean) recover a count and height from packed fields. The same calculation with field width zero adds all contributions into a single mass. If this mass fits in one field, addition and multiplication preserve every field. [D1MiddlePack](../src/Uniform2754IncompleteD1MiddlePack.lean) and [D1LaneFold](../src/Uniform2754IncompleteD1LaneFold.lean) lift the identity over moves, retained marks and anonymous survivors. [D1EighthPack](../src/Uniform2754IncompleteD1EighthPack.lean) applies it to the date-eight continuation.

[D1LaneStore](../src/Uniform2754IncompleteD1LaneStore.lean) checks each stored word and its total mass. A lookup compares the requested state with the full stored state and falls back to the recurrence on a miss. [D1LaneRanges](../src/Uniform2754IncompleteD1LaneRanges.lean) joins adjacent batches of checks. [D1EighthStore](../src/Uniform2754IncompleteD1EighthStore.lean) proves that the three successive tables recover the date-eight continuation.

[D1EighthFast](../src/Uniform2754IncompleteD1EighthFast.lean) reduces the terminal price for an empty mark list to five cases. [D1EighthRates](../src/Uniform2754IncompleteD1EighthRates.lean) shares the date-seven price across moves with the same check. The two reductions preserve `laneSeven`.

### Checking D1 in isolation

[The bundle generator](../tools/d1_bundle.py) combines the 498 D1 modules in
the Lake list with 119 regenerated modules. It checks the three input manifests
and emits 49 flat Lean files in dependency order. All three generators use the
interpreter that runs the bundle command (Python 3.11 in CI), even if `python3`
on `PATH` is older. When running `tools/d1_generate_all.sh` separately, set
`D1_PYTHON` to the interpreter path to override its default of `python3`.
Use a fresh directory outside `src/`. From the repository root run

```sh
out=$(mktemp -d)
python3 -I -B tools/d1_bundle.py "$out" > "$out/modules"
manifest="$PWD/docs/d1_bundle.sha256"
(cd "$out/src" && shasum -a 256 -c "$manifest")
python3 -I -B "$out/tools/buildable.py" --check-globs
```

Keep the external project dependencies on `LEAN_PATH`. Put the output directory
for the new oleans first and compile the names in `$out/modules` in file order
with `-R "$out/src"`. Use the bundles in place of the original D1 modules for
this check. Both sets define the same declarations. Each embedded source starts
with its original module name in a comment and has a separate Lean section.
The staging directory has its own Lake globs. Only the generator and the
[output manifest](d1_bundle.sha256) need to be kept in Git for this step.

CI regenerates the bundles and compares the complete list of Lean filenames and
hashes with the output manifest. This checks source bytes, not Lean elaboration.
Even a change to a tracked D1 proof can change a bundle without changing any
of the three input manifests. To prepare a replacement from the fresh directory
above, run:

```sh
(export LC_ALL=C; cd "$out/src" && shasum -a 256 *.lean) > "$out/d1_bundle.sha256"
diff -u docs/d1_bundle.sha256 "$out/d1_bundle.sha256"
```

Review the changed bundles against the input edits before copying
`$out/d1_bundle.sha256` to `docs/d1_bundle.sha256`.

### Exact residue counts for the area bonus

[PrefixExactTable](../src/Uniform2754IncompletePrefixExactTable.lean) proves `paidOfExact`, which retains the explicit side comparisons and uses exact residue multiplicities for the area bonus. For a source at level j and a later slot at level i, let n = 11+i−j. The count is the quotient of 2^n by 2049, with one more when the slot offset modulo 2049 is below the remainder. Divide by 2^n to obtain the rate.

[PrefixFrameCount](../src/Uniform2754IncompletePrefixFrameCount.lean) shows that translating and reflecting the coordinates preserves this count. [PrefixIntervalStart](../src/Uniform2754IncompletePrefixIntervalStart.lean) gives the corresponding start for source coordinate k and gap start y as (2k−1)·2^(10−j+i)−2^i·y−1024. This identifies the individual rates. The stored sums over intervals and the final numerical comparisons still need certification.

### Stopped moments by sample

[PrefixRawSample](../src/Uniform2754IncompletePrefixRawSample.lean) proves `stoppedAverage`. For each target x and bucket y, sum the unscaled ordered fee over all stopped terms whose boxes contain y. Average over y and then x, and multiply by the dth power of `degreeScale k.val (j.val+1)/2048`. This gives exactly the average stopped moment, including overlaps. [PrefixSampleBound](../src/Uniform2754IncompletePrefixSampleBound.lean) accepts a pointwise upper price on this sum and an upper bound on the average of that price.

[PrefixRateProfile](../src/Uniform2754IncompletePrefixRateProfile.lean) groups the same raw terms by counts at rates 1, 2, 4 and 8. Inserting rate r at degree d+1 adds (d+1)r times the previous degree d coefficient. [PrefixStopUnique](../src/Uniform2754IncompletePrefixStopUnique.lean) shows that the release dates and inner index determine a term among those containing the same sample.

### Selected stops and trace comparison

Each earlier date records a single successful visit or send when possible and a pair otherwise. A pair logs both parents one step later than a direct action. [Selected](../src/Uniform2754IncompleteSelected.lean) also follows each observed center through its departure, starting with date zero. [SelectedEvidence](../src/Uniform2754IncompleteSelectedEvidence.lean) recovers these actions, their rank conditions and the last observation dates on every sample in a stopped box.

At fixed target and sample, [PrefixDateInj](../src/Uniform2754IncompletePrefixDateInj.lean) proves that the vector of dates identifies the term. [PrefixDecodedFee](../src/Uniform2754IncompletePrefixDecodedFee.lean) recovers the rates from the same data. Thus [PrefixTraceBridge](../src/Uniform2754IncompletePrefixTraceBridge.lean) bounds the sample sum by any nonnegative trace charges covering this evidence with matching dates and sufficient ordered cost. [PrefixTraceBudget](../src/Uniform2754IncompletePrefixTraceBudget.lean) gives `paidOfTraces`. It still requires the averaged trace estimate and scaling, suffix checks and the exact fee tables.

### Rank words

[TerminalAlphabet](../src/Uniform2754IncompleteTerminalAlphabet.lean) takes a `Matches` certificate. For each word k check that all packed ranks in the interval from ⌊k r / n⌋ inclusive to ⌊(k+1) r / n⌋ exclusive unpack to the four digits of word k. The word counts n are already proved by `count28` and `count32`. The intervals partition the alphabet.

| Alphabet | n | Packed rank equalities |
| --- | ---: | ---: |
| Last, shared by 32, 36 and 40 | 315 | 2,025 |
| Middle, at 28 | 375 | 1,445 |

The [Python test](../tools/incomplete_terminal_alphabet_check.py) checks all 3,470 equalities. [PackedCheck](../src/Uniform2754IncompletePackedCheck.lean) verifies the same equalities with the Lean kernel. [PackedCuts](../src/Uniform2754IncompletePackedCuts.lean) supplies both certificates in `cutChecksOfRows`. No separate comparison tables need checking for this step. [TerminalCompare](../src/Uniform2754IncompleteTerminalCompare.lean) proves the joint mask law by conditioning on the common target, then multiplying the helper probabilities. [TerminalMissed](../src/Uniform2754IncompleteTerminalMissed.lean) identifies a repair slot with a failure bit common to every helper. [TerminalPair](../src/Uniform2754IncompleteTerminalPair.lean) applies the last alphabet twice and preserves the independent guard column.

### Selected traces and rank prices

[SelectedErasure](../src/Uniform2754IncompleteSelectedErasure.lean) shows that each sample carrying selected evidence admits a legal trace with exactly the same observation dates. Its rank calendar accepts the sample. [QuoteAverage](../src/Uniform2754IncompleteQuoteAverage.lean) gives the sample cover and the rank average for any nonnegative function of the routes and dates.

[PrefixQuoteBudget](../src/Uniform2754IncompletePrefixQuoteBudget.lean) specializes this function to the decoded ordered cost. For each degree d the remaining moment comparison in `quoteBudget` is `traceAmount k j q d * rateScale k j ^ d ≤ M d`. The trace amount averages the sum of legal trace prices over the routes. A numerical bound must account for the actual date and offset of every lane, including older releases with a nontrivial prior fee.

### Terminal prices

[TerminalRound](../src/Uniform2754IncompleteTerminalRound.lean) proves that `Differences.rates` and `Rates.guard` suffice for the scalar hypotheses at all three terminal cuts. For each shared root function there are **945 scalar inequalities**.

| Check | Signed differences a−i | Degrees r | Count |
| --- | --- | --- | ---: |
| Marked price power inequality | −9 through 8 | 2 through 28 | 486 |
| Adjacent price monotonicity | −8 through 8 | 2 through 28 | 459 |

Use the representative with a or i zero. No extra guard comparisons are needed. [GridRows](../src/Uniform2754IncompleteGridRows.lean) checks the integer comparisons with the Lean kernel. [GridRoot](../src/Uniform2754IncompleteGridRoot.lean) proves that each checked point covers the requested power and that its predecessor falls short. This identifies the point with the least grid value used by the proof.

[StoredRow](../src/Uniform2754IncompleteStoredRow.lean) proves `storedBudget` assuming Paid, the stored data certificates and the total bound on the stored quote. Stored upper bounds apply after the comparison to the exact fold. A larger stored value on the right of the assignment comparison would leave Paid unproved.

### Wave prices

[WaveRound](../src/Uniform2754IncompleteWaveRound.lean) takes **1,620 grouped power comparisons** for degrees r from 2 through 28, differences d from 1 through 4 and marked late counts j from 1 through r. It also takes **27 unit equalities** for the same degrees. Cases d = 0 or j = 0 follow in Lean. [GridWave](../src/Uniform2754IncompleteGridWave.lean) supplies the unit equalities and all grouped comparisons for the shared grid. [GridCuts](../src/Uniform2754IncompleteGridCuts.lean) gives `referenceCuts` for this grid and the reference repair prices. [SeedCertified](../src/Uniform2754IncompleteSeedCertified.lean) supplies its `SeedChecks` hypothesis.

The shared grid uses denominator 2^128−59 for eighth roots of arguments at most one. With 2^128−1, multiplying individually rounded prices exceeded the single rounded endpoint in 13 cases at degree eight. The [wave check](../tools/incomplete_wave_round_check.py) and [terminal check](../tools/incomplete_terminal_round_check.py) both pass with the revised denominator. The grid monotonicity proof still applies.

### Reference suffix

[SuffixCertified](../src/Uniform2754IncompleteSuffixCertified.lean) proves `Assembly.referenceSuffix` for loads 4 through 28. A row needs only the equalities identifying its roots with `Terminal.grid` and its repair prices with `repairPrice`. The proof combines the complete early-cut and path certificates.

## Open proof work

Connect the resulting recurrences to the stored tables and prove the average stopped moment bounds. Supply the marker prices and the side comparisons for each active row.

## Deferred data checks

### Path inputs

`PathBill.Checks` takes the guard value 34070/65025, 44 send denominators and price comparisons, and one window certificate per load. The guard value is the existing `IncompletePathData.tRet_val`. [PathHistogram](../src/Uniform2754IncompletePathHistogram.lean) verifies the 16 sums of squared digit counts. [PathCounts](../src/Uniform2754IncompletePathCounts.lean) proves the rational fee formula. [PathFeeProof](../src/Uniform2754IncompletePathFeeProof.lean) gives `sendChecksOfPrices` from `send = sendT feeList`. [PathCertified](../src/Uniform2754IncompletePathCertified.lean) identifies `SD` with `feeList` by `decide +kernel` and applies `IncompletePathData.send_val`. Its theorem `pathChecked` proves all three checks for every load from 4 through 28 using the stored level tables. [The numerical generator](../tools/incomplete_path_discount_check.py) produces 1,100 rows with 4,635 interval inequalities, 3,169 with positive discount. The path estimate uses 8,800 window comparisons, one for each load and fresh hop. [The window diagnostic](../tools/incomplete_path_window_check.py) also checks the unused entries for all widths 1 through 2048 that are powers of two. [PathBooks](../src/Uniform2754IncompletePathBooks.lean) checks both scans for every date and load against the packed cap and the source total. Regenerate with `python3 -B tools/incomplete_path_books.py --write`. [PathTightSpan](../src/Uniform2754IncompletePathTightSpan.lean) compares the physical window to both capacity recurrences by induction for arbitrary widths. [PathWindowBridge](../src/Uniform2754IncompletePathWindowBridge.lean) uses the stored levels to discharge the remaining comparison of heights. It takes the level table identity and one comparison of packed heights per date.

### Virtual seed

[WaveSeed](../src/Uniform2754IncompleteWaveSeed.lean) names `SeedChecks`. For all k,h with k+h ≤ 28 compare the unmarked terminal value starting with k specified centers and h further labels to `virt k h`. Both words use unpaid incoming centers, unit prices and `repairPrice`. There are **435 rational comparisons**, shared across rows. [WaveZero](../src/Uniform2754IncompleteWaveZero.lean) removes dependence on marked prices. [TerminalChainBill](../src/Uniform2754IncompleteTerminalChainBill.lean) allows the first word to start with an arbitrary disjoint set of centers.

[SeedRepair](../src/Uniform2754IncompleteSeedRepair.lean) identifies the unmarked repair polynomial with the exact count of layouts. [SeedGuard](../src/Uniform2754IncompleteSeedGuard.lean) recovers the merged guard invoice by multiplying by the factorial of the fresh guard count. [SeedTransform](../src/Uniform2754IncompleteSeedTransform.lean) sums the finite differences over subsets of the eight failed slots to recover the terminal charge for a fixed failure set.

[SeedCommute](../src/Uniform2754IncompleteSeedCommute.lean) moves the repair sum past the second word. [SeedMaskSum](../src/Uniform2754IncompleteSeedMaskSum.lean) then gives the joint terminal cost as a sum over two masks. Each word contributes its mass on failure sets containing the required mask. The [mask test](../tools/incomplete_seed_masks_check.py) checks all 65,536 pairs of failure sets and required masks.

[SeedBill](../src/Uniform2754IncompleteSeedBill.lean) identifies the factorial-scaled word cost with `table8` assuming the survivor formulas for words 9 and 10. [SeedSuffices](../src/Uniform2754IncompleteSeedSuffices.lean) uses the existing table certificate to recover all 435 bounds. [SeedMoment](../src/Uniform2754IncompleteSeedMoment.lean) reduces each survivor formula to equality of the single-word moments after averaging over targets.

[SeedClear](../src/Uniform2754IncompleteSeedClear.lean) shows that the bid test for a valid run agrees with containment of the required mask. [SeedFreq](../src/Uniform2754IncompleteSeedFreq.lean) averages over the compressed comparison distribution. [SeedRate](../src/Uniform2754IncompleteSeedRate.lean) recovers the rate of a single run for either word, including the cost of its direction bits.

[SeedParts](../src/Uniform2754IncompleteSeedParts.lean) sums the valid runs for incoming centers and fresh labels. [SeedMeans](../src/Uniform2754IncompleteSeedMeans.lean) computes both word moments by averaging over targets. [SeedCertified](../src/Uniform2754IncompleteSeedCertified.lean) proves `seedChecked` for all 435 pairs using these identities.

The [Python test](../tools/incomplete_wave_seed_check.py) checks the single-label mask weights, signed repair coefficients, factorial factors and denominator exponents. It does not evaluate the full 435 comparisons.

### Repair prices

[TerminalRho](../src/Uniform2754IncompleteTerminalRho.lean) proves the repair menu count bound for all terminal slots. The reference price `repairPrice m` is the natural-number value of `IncompleteSeedForm.rho m` cast to a nonnegative rational. For each distinct supplied price function ρ, `Enough ρ` asks for **28 comparisons**, one for each m from 1 through 28, that the reference price is at most ρ(m). Choosing the reference price itself discharges them by reflexivity. These comparisons are separate from the stored fold ceilings.
