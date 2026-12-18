# Late calculation in Lean

## Current mixed calculation

[Switch.fit](../src/Uniform2754ChainLateProofSwitch.lean) checks that the 936 [row ceilings](Uniform2754ChainPrefixProofSweep.csv) at threshold 100 sum to 870,209,284 ticks, or 829.896244 μG, and imply the late bound in [mixedTargets](../src/Uniform2754ChainPhysicalInvoiceMixed.lean) if every row comparison holds. Each tick is 2⁻²⁰ μG. The spreadsheet charges the entire increase of 5,771,837 ticks against the baseline. The individual comparisons are open.

[Linked](Uniform2754ChainPrefixProofLinked.lean) reduces each occurrence price to a starting average, given the physical payment, terminal prices, detailed and pooled transitions. [Canonical](../src/Uniform2754ChainPrefixProofCanonical.lean) supplies an exact expansion for every terminal payoff. [EndPrice](../src/Uniform2754ChainPrefixProofEndPrice.lean) averages the final partial block for each grid. [Cell](../src/Uniform2754ChainPrefixProofCell.lean) turns the conditional full block prices into natural sums with an explicit denominator, and [Unify](../src/Uniform2754ChainPrefixProofUnify.lean) evaluates the activation average from a packed product. All of these reductions are exact or already included in the estimate.

The [timing pilot](Uniform2754ChainPrefixProofGroup.py) and [tag pilot](Uniform2754ChainPrefixProofTag.py) only compare variants at width 16 and load 19. No shortcut from these pilots is included.

## Original reference

[The row theorem](../src/Uniform2754ChainLateProof.lean) gives the 824.391791 μG allowance from 936 comparisons. The sum of 864,437,447 ticks is kernel checked. The comparisons remain open. The [split](../src/Uniform2754ChainLateProofSplit.lean) is exact, with [support](../src/Uniform2754ChainLateProofZero.lean) restricting projection to 447 rows and incomplete histories to 156. These overlap in row indices and are disjoint in events.

## Geometry

[The count recurrence](../src/Uniform2754ChainLateProofCount.lean) uses all generations at the given height, an upper bound on the routes used by templates. The bound 11^30 prevents carries in base 2^112. [Extraction](../src/Uniform2754ChainLateProofDecode.lean) and [graph verification](../src/Uniform2754ChainLateProofGraph.lean) recover all degrees through 30 with one stored value per reached pair of endpoints. Every legal edge must point to an earlier entry with the required endpoints. Height 11 has 6,121 entries. [Profiles](../src/Uniform2754ChainLateProofProfiles.lean) certifies the template count bounds at heights 2 through 11 and the folded limit of 3,649 at height 5 for sizes 11 through 30. The independent interval sweep agrees on all 310 coefficients after removing the pair at degree two. Pricing starts at degree three.

## From history to moments

[The projection](../src/Uniform2754ChainLateProofDegree.lean) keeps every position up to size 11 or height 10. At height 11 and larger sizes it removes endpoint roles and takes a prescribed subset of size m−2. The subset depends only on the template. [The leaf estimate](../src/Uniform2754ChainLateProofExterior.lean) averages over remaining target directions before summing the earlier witnesses. [The moment theorem](../src/Uniform2754ChainLateProofMoment.lean) accepts a sum of positive prefix terms with one bound per degree. Its assumptions include exposure, prefix coverage, and prices for the selected assignments. Numerical upper evaluations and these assumptions remain to be verified, as do the separate ordered and incomplete components.

## Replay

Run the following in trade2755 to regenerate the numeric sources. The final command compares with deep_shapes.py. Run alias29_test.sh on the individual stems in import order. The metrics file records successful checks of current source hashes. A full contest replay remains separate.

```sh
python3 Uniform2754ChainLateProofGen.py
python3 Uniform2754ChainLateProofShapes.py 2 3 4 5 6 7 8 9 10 11
python3 Uniform2754ChainLateProofProfiles.py
```

## Earlier histories

[Full.price](../src/Uniform2754ChainLateProofFirst.lean) reduces the projected price to a cover of actual First histories and bounds on its degree moments. The First predicate now has the needed exposure proof. [Population.upper](../src/Uniform2754ChainLateProofPopulation.lean) handles released, untouched and centered labels through position 46. Use it only with exposure at the stated release times. [Full.fallback](../src/Uniform2754ChainLateProofUnconditional.lean) gives an unconditional alternative using first departures. It forgets earlier checks and can be very loose. The tighter prefix calculation is still required for the main range.

## From dated labels to the prefix sum

[datedOnce](../src/Uniform2754ChainLateProofDated.lean) takes the smaller of the displacement fee and the age bound separately for each label. It keeps the single exceptional factor on the subset using displacement. The other subset pays no exceptional multiplier. The fallback therefore uses an inequality in collapse.

[packedFromDates](../src/Uniform2754ChainLateProofPacked.lean) needs upper counts of active labels and of nonunit offsets younger than nine and ten. It clamps the three counts to the available slots. [Profile.ofCounts](../src/Uniform2754ChainLateProofProfileRank.lean) proves a simultaneous permutation for all degrees. [Profile.evaluate](../src/Uniform2754ChainLateProofProfile.lean) verifies the rational recurrence in pack_high_more0.cpp, including degree zero. [byProfile](../src/Uniform2754ChainLateProofProfileMass.lean) applies it to the averaged mass of each group, with the factor two and the initial scale explicit. A floating table alone does not instantiate this theorem. A covering family of actual histories and certified group masses are still required.

## Prepayment and retained labels

[Reserve.price](../src/Uniform2754ChainLateProofReserve.lean) moves each prepaid factor out of the degree sum just once, by bounding the product on an arbitrary subset by the product on all owners. [Reserve.windows](../src/Uniform2754ChainLateProofReserveWindows.lean) then counts only unpaid high rates. It needs three earlier blocks and the current partial block. The oldest block counts as recent for offsets zero and one. Its extra multiplier applies only at offset zero.

[premiumSelection](../src/Uniform2754ChainLateProofSelect.lean) selects a maximum fee in every nonempty block of exceptional departures. [leave_cost](../src/Uniform2754ChainLateProofPremium.lean) gives the exact product quotient when those selected labels are left unpaid. The [snapshots theorem](../src/Uniform2754ChainLateProofSnapshot.lean) accepts any retained subset with at most one owner per block. It uses the actual quotient in its grouped mass hypothesis and permits overestimates of the cohort counts. The next proof must supply the covering family and bound these grouped masses. No extra credit has been applied to the invoice.

[selectSchedule](../src/Uniform2754ChainLateProofSchedule.lean) chooses a direct witness when present and otherwise a pair for each earlier date of a real First history. [Logged.release](../src/Uniform2754ChainLateProofLogged.lean) proves that every such observed owner has a release offset from −4 to 4 at the specified time. At the last possible release only one owner can have oriented offset +1, even if several pairs and direct witnesses are present. This certificate concerns positions. Cylinder exposure and the sum of their masses require separate proofs.

## From the actual event to a finite sum

[lastLog](../src/Uniform2754ChainLateProofStop.lean) finds the last obligation on each label. It follows a return to the center until the next departure or the end. [recorded](../src/Uniform2754ChainLateProofRecord.lean) freezes only the observed direction prefix plus the ordinary digits. [replayAll](../src/Uniform2754ChainLateProofReplay.lean) verifies that any member of that product event serves all earlier dates. [regionCover](../src/Uniform2754ChainLateProofRegions.lean) selects one representative per distinct product event. Different events can overlap.

[inGrid](../src/Uniform2754ChainLateProofGrid.lean) checks the count limits for actual snapshots. [censusBound](../src/Uniform2754ChainLateProofCensus.lean) gives an unconditional inequality using the finite weighted census of these events. To replace the census with numbers, measured requires per-group upper bounds. The ledger still needs these, as well as the separate ordered and incomplete terms.

## Two ways to compute the weight

[regionFormula](../src/Uniform2754ChainLateProofRowLimit.lean) proves the exact factorization into the owner probability, the ordinary digit mass, one factor of 1/2 per observed direction, and the outstanding fee product. The same module proves fromProfiles for the late ledger. None of the ordered or incomplete terms are discarded.

[regroup](../src/Uniform2754ChainLateProofOverlap.lean) instead sums over actual draws and uses the stopping vector as the key. Records hitting one draw with equal stopping vectors must coincide. [sumBound](../src/Uniform2754ChainLateProofTally.lean) therefore allows an upper calculation using any covering menu of stopping vectors on each draw, weighted by their prepaid factors. The contribution is zero if any required earlier date lacks service. This is a reduction, with the numerical transfer still outstanding.

[Origins](../src/Uniform2754ChainLateProofOrigins.lean) fixes the stopping rule at the last logged obligation and proves that replay preserves the required witnesses. On a fixed draw the schedule now determines the record. [coverPlan](../src/Uniform2754ChainLateProofPlanCap.lean) bounds the sum using a covering set of schedules with a price bound for each. Both modules passed Lean. The size and cost of the covering set remain open, so the spreadsheet receives no savings from this step.

## Compressing schedules

For each label take the last logged date. Go backwards across the consecutive centered positions immediately before it, stopping after the last off-center position, or at zero. This start is the [run key](../src/Uniform2754ChainLateProofRun.lean). On one draw, moving the anchor inside that interval changes neither the end nor the product event. [uniqueStops and coverRun](../src/Uniform2754ChainLateProofRunCover.lean) allow a single price for all schedules with the same vector of starts.

[The possible starts](../src/Uniform2754ChainLateProofSparse.lean) are zero, a return to center after an off-center position, or a date supported by a direct observation or one side of a pair. [labelByPeriod](../src/Uniform2754ChainLateProofPeriods.lean) reconstructs the profile from the ends and a set of maximum premiums, including the current followers at the last date. [included](../src/Uniform2754ChainLateProofMenu.lean) verifies coverage with the actual masks and witness constraints. [censusMenu](../src/Uniform2754ChainLateProofMenuBill.lean) bounds the weighted census by an average over this finite menu. It leaves the numerical average open. Computing all draws literally would be impractical. The next step is to group draws by their paid observations and use rank sums within each block.

[menuCell and pricedCell](../src/Uniform2754ChainLateProofMenuCell.lean) insert this bound into every late cell, either directly or through a supplied numerical upper bound. The direct and incomplete terms stay separate.

[maskHit](../src/Uniform2754ChainLateProofRowMask.lean) identifies the exact direct-hit mask through the cut, including the required miss at the cut. The same proof covers a full block by taking the cut beyond the last slot. [rowHit](../src/Uniform2754ChainLateProofRowBid.lean) relates the stopped bids to the rank test. The rank average requires the same slot pattern across the varied digits. A statement for each fixed draw alone would not justify that average.

## Rank averaging

[shapeAt and rankBound](../src/Uniform2754ChainLateProofRowShape.lean) truncate the physical run at the actual stop. A stop strictly before the final boundary is off center. Thus it cannot split an ongoing centered run. One valid choice works across all rank values. [allRows](../src/Uniform2754ChainLateProofRowUnion.lean) factors the full rank average into a product over blocks. Within each block the sum is over a set of distinct masks. It admits several schedules for the same mask without multiplying its cost.

[simultaneous](../src/Uniform2754ChainLateProofSimultaneous.lean) gives that product for fixed physical paths and stopping times, for every collection of allowed masks. [rankCensus and rankedTally](../src/Uniform2754ChainLateProofExchange.lean) use an involution to insert a fresh rank average into the actual census, then sum over stopping vectors. The pricing hypotheses concern the path cover and the rank products. Cross-block mask combinations may be enlarged, which still needs a numerical cost test.

[physicalTally](../src/Uniform2754ChainLateProofGeometry.lean) constructs the set of possible ends from paths alone. It retains the direct geometry, both pair observations and the absence of any active visit at paired dates. It preserves the premium multiplier exactly for every retained label. [byPaths and pathCell](../src/Uniform2754ChainLateProofPathBill.lean) remove the rank hypotheses of rankedTally and apply the result to every late cell. This is an unconditional bound by a symbolic sum. The numerical task is to bound pathBill without enumerating all path tuples. A candidate implementation must include every permitted pathPlan or justify any further restrictions separately.

## Keeping the block boundaries

[assignLive, pendingIff and pairCount](../src/Uniform2754ChainLateProofPairDuty.lean) assign two distinct live labels to each pair obligation and carry the last slot of a block into its successor. [jointTally](../src/Uniform2754ChainLateProofJoint.lean) takes an image of entire mask sequences. Several schedules with the same sequence pay once. It does not require that the same schedule work for every choice of digits.

[jointCensus](../src/Uniform2754ChainLateProofDominance.lean) proves census ≤ jointBill ≤ pathBill for every profile with a positive load and a cut below 44. The first inequality covers the real records. The second proves the new sum cannot cost more than taking separate mask sets independently by block. jointFilter rejects any adjacent pair of masks needing more live labels than are available. jointPriceCell accepts a numerical upper directly. Neither inequality proves strict savings.

## Two boundary states at fixed paths and stops

[chainUpper](../src/Uniform2754ChainLateProofChain.lean) groups full patterns by their first remaining mask. [twoState](../src/Uniform2754ChainLateProofEdges.lean) uses a single bit to pass an outstanding pair to the next block. This bit is additional to the paths and end vector, which are fixed here. Each block has at most 16 masks per incoming bit. [tableBounds](../src/Uniform2754ChainLateProofTable.lean) puts the two-state price between the joint and independent prices. [tableCensus and tableCell](../src/Uniform2754ChainLateProofTableBill.lean) apply it to the original census and late rows. The covered sequence set can enlarge because several different physical schedules may realize adjacent transitions. The edge definition still quantifies over schedules.

## Removing schedule enumeration

[localTransfer](../src/Uniform2754ChainLateProofLocal.lean) replaces the schedule search by local filters on at most 16 masks per block and incoming bit. [supportByLabel](../src/Uniform2754ChainLateProofLabelEnds.lean) restricts the possible ends of each label independently. Nonzero ends must either follow a centered position or arise from a direct or paired observation. [localCensus](../src/Uniform2754ChainLateProofFree.lean) combines the two relaxations while preserving the profile and the maximum premium in each period. This branch bounds the original census. The comparison between tableBill and pathBill does not establish that localBill is as tight. No estimate has been booked for this relaxation.

## Repeated label types

[projectedCoreBound](../src/Uniform2754ChainLateProofCoreMean.lean) integrates a majorant that uses only the owning slot and the first 44 direction bits per draw. [wordAverage](../src/Uniform2754ChainLateProofFactor.lean) instead groups each possible single-label stop by a type. Its multiplicity is the number of distinct stops of this type for a given draw, so the mean need not be a probability. [histogramCensus](../src/Uniform2754ChainLateProofHistogram.lean) charges by the frequency vector. [factorialBound](../src/Uniform2754ChainLateProofFactorial.lean) bounds a frequency class by arranging its labels and then permuting labels within each type. A concrete use of this approach must supply a type map and a nonnegative majorant for the real cost of every eligible vector.

## Stops and capacity

[endingBound](../src/Uniform2754ChainLateProofEndRoles.lean) charges each off-center stop to one of at most one current direct role and two incoming pair roles. The filter applies separately at every date, including across a block boundary. [tightMultiset](../src/Uniform2754ChainLateProofTightCount.lean) carries this restriction into the multinomial bound. Its cost comparison is needed only on genuine endpoints. The type rates and the numerical upper bound for each histogram remain open. No savings are booked from this reduction alone.

[trafficSandwich](../src/Uniform2754ChainLateProofTraffic.lean) allows the pair test to use only labels that are still active. For each date the mask filter uses the active count, whether a direct observation is possible, whether a sibling is present, availability of each of the two pair roles and the number of off-center stops. [trafficMultiset](../src/Uniform2754ChainLateProofTrafficCount.lean) transports this tighter test into the census bound. This compresses the mask filter. The fee and digit cost still need their own data.

## Grouping by observations

The checked comparison now has four exact parts.

* [readTrafficEq and readSlot](../src/Uniform2754ChainLateProofSignal.lean) recover both active role counts and each digit cost from type frequencies. The latter groups factors inside the signed sum before cancellation.
* [readFee](../src/Uniform2754ChainLateProofFees.lean) divides the total fee product by the largest charge in each occupied paid block. Ties do not require a label order.
* [readProfile](../src/Uniform2754ChainLateProofTypeProfile.lean) recovers the output profile. It counts all stops in the recent windows, but counts each paid block only once for the other two coordinates.

These identities alone spend no margin. They do not certify that the weighted sum fits its forecast.

[groupedCensus](../src/Uniform2754ChainLateProofLabelPrice.lean) now supplies a concrete label map and the charge by frequency vector, including the verified profile test, discount, mask constraints and signed digit prices. Its right hand side contains no unknown majorant or rate hypothesis. It is an upper bound, since the mask filter admits additional cases and the frequency sum includes some endpoint combinations with no joint schedule. The expression is still too large to evaluate by enumerating labels. First reduce a label rate to the prefix up to its stop, then eliminate the repeated blocks before attempting a numerical replay.

## Single-label rates

[HeadBits](../src/Uniform2754ChainLateProofHeadBits.lean) connects groupedCensus to groupedCell. For one fixed target, labelRate is a probability because the label stores its stop, so any one draw can contribute at most once. The proof of prefixRate discards all turns after that stop. [Line](Uniform2754ChainLateProofLine.lean) numbers these prefixes by consecutive integers, with final site given by reduction modulo 2049.

[Tree](../src/Uniform2754ChainLateProofTree.lean) replaces complete paths with the probability of passing successive tests on the current site and turn. At each date the test may have a different witness for the same label. [Arc](../src/Uniform2754ChainLateProofArc.lean) recovers the block bids from those witnesses. [Recover](../src/Uniform2754ChainLateProofRecover.lean) proves rateExact by recovering the actual label, including its terminal fee, from those local tests. This equality applies to one label, without assuming that all labels jointly have a valid schedule.

Run `bash Uniform2754ChainLateProofIntervals.sh` to compare direct enumeration to a signed interval implementation for 12 cases through 22 steps and then size a 44-step sample. These programs count event and role histories, refining the terminal fee by exact endpoint. They omit the unused stop at zero. They do not compute the full price. At width 16, target owner 0 and turns 0xaced39ab379 the direct run stopped after step 32 at the two-million-state guard. The interval run matched through step 32 and reached 44 with 239,950 accepted histories before endpoint refinement. That support is still too large for a Cartesian product across labels.

[Intervals](../src/Uniform2754ChainLateProofIntervals.lean) proves the signed interval identity. Expanding both child bits doubles the base and length. Corrections require only the exceptional sites and their multiplicities, which follow from quotient and remainder by 2049. This proves the identity used in the counter. The C++ run is an independent sizing experiment.

## Combining rate calculations

[convolutionCensus](../src/Uniform2754ChainLateProofConvolution.lean) accumulates companions one at a time with their exact route rates. [tensorCensus](../src/Uniform2754ChainLateProofSeparable.lean) evaluates sums of products using powers of one-label sums. The outer coefficients may have either sign. An upper comparison has to hold after combining the signed terms.

[peelSlot](../src/Uniform2754ChainLateProofPeel.lean) takes a single block out of the convolution by applying its signed mask test to the label weights. An arbitrary remaining function of all frequencies stays inside that calculation. [peelPresent](../src/Uniform2754ChainLateProofGates.lean) treats presence by subtracting absence. [verdictEq](../src/Uniform2754ChainLateProofSummaries.lean) uses a finite set of capped counters, retaining one more stop than the allowed capacity so overflow cannot look like equality. [oneBlock](../src/Uniform2754ChainLateProofPanel.lean) combines this mask test with the digit cost.

[rollCensus and rollSlot](../src/Uniform2754ChainLateProofRoll.lean) move the raw fees into the individual rates, retain the selected maximum discount in the final calculation, and carry the remaining joint function to the next slot. A direct expansion of every signed term would still be enormous. Verification of the identities alone does not establish numerical feasibility.

[Bundle](../src/Uniform2754ChainLateProofBundle.lean) provides startFold, foldNext and foldEnd. It combines four recent stop counts and the set of charged block and fee pairs with each block mask's finite counters. This is an exact transfer of the grouped upper expression. It does not bound the number of reachable combined states.

## Price priorities

The 936 archived rows in Uniform2754ChainRimPostLagLate.csv allocate about 824 μG to the ordered terms and only about 0.337 μG to projection plus 0.0015 μG to incomplete terms. The step 36 alternative adds a separate 3.051477 μG. Prioritize the common ordered prefix before pursuing small improvements to projection. The ordered calculation needs absolute release distance as well as fee. OrderedProofCensus supplies the refinement with five distance classes.

## Reusing the block calculation

[Activation](../src/Uniform2754ChainPrefixProofActivation.lean) replaces the sum over individual entry decisions with a list of pairs of rates. The coefficient at (a,l) is exactly the weight for a early entries and l late entries. The factors commute. [Bound](../src/Uniform2754ChainPrefixProofBound.lean) permits pointwise increases to nonnegative rates with any nonnegative continuation. [Pile](../src/Uniform2754ChainPrefixProofPile.lean) reduces a cohort with one possible exception to one premium rate and repeated regular rates.

[Partition](../src/Uniform2754ChainPrefixProofPartition.lean) fills any spare age-three positions with older companions. [Age](../src/Uniform2754ChainPrefixProofAge.lean) and [Group](../src/Uniform2754ChainPrefixProofGroup.lean) check that this can only increase the rates. [Combine](../src/Uniform2754ChainPrefixProofCombine.lean) gives both entryPrice for a single coefficient and blockPrice for the full charge. [Word](Uniform2754ChainPrefixProofWord.lean) proves checkedRows, which satisfies the next-block requirement of Single.WordCheck using one grid per window. The final partial block remains a separate premise.

Scope matters. The existing Single.Describes proof uses mark4. The ordered numerical calculation also defers a radius-two payment when no radius-four mark is present. This requires at most one exceptional mark per age across both radii. The prior Restrict condition alone permits two distinct exceptional radii. The full stopped-path comparison, the mixed marking rule and its numerical replay are separate obligations. No credit is taken for these reductions.

## Mixed marking and the physical boundary

[Mark](../src/Uniform2754ChainPrefixProofMark.lean) defers the first radius-four choice when present and otherwise one radius-two choice. It proves the resulting unique-premium condition is preserved. [Shift](../src/Uniform2754ChainPrefixProofShift.lean) carries all counts and tags to the next window. [Blend](../src/Uniform2754ChainPrefixProofBlend.lean) uses the full row divided by four for any nonempty mask. At the empty mask it charges the thin row at tag zero and half of full minus thin at tag one. [WholeProof](../src/Uniform2754ChainPrefixProofWholeProof.lean) verifies this complete block update. [Chain](../src/Uniform2754ChainPrefixProofChain.lean) connects the entry table, update and initial binomial weights.

[Native](../src/Uniform2754ChainPrefixProofNative.lean) proves Mixed.Phys.nativeCost under three substantive premises for a specified deep event. Native.Paid bounds the remaining payment, last bounds its final partial block, and GridRows verifies the preceding complete blocks. The proof connects directly through packages and ranks. The full label-history census can be bypassed where the event fits this interface. The numerical prices, actual event comparison and end-to-end replay remain open.

The instrumented C++ run in [Sizing](Uniform2754ChainPrefixProofSizing.py) counts 125,580,312 retained states, 8,143,535,617 activation terms, 330,475,612 combined kernel calls and 13,535,920,177 contributions over 780 width/load/block combinations. These are operations in the floating-point reference with its existing threshold. The [tail lemma](../src/Uniform2754ChainPrefixProofTail.lean) permits replacing high arrival counts with a geometric bound given a price envelope. No truncation is yet booked.

## Shared terminal calculation

[Idle](../src/Uniform2754ChainPrefixProofIdle.lean) removes the idle multiplicity from the price and factors out the number engaged. [Wide](../src/Uniform2754ChainPrefixProofWide.lean) allows a single evaluation grid up to N to cover every load at most N for both retained and pooled states. [Series](../src/Uniform2754ChainPrefixProofSeries.lean) contracts a mask-independent invoice against coefficients for the final number of continuing companions. It requires a polynomial identity on N+1 points. The detailed states also need to distinguish an empty marker set. The numerical identity checks and final receipts remain outstanding.

## Integer terminal inputs

Lean now proves that splitting by the presence of a marker and using a separate integer invoice in each case suffices. [ShortCount](../src/Uniform2754ChainPrefixProofShortCount.lean) and [ShortTerm](../src/Uniform2754ChainPrefixProofShortTerm.lean) remove the inner rational products. [ProfileInt](../src/Uniform2754ChainPrefixProofProfileInt.lean) handles the signs and scaling. [Balance](../src/Uniform2754ChainPrefixProofBalance.lean) reduces the remaining polynomial identities to a magnitude check and digit comparisons for both signs. [EndCharge](../src/Uniform2754ChainPrefixProofEndCharge.lean) and [LastPage](../src/Uniform2754ChainPrefixProofLastPage.lean) combine the resulting coefficients with integer invoices in both grids. The numerical library and invoice inequalities are still required.

The [936 matching rows](Uniform2754ChainPrefixProofMatched.csv) compare the threshold 100 reference with the proposed terminal prices before rounding. They cost 479.496385 μG against 828.746755 μG. The difference is excluded from the main price. See the Current tab from row 88 for the same data by date. A reduced set of tags may trade some of this projected saving for fewer cases.

## Reduced tables and shared totals

[Badges](../src/Uniform2754ChainPrefixProofBadges.lean) permits elevating nonzero tags to the highest tier. [Compress](../src/Uniform2754ChainPrefixProofCompress.lean) checks that the new recurrence is an upper bound. [FinalCost](../src/Uniform2754ChainPrefixProofFinalCost.lean) proves the direct bound from a complete coefficient library and a date certificate, using both concrete invoice providers without a separate carry assumption.

[Aggregate](../src/Uniform2754ChainPrefixProofAggregate.lean) combines the twelve dates before charging each of 78 width and load pairs. Its overall comparison accepts any 78 targets whose sum fits the budget. The [trial ledger](Uniform2754ChainPrefixProofBadgeLedger.csv) uses the [numerical experiments](Uniform2754ChainOrderedProofNativeExperiments.md) and includes the other two branches, the omission allowance, the factor 1025/1024 and twelve reserve ticks per pair. Rebuild with Uniform2754ChainPrefixProofBadgeLedger.py from the adjacent inputs. With a cutoff of one million the trial costs 729.453149 μG, a reduction of 100.443095 μG. The trial is excluded from the main forecast.

Outstanding numerical work includes proving the library values, replaying the reduced recurrence against them, bounding projected and incomplete branches and accumulating the 78 actual charges. Prior date-by-date ceilings need not hold individually.

[Unconditional](../src/Uniform2754ChainPrefixProofUnconditional.lean) now proves the direct inequality for all twelve dates and every load in scope. Taking the positive part of each signed coefficient removes the need for a separate proof of its sign. The theorem Census.allNumerical gives the remaining test for the late price. The 78 sums must cover the direct upper bound plus the projected and incomplete contributions. Their combined allowance is 870,209,284 ticks. The last two contributions still need bounds on the underlying events.

[PacketStep](../src/Uniform2754ChainPrefixProofPacketStep.lean) proves the grouped full block update. It allows one matrix operation for several adjacent inputs. The numerical replay remains open.

## Mixed cutoffs and exact calculation

[ShortJoint](../src/Uniform2754ChainPrefixProofShortJoint.lean) encodes several input counts in one integer. The inner radix stores the outgoing count. The outer radix separates input counts. Both are proved large enough by bounding the value at one. [ShortLibrary](../src/Uniform2754ChainPrefixProofShortLibrary.lean) proves equality with the original table and reuses the same values across blocks 8 through 10. [PacketPrice](../src/Uniform2754ChainPrefixProofPacketPrice.lean) proves the grouped full block calculation returns the original result.

[Assembled](../src/Uniform2754ChainPrefixProofAssembled.lean) combines that calculation with the profile bound and the two possible incomplete dates. Its theorem combinedMixed still requires all 78 row inequalities. [MixOffer](../src/Uniform2754ChainPrefixProofMixOffer.lean) checks their proposed caps sum to 649,330,237 ticks out of 870,209,284. Only the arithmetic of the caps is settled. The gap is 210.646674 μG if the comparisons pass.

The mixed plan uses nine candidate cutoffs on each of 78 rows. [NativeMix](Uniform2754ChainOrderedProofNativeMix.csv) records the chosen cutoffs. Run Uniform2754ChainPrefixProofBadgeLedger.py before Uniform2754ChainPrefixProofMixOffer.py to regenerate the proposals. Threshold zero in the ledger identifies the mixed plan. The raw forecast of 618.306028 μG rises to 619.249570 μG after additional charges and rounding. The full calculation still uses its previous forecast.

## Partial blocks

[Triangle](../src/Uniform2754ChainPrefixProofTriangle.lean) proves that the retained part of the full update needs only the initial rows below the cutoff. The other part reuses the difference of two pooled sums. [FoldWord](../src/Uniform2754ChainPrefixProofFoldWord.lean) removes unused ranks from each partial block. [HeadCosts](../src/Uniform2754ChainPrefixProofHeadCosts.lean) certifies the first partial block table for all 29 counts and both incoming flags. [priceAtHead](../src/Uniform2754ChainPrefixProofHeadSkip.lean) handles the other cases with exact zeros and makes the result available for all three applicable dates. The arithmetic for the other three offsets remains open.

[Second](../src/Uniform2754ChainPrefixProofDoubleFull.lean) uses a two-position sum. [The six checks](../src/Uniform2754ChainPrefixProofDoubleCheck.lean) cover all 29 counts and both values of each of three flags. The peak was 9,972,105,216 bytes. [Third](../src/Uniform2754ChainPrefixProofThird.lean) uses a three-position sum with affine coefficients. [Fourth](../src/Uniform2754ChainPrefixProofLastCoeff.lean) reuses the full block table exactly. For the empty-mask part it takes channel 0 plus twice channel 1. Otherwise it uses channel 2.

[Sliced](../src/Uniform2754ChainPrefixProofSliced.lean) proves the four formulas equal the original library for every applicable date. [Fused](../src/Uniform2754ChainPrefixProofFused.lean) combines them into the final comparison. The theorem pricedTogether accepts two collections of upper bounds with a single joint budget of 870,209,284 ticks. Each entry sums over all twelve dates. The first covers direct cost. The second covers projection and incomplete cases. These comparisons and the efficient numerical evaluation are open.

## Sharing the twelve dates

[Ready](../src/Uniform2754ChainPrefixProofReady.lean) bounds each direct date using the certified terminal formula at the actual load. [Rep](../src/Uniform2754ChainPrefixProofRep.lean) reduces the full transition tables to representatives for block 0, the three widths of block 1, block 2 and block 8. [Larger](../src/Uniform2754ChainPrefixProofLarger.lean) allows the lookup table for any larger load to serve smaller loads. The row still uses the actual load for the count of available companions.

[Multi](../src/Uniform2754ChainPrefixProofMulti.lean) and [Crowd](../src/Uniform2754ChainPrefixProofCrowd.lean) combine a finite family of backward calculations. Each combined step adds the family size in integer units to each output before subsequent propagation. This covers the sum of the separate ceiling errors. [Aligned](../src/Uniform2754ChainPrefixProofAligned.lean) brings all twelve dates to the entrance of block 8, where the denominator is common. It then runs the first eight blocks only once. [PooledPrice](../src/Uniform2754ChainPrefixProofPooledPrice.lean) proves that the resulting 78 combined bounds and the residual bounds suffice under the same 870,209,284 tick limit. The numerical comparisons are outstanding.

[OpenEnd](../src/Uniform2754ChainPrefixProofOpenEnd.lean) proves that at either of the two incomplete dates the missing interval has length between one and the load. Its two sides have a regular assignment and their lengths sum to at most the load plus two. The bound on the interval length comes from the ordinary final two horizon checks. The next step is to price the regular assignments.

[ResidualSplit](../src/Uniform2754ChainPrefixProofResidualSplit.lean) selects zero projection dates through load 8, one at load 9, four at load 10 and eight above. At every load just two incomplete dates remain. [OpenPrice](../src/Uniform2754ChainPrefixProofOpenPrice.lean) sums the latter over positive widths up to the load. [OpenHit](../src/Uniform2754ChainPrefixProofOpenHit.lean) bounds the cost of assigned hits on both sides using a single factor of two for the entire selection. Summing over assignments and proving the numerical ceilings remain open.

[Universal](Uniform2754ChainPrefixProofUniversal.lean) checks the use of the same six full-block tables of degree 28 for each smaller load, for both detailed and pooled prices. [Sparse](../src/Uniform2754ChainPrefixProofSparse.lean) uses optional entries. A missing term with nonzero coefficient invalidates the computed amount. A zero coefficient requires no next entry.

## Detailed final step

The earlier [mixed cutoff](Uniform2754ChainOrderedProofNativeMix.csv) switches both the full step and the final charge to pooled pricing at the cutoff. In the checked readySheet formula the cutoff affects only the full step. [FineScan](Uniform2754ChainPrefixProofFineScan.py) recomputes all 78 rows with that distinction. Its [direct estimates](Uniform2754ChainPrefixProofFineScan.csv) total about 568.982 μG. Adding the unchanged projected and incomplete residuals with the same padding and rounding gives 597,560,240 ticks, or 569.877853 μG, a reduction of 49.371716 μG from the mixed plan. [DetailedOffer](../src/Uniform2754ChainPrefixProofDetailedOffer.lean) checks the arithmetic and gives the total conditional on the 78 row inequalities. No row savings enter the main forecast yet.

The integer trial uses these commands from this directory, with BASE set to the NativeBadges scratch directory and WORK to a writable scratch folder.

```sh
python3 -B Uniform2754ChainPrefixProofStates.py "$BASE" 3 6 > Uniform2754ChainPrefixProofStates.csv
c++ -O3 -std=c++17 -I/opt/homebrew/include Uniform2754ChainPrefixProofLow.cpp -o "$WORK/low"
for q in 3 6
do
  "$WORK/low" "$q" < "$BASE/ordinary.dat" > "$WORK/rates$q"
  python3 -B Uniform2754ChainOrderedProofNativeBatch.py export "$q"
done
python3 -B Uniform2754ChainPrefixProofLow.py "$WORK" 3 6
python3 -B Uniform2754ChainPrefixProofLowTrace.py "$WORK" 3 64
```

All six integer trials agree with the detailed terminal projection to within 1e-12 relative. The generated candidate rows are checked separately. [SparseRun](../src/Uniform2754ChainPrefixProofSparseRun.lean) checks each group of transitions, including omitted destinations. [SparsePrice](../src/Uniform2754ChainPrefixProofSparsePrice.lean) connects the final integer to the combined recurrence. [SparseFinish](../src/Uniform2754ChainPrefixProofSparseFinish.lean) accepts a verified deck, terminal and transition checks and a scalar comparison to bound the direct row. The initial and second backward equations for load 3 at width 64 have been checked. A full row also needs all intervening equations and both residual bounds.

### Load 3 replay

[Trace3U64Join](../src/Uniform2754ChainPrefixProofTrace3U64Join.lean) joins all twelve dates, the eight shared steps and the scalar comparison. Its direct charge is at most one tick assuming the middle and last coefficient tables. [DeckB4N3Ready](../src/Uniform2754ChainPrefixProofDeckB4N3Ready.lean) provides the middle table. The two incomplete dates are a separate charge. No forecast reduction is booked for a partial row.

[LowWidths](Uniform2754ChainPrefixProofLowWidths.py) emits width 16 and 32 inputs using the same proof structure. Pass the scratch directory from the integer trial. [LowQueue](Uniform2754ChainPrefixProofLowQueue.py) reads the generated u16.txt and u32.txt lists and runs modules as the local imports become available. A failed check is logged and independent checks continue. Review every “Needs attention” entry before using results.

### Width 64 and the two incomplete dates

[Trace3U64Direct](../src/Uniform2754ChainPrefixProofTrace3U64Direct.lean) now discharges both table obligations at load 3. The resulting bound of one tick holds for every precision parameter. [NativeQ3Ready](Uniform2754ChainOrderedProofNativeQ3Ready.lean) also exports all twelve terminal pages independently of the width.

[OpenCode](../src/Uniform2754ChainPrefixProofOpenCode.lean) identifies a regular assignment from its list of positions, repeat set and a permutation of the first owners. [OpenFixed](../src/Uniform2754ChainPrefixProofOpenFixed.lean) bounds a single such pattern. [OpenInvoice](../src/Uniform2754ChainPrefixProofOpenInvoice.lean) uses a covering catalog and a population bound to pay for one gap width. The current grouped theorem does not credit the extra cost of requiring repeated matches or filling the remaining gap. Both effects are material.

[OpenMinimum](../src/Uniform2754ChainPrefixProofOpenMinimum.lean) and [OpenTrail](../src/Uniform2754ChainPrefixProofOpenTrail.lean) avoid that computation at loads 3 through 5. For endpoint b between 1 and 2047, let u be its lowest set bit. The table sets P(0) to zero and P(b) to one plus the minimum over the preceding endpoints from max(0,b−2u−5) through b−1. Lean checks each hop in both orientations, and all final pairs at gap 1 through 5. Their total cost is at least eight while at most seven marks are available.

### Numerical experiment for larger loads

[OpenScan.cpp](Uniform2754ChainPrefixProofOpenScan.cpp) scans both sides by increasing endpoint, retaining the preceding endpoint for the strict two-step comparison. [OpenScan.py](Uniform2754ChainPrefixProofOpenScan.py) uses the unpruned prefix moments. Run the compiled executable into a text file and pass the NativeBadges scratch directory and that file to the Python script. Sum the three charge columns across all widths, loads, dates and gap lengths. The last column is a separate alternative.

The trial assigns a factor 1+x times the conditional participation probability in the form 1 + x·p for each possible reuse. It expands at most 3g+2 fresh opportunities and divides by (1+x)^(g+1). It assumes distinct participation by at least g+1 companions, a bound on return mass at both remaining depths using the last occurrence of each companion, and the old edge and alias factors. These need a joint proof. The transfer for one set of first appearances alone does not establish those assumptions. The seven trial values of x give 8.620 μG when selected separately for each cell. Using x=4 throughout costs 10.785 μG. Neither trial is a certified ledger entry.

[OpenZero](../src/Uniform2754ChainPrefixProofOpenZero.lean) now proves that the entire residual is zero for loads 3 through 5. [Trace3U64Total](../src/Uniform2754ChainPrefixProofTrace3U64Total.lean) completes the first full row of the 78 using both the direct bound and the zero residual. The total is at most one tick against the original allowance of thirteen. The Current worksheet replaces the corresponding estimate in the detailed scenario.

### Load six and shared coefficients

[OpenWeighted](../src/Uniform2754ChainPrefixProofOpenWeighted.lean) charges two units per mark except on layer 10, where it charges one. [OpenWeightedTrail](../src/Uniform2754ChainPrefixProofOpenWeightedTrail.lean) shows that the two stretches cost at least 16 together. With at most eight marks equality requires all eight to avoid layer 10, the only layer allowing repeated labels. Eight distinct labels cannot fit at load six. [OpenSix](../src/Uniform2754ChainPrefixProofOpenSix.lean) closes the residual through that load.

[IndexDocket](../src/Uniform2754ChainPrefixProofIndexDocket.lean) allows each transition to use a checked lookup in a shared table at higher degree. [IndexPilot](../src/Uniform2754ChainPrefixProofIndexPilot.lean) checks the initial load-six transition at width 16. Full pricing still requires the other transitions and terminal tables.

### First complete load and rounded target

All three load-three rows now have direct Lean prices including the residual. [Width 16](../src/Uniform2754ChainPrefixProofTrace3U16Total.lean) uses 78 ticks, [width 32](../src/Uniform2754ChainPrefixProofTrace3U32Total.lean) uses 6 and [width 64](../src/Uniform2754ChainPrefixProofTrace3U64Total.lean) uses 1. One tick is 2⁻²⁰ μG. Their sum replaces the previous 121-tick scenario estimate. The main workbook still reserves the original late allowance until the other 75 rows and the shared residual are covered.

[RoundedOffer](Uniform2754ChainPrefixProofRoundedOffer.lean) checks the sum of 78 proposed direct ceilings at 647,060,628 ticks, or 617.085102081 μG. The sum alone does not certify the individual ceilings. [RoundedFinish](../src/Uniform2754ChainPrefixProofRaisedFinish.lean) connects the terminal rounding rule to the ordered calculation. [IndexSecond](../src/Uniform2754ChainPrefixProofIndexSecond.lean) checks the 56 inputs for the second load-six transition. [IndexSlice](../src/Uniform2754ChainPrefixProofIndexSlice.lean) permits separate verification of contiguous subsets of larger tables.

A simplified diagnostic using at most (3g+2)/(2048 >> j) per prior mark and tilt 4 gives 21.120903 μG. Discarding the two-step test instead gives 2,587.91 μG even with the tighter participation estimate. The two-step test stays in the proposed proof. These are numerical experiments and no residual savings enter the ledger.

## 16 December, 04:11 PST

[OpenGapBound](../src/Uniform2754ChainPrefixProofOpenGapBound.lean) proves the fixed-gap price for dates 32 and 33. There must be at least g + 1 distinct final occupants. Count a previously used name once, even if it could occupy several sites. For the remaining names, charge distinct assignments to the chosen sites. Weight subsets by powers of four and divide by 5^(g+1). The proof uses the two possible remaining heights.

[OpenFee](../src/Uniform2754ChainPrefixProofOpenFee.lean) increases the site count to 3g + 2, replaces each latest occurrence by a distinct tile, and includes every other tile at a factor of at least one. [OpenTileGroup](../src/Uniform2754ChainPrefixProofOpenTileGroup.lean) sums the resulting bound over names. It keeps the gap position, split length, tile list and repeated tiles fixed. The fresh assignments increase the ordered degree by their count. [OpenBoundary](../src/Uniform2754ChainPrefixProofOpenBoundary.lean) reconstructs the pattern from these boundary data. The next obligation is to justify the enumeration and sum over all boundaries. The wider numerical diagnostic in this model is about 28.68 μG. The narrower diagnostic used a saving on the second remaining layer which this proof does not use. Neither numerical estimate is a verified residual.

The workbook terminal scenario now uses rounded inputs at loads 5 and 6 with a last detailed step at block 4 and 6 respectively, numbered from zero. To reproduce the trial, run Uniform2754ChainPrefixProofStates.py with the NativeBadges scratch directory and --middle. This sets the cap to powers of ten with exponents (24,28,40) at load 5 and (19,24,40) at load 6 in width order. Then run Uniform2754ChainPrefixProofMiddle.py with the integer rates directory, load and resulting state CSV. The three ceilings in ticks are (3870819,596996,8515) and (8189112,2774833,109062). These are integer checks pending Lean replay. The full load 4 proof still needs the final joins. Simple4U16B7 passed at 13,114,425,344 bytes, so schedule with a light partner.

## 16 December, 04:22 PST

Both shared decks through degree 6 now pass. Simple4U16Total closes the width-16 load-4 row at 745299 ticks. This is the fourth complete late row. Middle5U16 has a checked opening and its first two transitions pass.

The bound [boundaryBill](../src/Uniform2754ChainPrefixProofOpenStencil.lean) takes an exhaustive finite set of boundaries and the prior moment bounds. [OpenFinite](../src/Uniform2754ChainPrefixProofOpenFinite.lean) proves that degrees beyond the load contribute zero. [OpenFlagged](../src/Uniform2754ChainPrefixProofOpenFlagged.lean) bounds each repeated name by an edge factor on the first visit and a return factor on the second. [OpenScalar](../src/Uniform2754ChainPrefixProofOpenScalar.lean) sums the products over every subset of repeated tiles. This permits an ordinary scalar path recurrence with a geometric envelope of ratio 1/134 in the number of first visits.

For the numerical comparison, pass the NativeBadges input directory and an existing scratch directory to Uniform2754ChainPrefixProofOpenScalar.py. Compile the sibling C++17 source and feed it env.csv from that directory for the aggregate envelope (55.291663 μG), or env2.csv for envelopes taken before combining contexts (87.470447 μG). Both scans depend on retaining the two-step condition in each side walk. These figures are alternatives to the earlier 28.684418 μG wider scan, not additive. The aggregate version requires a common family of walks across contexts. Neither has been credited as a Lean charge. The next proofs cover the path enumeration and the recurrence certificates.

## 16 December, 04:35 PST

Load 4 widths 16 and 32 now pass including their row totals. The independent load 5 width 16 replay passes the opening and all eight transitions. The ending dates and assembled price are still open. The recurrence in [FootprintRoll](Uniform2754ChainFootprintRoll.md) comes from AmineKhaldi/uniform2754-ch15 at b1c48bb7. Its two sample openings and both general checks pass with full imports. The width-16 load-4 final recurrence wrapper needs a separate memory check.

[OpenCharge](../src/Uniform2754ChainPrefixProofOpenCharge.lean) proves the shared scalar calculation given the local moments, geometric envelope and side certificates. [OpenAllDays](../src/Uniform2754ChainPrefixProofOpenAllDays.lean) supplies the same boundary set for every load up to 28. [OpenScalarBound](Uniform2754ChainPrefixProofOpenScalarBound.lean) handles the alternative with separate local envelopes. Neither version has certified the numerical side tables. The forward recurrence is being connected to avoid recomputing a separate table for each endpoint.

The threshold-4 calculation in Uniform2754ChainOrderedProofNativeAfter4.csv costs 7.033838 μG above the rounded reference across the higher loads. With the earlier pooling for loads 4 through 6, the forecast before residuals is 670571973 ticks. This remains a scenario pending verification.


## 16 December, 04:40 PST

The scans now use 48/u on an outer tile, where u is 2^(10−j). The span in GapEdges.edge is u/2. Earlier scans used 24/u, which made the displayed estimates too small. The corrected shared scalar calculation is 55.291663 μG. Compile Uniform2754ChainPrefixProofOpenInteger.cpp with C++17, write stdout to rounded_sides.txt alongside the two envelope inputs and pass that directory to Uniform2754ChainPrefixProofOpenInteger.py. Rounding each accumulated prefix up to a multiple of 2^−80 adds less than 0.000000001 μG in the shared diagnostic. The input moments are estimates. Lean has proved the reduction to the two side bounds in OpenCharge. Verifying the numerical side bounds remains open.

The full load 4 width 16 price now also passes via RollFour. AmineKhaldi's RollFast and RollFive at ea8846e9 pass under full imports. The latter reconstructs the load 5 width 16 result from the saved fifth page.

## 16 December, 04:54 PST

AmineKhaldi's shared recurrence at 80f057f5 passes with full imports. For load 6, width 16, the local [reduced input](../src/Uniform2754ChainPrefixProofLeanOnly6U16.lean) also passes fromSix after removing v0 through v6. This module shrinks from 377,617 to 71,542 bytes excluding the reusable recurrence. Lean reconstructs the same opening value from the 56 entries at v7. The switch pages, rate decks and later pages remain. The check took 30.86 CPU seconds, 46.05 wall seconds, 12,432,965,632 bytes peak. This exceeds the 11 GiB scheduling preference. The original full-import sample took 30.76 CPU seconds. Both samples run the recurrence. Neither is a timing of the original per-page audits.

The remaining checks of v7 and the later pages are separate. No reduction against the projected submission size is booked here because its partial roots do not include the full set of literal prefix pages.
