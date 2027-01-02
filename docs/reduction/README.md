# Reduction notes

These are paper arguments for the security bound. Each row says which
part has been reproduced. A reproduction checks the stated finite
calculation. The open hypotheses in the notes still need proofs.
See [the project checklist](../CHECKLIST.md) for integration status.

| Note | Status | What to check |
|---|---|---|
| [Candidate obligations](CandidateObligations.md) | Paper, one author; the row partition cross-checked against main. 25 December. | The ordered list for the candidate ledger at K = 5713. Start with the pinned block charge and the common receipt. |
| [Keygen tie refinement](KeygenTieRefinement.md) | Approach and estimate, one author, unrefereed. 28 December. | The transition table of §2 against `generators/ht3_image_2752.py`, and points 1–4 (fuel, twin flag, label, packets) before any Lean. |
| [Give-up fields](GiveUpFields.md) | Statements read, not proved. 26 December. | The assumptions of `CandidateJob` in `Uniform2752GiveUpRates.lean`, one row each, with the corresponding module of the 2,753 proof. |
| [Paid loop: what is left](PaidFacts2.md) | Statements read, not proved. 26 December. | The four assumptions left by `Uniform2752PaidBridge.lean` (`ready_tape`, `empty`, `stop`, `paid`) and where each would come from; `paths` and `initial` are outside it. |
| [State](Uniform2754WorkerThreeState.md) | Paper, unrefereed. Status and open inputs. | Start with the service simulation and reference transfer. Includes the original checklist and updated fee calculation. |
| [Machine transfer](Uniform2754WorkerThreeMachine.md) | Paper, unrefereed. | Transfer the 2,752-byte experiment at the original Q. Check the key filter, the sign trace, the counted verification and the optional block test. |
| [Adjusted payment](Uniform2754WorkerThreeAdjusted.md) | Paper, unrefereed. | Construct the retained fee on each source and tape. Charge uncovered wins after trimming and supply the P comparison under the stated mean bounds. |
| [Dependencies](Uniform2754WorkerThreeDependencies.md) | Paper, unrefereed. Arithmetic reproduced. | Check the sampled proof, the size comparison and the horizon split. Check both pools and the original caps under the updated conditional prices. |
| [Quiet helpers](Uniform2754WorkerThreeQuiet.md) | Paper, unrefereed. Reproduced the guard example. | Prove the survivor bound and the terminal Product inequality with a fixed four-bit prefix. |
| [Warm](Uniform2754WorkerThreeWarm.md) | Paper, unrefereed. Integer checks reproduced. | Prove the no-ticket rate on physical histories. Check the idle-owner counterexample, the required rebuild and the cut-26 bound with the natural deck. |
| [Moments](Uniform2754WorkerThreeMoments.md) | Paper, unrefereed. Reproduced through degree 28. | Evaluate the signed slot recurrence, rank polynomials and terminal differences for all 159 entries. |
| [Product events](Uniform2754WorkerThreeProductEvents.md) | Paper, unrefereed. Replayed 524,544 four-slot cases. | Derive the ordinary one-row law, the actual exponent and its send correction. |
| [Three thresholds on 33 ordinary cells](Uniform2754WorkerThreeTargets.md) | Conditional paper proof, unrefereed. [99 rational targets and replay](scripts/Uniform2754WorkerThreeTargets.py) reproduced. | Give one scalar root per cell and the three column bounds, conditional on the physical inequalities. |
| [Six](Uniform2754WorkerThreeSix.md) | Paper, unrefereed. All 24 stage prices reproduced. | Check the direct rank sum, the 8,358 seed and 57,456 transition inequalities, the 144 warm book bins and the load-six sum. |
| [Product root](Uniform2754WorkerThreeProductRoot.md) | Paper, unrefereed. Uses the depth-four site weights. | Derive the site and route shares, the scalar root law and the lane normalization for both widths. |
| [Menu](Uniform2754WorkerThreeMenu.md) | Paper, unrefereed. All 216 comparisons reproduced. | Bound the 54 menu entries for the specified guide, final rank catalogue and terminal reads. |
| [One bound for all six prefix steps](Uniform2754WorkerThreeWalkGuard.md) | Paper, refereed 27 Dec (§3.2 pairing and trim checked against the Lean; no error). [29 seed and 116 cube inequalities](scripts/Uniform2754WorkerThreeWalkGuard.py) reproduced. | Proves `Check` and `ready` for all thresholds through load 28. The subtotal prices remain separate. |
| [Product grids](Uniform2754WorkerThreeProductBand.md) | Paper, unrefereed. Replayed both grids at all 40 Product cells. | Check the terminal histograms and show the clipping orders agree on lanes 0 through 18 at each root. |
| [Walk](Uniform2754WorkerThreeWalk.md) | Paper, unrefereed. All 168 stage prices reproduced. | Retain the tagged window, select each final word and bound loads 3–9 by 0.036608571 µG. |
| [Product steps](Uniform2754WorkerThreeProductSteps.md) | Paper, unrefereed. Reproduced 5,863 rows and checked two banks. | Derive the detailed recurrence on physical histories, including all refunds, first discard, chord and clipping. |
| [Spill](Uniform2754WorkerThreeSpill.md) | Paper, unrefereed. Reproduced 72 stage prices and 828 transfer checks. | Apply separate upward roundings to carry and spill. Bound loads 10–12 by 0.833798375 µG. |
| [One-block rank bound](Uniform2754WorkerThreeRankStep.md) | Paper. §3 refereed 27 Dec; the send exponent of §1.1 added after it. [201,075 prefix tests](scripts/Uniform2754WorkerThreeRankStep.py) reproduced. | Compare the active roster sum with the shared bank for every nonnegative decreasing continuation. |
| [High regions](Uniform2754WorkerThreeHighWalk.md) | Paper, unrefereed. Reproduced 168 stage prices. | Pair the high rows and propagate upper bounds. Loads 13–19 cost at most 29.230677762 µG. |
| [Last walk](Uniform2754WorkerThreeLastWalk.md) | Paper, unrefereed. Reproduced 216 more stage prices and 4,050 carry checks. Measured Check rows and estimated Stream source size at loads 19–28. | Check loads 20–28 and add all 624 prices. Natural terminal ≤103.713903664 µG. Warm conditions still apply to the posted price. |
| [Product pairs](Uniform2754WorkerThreeProductPairs.md) | Paper, unrefereed. Reproduced 718 quota rows. | Bound late pairs against one terminal witness and derive the four block-3 shifts. |
| [Machine and extended reader](Uniform2754WorkerThreeMachineReader.md) | Conditional paper proof, refereed 27 Dec, with the referee's points resolved in the correction (one domain D⁺ throughout; both reader bridges derived; full list of inputs). [Reader and arithmetic checks](scripts/Uniform2754WorkerThreeMachineReader.py) reproduced. | Use the actual counted probability, four initial reads and the same installed law through verification. Lists the local image arguments and three numerical receipts for the 2,752-byte security statement. |
| [Trace](Uniform2754WorkerThreeTrace.md) | Paper, unrefereed. Arithmetic and finite examples reproduced. | Check the law within each class, the order of the averages, the timing of the charges and the uncovered events. |
| [Product scalar continuation](Uniform2754WorkerThreeProductScalar.md) | Paper, unrefereed. Reproduced 2,204 survivor rows and 75,648 radii. | Bound the large roots and first discard. Check the full radii, including degrees above four. |
| [History](Uniform2754WorkerThreeHistory.md) | Paper, unrefereed. Reproduced 2,848 rate bounds and 11,260 pin configurations. | Check the conditioning at the last observation, the distinct owners of exceptional days and the adjacent-day dependence. The combined block price remains open. |
| [Earlier answers](Uniform2754WorkerThreeAnswers.md) | Paper, unrefereed. Reproduced 3,560 rate rows and three sharp examples. | Check which rates survive a previous Immediate query and when to charge the pair and later event together. |
| [Same cell](Uniform2754WorkerThreeSameCell.md) | Paper, unrefereed. Both inequalities reproduced. | See why using the original history can underpay a four-day block and how another admissible history covers this instance. |
| [One physical repair price](Uniform2754WorkerThreeRepair.md) | Conditional paper proof, refereed 27 Dec: no refutation, arithmetic checked. Conditional on LocalFour §4 (direct bands), the carried witness prices, and the walk totals for loads 6–28, as listed in the note. [Ledger and replay checks](scripts/Uniform2754WorkerThreeRepair.py) reproduced; the script needs commits 1ecf9bd5 and fdc99f47, from public branches outside main. | Bound the same repair in both ordinary columns. The three paid terminal rows give 9,622.938094936 µG. An integer test also covers coarser estimates. |
| [Two days](Uniform2754WorkerThreeTwoDays.md) | Paper, unrefereed. Reproduced 791,120 integer comparisons through load 28 and 111,600 more at 29. | Compare two adjacent free days directly with the abstract transition for every increasing exit value. Check the shared rank outcomes and the continuation restriction. |
| [Free block](Uniform2754WorkerThreeFreeBlock.md) | Paper, unrefereed. Reproduced 1,974,635,520 integer comparisons through load 28 and 393,903,360 more at 29. | Check three fully active days with fixed ranks and four with fresh middle words. The exit value may depend on the center count. |
| [Onset](Uniform2754WorkerThreeOnset.md) | Paper, unrefereed. Reproduced the exact example and 29 last-day inequalities. | Check two additional payments that suffice for the first active block in the free prefix. |
| [Turn](Uniform2754WorkerThreeTurn.md) | Paper, unrefereed. Reproduced 98,256 short pin cases and 2,564 rate bounds. | Check when a lag-ten pair can resolve the next day or add a center. The proposed continuation payments still need proof. |
| [Release](Uniform2754WorkerThreeRelease.md) | Paper, unrefereed. Reproduced 24,572 pin cases, 4,495 label bounds and 12 rank bounds. | Defer the assignment until eleven turns before a pin. Bound the forced departure of an initially centered owner under explicit conditions on the remaining histories. |
| [Reset](Uniform2754WorkerThreeReset.md) | Paper, unrefereed. Reproduced 4,025 rate bounds and the 1/512 example. | Count after a disclosed alternate site. Allow up to two prescribed turns and the preceding block's last cut. |
| [Entrants](Uniform2754WorkerThreeEntrants.md) | Paper, unrefereed. Reproduced 524,544 paths, 3,360 day masks and 195 joint rank factors. | Account for multiple forced departures and a preceding alternate supplied by an entrant. The residual comparison is conditional. |
| [Carry](Uniform2754WorkerThreeCarry.md) | Paper, unrefereed. Reproduced 2,369,441,600 thresholds and 930 one-day checks. | Pay for one extra center on a final pair in a free block. Check the two-day fee condition and the limits of the one-step coupling. |
| [Padding](Uniform2754WorkerThreePadding.md) | Paper, unrefereed. Reproduced 24,576 coupled atoms and 35,930 residual counts. | Bound the ordinary abstract row after removing helpers, including the case with 15 centers after a clipped entry of 16. |
| [Cut](Uniform2754WorkerThreeCut.md) | Paper, unrefereed. Reproduced 24,572 pin geometries and 81,640 label counts. | Bound off-center contributions at an interior cut. Charge the later grant and pair costs without multiplying two uses of one site. |
| [All three named labels can start in C](Uniform2754WorkerThreeNamed.md) | Paper, unrefereed. [One simultaneous history and 195,328 suffixes](scripts/Uniform2754WorkerThreeNamed.py) checked. | Prove the far, middle and encoded near charges from one site at 29. |
| [Refined factors](Uniform2754WorkerThreeFactors.md) | Paper, unrefereed. Reproduced 40 conditional histories. | Bound each physical continuation with joint pins and earlier answers. Check a price by clipped exit count, with an exact terminal calculation. |
| [Witness](Uniform2754WorkerThreeWitness.md) | Paper, unrefereed. Includes direct checks of the count and an exact two-day exception. | Sum ordered witnesses without rejecting other candidates. Check the one-center shift, the exit jump condition and the first active block. |
| [Incoming](Uniform2754WorkerThreeIncoming.md) | Paper, unrefereed. Reproduced 3,394,028,800 block thresholds. | Use the extra center for a chosen last pair. Keep the two turns together when a direct grant or another pair suffices on the next day. |
| [Pending sites](Uniform2754WorkerThreePending.md) | Paper, unrefereed. Checked 300,000 local comparisons and eight full-ring examples. | Project sides and joint pins onto actual histories. Carry every unfinished child through the next boundary and guard. |
| [Four retained layers](Uniform2754WorkerThreeFourReceipt.md) | Paper, unrefereed. Reproduced 26 direct rows. | Combine the repaired pair rate with the terminal continuation. The installed model and the terminal rows need certification. |
| [Physical four](Uniform2754WorkerThreePhysicalFour.md) | Paper, unrefereed. Replayed both sums. | Apply `lowBill exactValid` to the common retained sum and construct `ClosedHigh.Screened` with the original rates. Direct and terminal proof dependencies remain. |
| [Local four](Uniform2754WorkerThreeLocalFour.md) | Paper, refereed (sound; the Lean port needs `Warm.basicLaw` and about ten lemmas generalised over the fee). Replayed 17,811 assignments and 11,111 scaling identities. | Bound the same physical draw with a revised idle fee. Use the minimum of two row bounds to keep the original loss estimates. |
| [Shared leaves](Uniform2754WorkerThreeRefresh.md) | Paper, unrefereed. | Keep an unread shared leaf fresh until the bottom-up scan reaches it. Count the addresses locked by earlier reads. |
| [Mixed block](Uniform2754WorkerThreeMixed.md) | Paper, unrefereed. | Average a marker at the same target as the padded book. Keep the forbidden fee through overflow and add the single warm shifts. |
| [Mixed rows](Uniform2754WorkerThreeMixedRows.md) | Paper, unrefereed. Reproduced 5,565,024 exact coefficients. | Check ordinary, send and entry terms before the signed sum, including the last degree of an entrant. |
| [Pending sites](Uniform2754WorkerThreePending.md) | Paper, unrefereed. Checked 300,000 local comparisons and eight full-ring examples. | Project sides and joint pins onto actual histories. Carry every unfinished child through the next boundary and guard. |
| [Pins](Uniform2754WorkerThreePins.md) | Paper, unrefereed. Reproduced 28,672 early positions, 20,500 endpoint pairs and 3,066 right-edge outcomes. | Project the pin law onto distinct owners and see when the right endpoint's turn is forced. Keep pending tests on their conditional slices. |
| [First use at the cut at 12](Uniform2754WorkerThreeFirstUse.md) | Conditional paper proof. [Replay](scripts/Uniform2754WorkerThreeFirstUse.py) covers rows 0 through 10. | Price the first site of each cold label and average the three named roles on a common target. |
| [First use at the early restarts](Uniform2754WorkerThreeRestarts.md) | Conditional paper calculation. [Replay](scripts/Uniform2754WorkerThreeRestarts.py) covers 88 cells. | Keep the carrier turn and the extra marker date. Sixty-one cells still exceed booking. |
| [Return prices after a direct run](Uniform2754WorkerThreeUnitReturn.md) | Conditional paper proof. The [checker](scripts/Uniform2754WorkerThreeUnitReturn.py) verifies the return factor and within-row transfers. | All eight unaligned cells fit jointly on each row through 10. |
| [Two allocations for early restarts](Uniform2754WorkerThreeAllocation.md) | Conditional paper comparison. [Row and replay checks](scripts/Uniform2754WorkerThreeAllocation.py). | Sum covered cells before taking positive parts. |
| [Left endpoint](Uniform2754WorkerThreeLeft.md) | Paper, unrefereed. Checked 2,093,056 last-child cases. | Keep old clearances and last-day resolves together on the refined history. Derive the three-atom price at heights through eight. |
| [Sampling](Uniform2754WorkerThreeSampling.md) | Paper, unrefereed. Finite example reproduced. | Construct a dispatch for the sampling law. Check the joint law, the tier bound and the leaf-label condition for replay. |
| [Late projection](Uniform2754WorkerThreeLateProjection.md) | Paper. Two readers agree on 447 prices and 50 plans. Lean build open. | Check the projected charge of 89,133,172 ticks and the combined E bound below 1,086.940226 µG. |
| [Threshold](Uniform2754WorkerThreeThreshold.md) | Paper, unrefereed. Interval arithmetic reproduced. | Compare the sufficient installed estimate with the necessary one for the physical comparison. |
| [Late direct](Uniform2754WorkerThreeLate.md) | Paper, unrefereed. All 66 direct numerators reproduced. | Check the common choice across four dates, the 12 small totals and the 665,816,948 tick direct bound for E. |
| [Late direct Lean plan](LateDirectPlan.md) | Lean on main (28 Dec): `LateDirectChecked`, 254 required modules, standard axioms. Notes LateDirect*.md, scripts late_direct_*.py. | Check the per-load rows against the direct bill; the weighted form keeps its loads 3 to 6 premise. |
| [D1 area schedule](Uniform2754WorkerThreeD1Schedule2752.md) | Paper and Python (28 Dec): 60 lanes, 1,464 sweeps and 7,504 path dots pass; forecast 32.698 μG at D = 2 for L = 7, 8 (relative comparison, no absolute cut tables); targets G = 541.13 μG. Lean instance open. | Check the lane table against Sw.Good and the forecast against the booked tail. |
| [Prefix fold](Uniform2754WorkerThreePrefixFold.md) | Paper; §§5–6 refereed 27 Dec (complete; quote = V_π checked on 26 ≤ j ≤ 43, where degreeScale = 1; any reuse at 12 ≤ j ≤ 17 must keep the degreeScale^d factor). Transition and sample row tests reproduced. | Check the grouped recurrence, discard bound and conversion to moments. Section 7 lists the implementation checks. |
| [Combined receipt](Uniform2754WorkerThreeReceiptSum.md) | Conditional arithmetic. Reproduced both candidate grids. | Check the mean, regular and high bounds with the joint interior price and both heavy allowances at K = 5713. |
| [Deep](Uniform2754WorkerThreeDeep.md) | Paper, unrefereed. Price arithmetic reproduced. Some route lemmas are absent from main. | Check the use of Early and Guard in the sufficient test and the delta, terminal, selector, reserve and grouping hypotheses. |
| [Low bill](Uniform2754WorkerThreeLow.md) | Dependency proof on paper. | Trace items 6 and 8 through the exact rows and the sum over repeated helper uses. |
| [Three ordinary columns](Uniform2754WorkerThreeColumns.md) | Conditional paper proof, refereed 27 Dec: sound; the referee's zero-page correction is applied, and the guard premise is discharged. Open: rootCost, 12,936 inequalities on the 33 retained cells. [Integer replay](scripts/Uniform2754WorkerThreeColumns.py) of all 84 cells. | Use the public literals on 51 cells and one diagonal choice on the other 33. Check the three StoreUAC bounds and the alternative using all 40 Product cells. |
| [Partial](Uniform2754WorkerThreePartial.md) | Paper, unrefereed. Both menus reproduced. | Check the first appearances, longest gap and two-side calculation for all 622 incomplete events. |
| [Guard](Uniform2754WorkerThreeGuard.md) | Paper, unrefereed. Joint rows and prices reproduced. | Check the center count in the prefix proof and the inventory bound for H. The resulting condition on B is 861,162,770 ticks under the Deep hypotheses. |
| [Early](Uniform2754WorkerThreeEarly.md) | Paper, unrefereed. All 129 rows reproduced. | Check the original weights and the bound of 395,776,955 ticks on the full early sum B. |
| [Large](Uniform2754WorkerThreeLarge.md) | Paper, unrefereed. Direct bound for D at the original loads. | Check the terminal cap, guard contacts for j=34,35 and the 408 joint rows for the final eight dates. |
| [Unrestricted early and middle sums](Uniform2754WorkerThreeDeepFull.md) | Conditional paper bound, unrefereed. [Arithmetic replay](scripts/Uniform2754WorkerThreeDeepFull.py) for all 51 pairs. | With the trivial cover, check 388,974,387 ticks for `rest` and 9,278,169 for `hm`. Split one exit bracket and restrict the middle spill. |
| [Sites](Uniform2754WorkerThreeEarlySites.md) | Paper, unrefereed. Wave and geometry checks reproduced. | Check simultaneous contacts, reuse of a label and the guard columns. |
| [Sweep](Uniform2754WorkerThreeEarlySweep.md) | Paper, unrefereed. All 78 high-load rows reproduced. | Check the selection factors and elimination in order of increasing date. |
| [Lower descent from the HT0 draw](Uniform2754WorkerThreeLowerDescent.md) | Paper, unrefereed. | Recover ordered owner siblings and all lower fields and derive the helper event, conditional on the selected draw packet, aligned histories and stated first-read tests. |
| [Processed openings and the helper event](Uniform2754WorkerThreeOpeningGrant.md) | Paper, unrefereed. Local runs reproduced. | Identify the exact signed list, prove the lower closure equivalent to the P event, and give the inputs needed for a local grant, including failed payloads. |
| [Existing Lean for the T4 owed items](T4ExistingLean.md) | Referee list, read only. | Declarations on main that already state owed items of the T4 notes. |
| [Lower marks and repeated visits](Uniform2754WorkerThreeLowerInputs.md) | Paper, unrefereed. Local runs reproduced. | Prove owner stability for HT0, identify the 47 lower marks and nonce and count exactly the calls of a partial menu. Give the extra condition for the full auxiliary reader. |
| [Upper leaves and screened offers](Uniform2754WorkerThreeUpperInputs.md) | Paper. Local runs and [write sites](scripts/Uniform2754WorkerThreeUpperFrames.py) checked. | Verify the upper leaf marks, actual offer judge and repeatability at each fixed suffix. Lower inputs supplies HT0 owner stability under its entry assumptions. |
| [Selection in the sign image](Uniform2754WorkerThreeSelection.md) | Paper, unrefereed. Local runs reproduced. | On each successful tree return, identify the selected output among all examined entries at that site, including both passes and earlier discarded entries. Assumes effective leaf, menu and callback inputs. |
| [Using completeness to identify the public signing log](Uniform2754WorkerThreeIssueLog.md) | Paper, unrefereed. | Use the all-message premise in the fixed loss, count 380724 calls on either loaded image and identify actual issued openings under compatible masks at both walk lengths. |
| [Four local rows](Uniform2754WorkerThreeLocalRows.md) | Paper, unrefereed. Reproduced the six heap profiles and four scan margins. | Supply the failure bounds at each address under the first-pass execution premises. Include unsuccessful and never-visited owner searches. |
| [Secret-address reads on the player path](Uniform2754WorkerThreePlayerPath.md) | Paper, refereed 27 Dec (sound, conditional on the common key and replies, and on the q = Q−2 horizon; take the fJ term once, from Deep read §4.1). Two-coordinate count and boundary cases reproduced. | Bound the full event on kept wins. Pay first reads through the common prefix in row 6 of the posted reader. |
| [Paying for two or three linked public calls](Uniform2754WorkerThreeReaderLinks.md) | Paper, unrefereed. Rates and orders reproduced. | One counter pays ordered double leaves and the last three key requests. Other orders and a fresh intermediate match cost at most 6q·2^−256 together under the free-cell premises. |
| [Paying for a first inactive issue on the same reader](Uniform2754WorkerThreeLaunchPrice.md) | Paper, unrefereed. Arithmetic and finite example reproduced. | Project before conditioning on success. Use 3115008 internal reads per sign, with a middle hit for each lost place. Additional fixed loss below 2^−225 after bias given the mask laws. |
| [Serving the lower rows and assembling the issued string](Uniform2754WorkerThreeDeepRead.md) | Paper, unrefereed. Range and price checks reproduced. | Sample deep rows with both seed placements deferred. Pay first reads and recover all 180 fields at an active issue. Obtain the lower event given the HT0 word and carry. |
| [Upper sampling from completed calls](Uniform2754WorkerThreeUpperLaw.md) | Paper, refereed 27 Dec, with the referee's patch also checked. §4 is in Lean as Uniform2752MaskUpperWitness and Uniform2752MaskOwnerWitness. [Projection counts and finite partitions](scripts/Uniform2754WorkerThreeUpperLaw.py) checked. | Supply the upper law for the issued-leaf bound. Preserve the mask on every address and retain the four local loss bounds under the stated image premises. |
| [Sampling the actual owner search and its HT0 offers](Uniform2754WorkerThreePhysicalMenu.md) | Paper, unrefereed. Index and rate checks reproduced. | Condition on physical returns. Draw 46 labels per owner on successful blocks with distinct examined labels. Include owner joins and HT0 draws in replay and descent. |
| [Repeated menu labels at a first owner visit](Uniform2754WorkerThreeNonceRisk.md) | Paper, unrefereed. Constants and small example reproduced. | Bound repetitions even with all unary and half maps fixed, apart from one exceptional event. Count first owner launches before a genuine nonce request. |
| [Changing the row-two base without changing the owner selection](Uniform2754WorkerThreeRebase.md) | Paper, unrefereed. [Image checks](scripts/Uniform2754WorkerThreeRebase.py) reproduced. | Preserve the actual offer history at a zero reference bank. Physical status gives compatibility. Test auxiliary agreement at one representative. See §7 for nine cases including vetoes. |
| [Input fees and output tests for unframed requests](Uniform2754WorkerThreeReaderFees.md) | Paper, unrefereed. Arithmetic reproduced. | Derive the posted bound with a distinct fee and hit probability per request. Eight pairs at both endpoints, including the guard rate at row 45. |
| [Serving every local first read from a released view](Uniform2754WorkerThreeLocalRead.md) | Paper, unrefereed. | Middle inputs, fresh words and both lifts of an owner-root target at the existing reader price. The quarter input event, signed mean loss and physical alignment remain open. |
| [A signed comparison at the installed key](Uniform2754WorkerThreeJointLoss.md) | Paper, refereed 27 Dec (§4 algebra and the t-prefix sound, the gap is one scalar; five dependencies to make explicit; §6 open). [Arithmetic and finite cases](scripts/Uniform2754WorkerThreeJointLoss.py) reproduced. | One reader step covers the fixed deletion. Give the joint loss with credits, including the first inactive issue. Upper identification and verification activity remain open. |
| [Full replies conditional on an owner history](Uniform2754WorkerThreeReplayLaw.md) | Paper, unrefereed. | Partition successful blocks by the examined history. Draw full answers at the resulting packets and fresh tape words on other first reads. Includes owner roots and quarter pairs. |
| [Using the current opening for the route and the grant](Uniform2754WorkerThreeLookup.md) | Paper, unrefereed. | Store each processed lookup in the reader’s internal issue event. Erasure preserves the serviced history, tape indices and reader price. Use the actual ticket for routing and release, including absent payloads. |
| [From installed tables to kept wins at a fixed owner mask](Uniform2754WorkerThreeStatus.md) | Paper, unrefereed. | Partition by the success bits before choosing the services. Prove validity and the P comparison on that class. Reduce the leaf moment to a product at fixed exterior. Compatibility and the aggregate residual price remain open. |
| [Failure law at 2,752 bytes](Uniform2754WorkerThreeFailureScope.md) | Paper, unrefereed. [Judge and budget checks](scripts/Uniform2754WorkerThreeFailureScope.py) reproduced. | Define the installed mask, prove same-row stability and reuse the seven moment bounds. Four local failure estimates require the physical search links. |
| [Three costs at the 2,752-byte mask](Uniform2754WorkerThreeMaskCosts.md) | Paper, refereed 27 Dec (§§2–5 correct; `splitRisk` does not follow from a common-row bound; the §5.2 AdjustedFee identity checked). [Statement and number checks](scripts/Uniform2754WorkerThreeMaskCosts.py) reproduced for all seven pairs. | Price the reader, derive the weak bill and characterize the records fee. The physical comparison and aggregate loss remain open. |
| [From signer entry to an issued opening](Uniform2754WorkerThreeSignerVisit.md) | Paper. §§4–6 refereed 27 Dec for their uses in the machine reader argument. [Image checks](scripts/Uniform2754WorkerThreeSignerVisit.py) reproduced. | Derive the saved top, scan, retry and release data from a successful sign run, including the keygen result on the same table. Compare arbitrary visits by address. See §7 for two synthetic runs of all three programs. |
| [Signer slots and packing](Uniform2754WorkerThreeSignerSlots.md) | Paper, unrefereed. Arithmetic reproduced. | Follow a paid visit from the saved top to the 180 fields. Given the selected records and frames, successful packing writes the same 2,752 bytes as the split wire. |
| [Verifier cost on arbitrary input](Uniform2754WorkerThreeVerifierPrice.md) | Paper, unrefereed. Arithmetic reproduced. | Bound the 2,752-byte verifier by 204,005 ordinary cycles and 2,257 blocks through rejection or comparison. With the block charge the ceiling is 497,415 cycles. |
| [Upper verifier trace](Uniform2754WorkerThreeUpperTrace.md) | Paper, unrefereed. | Follow the rank, carry, chains, ordered path, leaf nonce and repeated calls through HALT. A successful execution uses exactly 2,257 requests, with an explicit last projection. |
| [Upper cuts](Uniform2754WorkerThreeUpperCuts.md) | Paper, unrefereed. All selector depths and cut pairs checked. | Recover the upper marks from the ordered last triples under two local step conditions. Use the screened judge on the recovered word and the first good offer in one successful search. |
| [An accepted path needs an issued leaf](Uniform2754WorkerThreeIssuedLeaves.md) | Paper, refereed 27 Dec (§§3.3, 5.1, 5.4 and the slot step sound; the §2.2 upper law is not yet one formal statement). [Rates, paths and finite histories](scripts/Uniform2754WorkerThreeIssuedLeaves.py) reproduced. | Prove (12) of the signed comparison under the upper law in §2.2. Deduce activity at the submitted place and zero gap with at most four initial reads. |
| [Ring and owner trace](Uniform2754WorkerThreeRingTrace.md) | Paper, unrefereed. Counts and [255 prefix runs](scripts/Uniform2754WorkerThreeRingImage.py) checked. | Follow 544 ring calls, the ordered owner packet, the remaining owner path and the first upper draw. Check the guard at degree 34. Identify the first accepted owner offer, replay at a fixed place and the conditions for release and descent. |
| [Accepted bytes](Uniform2754WorkerThreeBytes.md) | Paper, unrefereed. Checked the integer bounds, 290 inherited words and [all prefix store sites](scripts/Uniform2754WorkerThreeReadFrames.py). | Start with the accepted buffer at 2,752 bytes. Use the zero residual for a unique parse. Check all 41 sibling quotients and the token against the ordered operands. Matching an actual issued trace remains open. |
| [First](Uniform2754WorkerThreeEarlyFirst.md) | Paper, unrefereed. All 51 low-load rows and alternate finite checks reproduced. | Check the images of live gaps, the maximum over deleted sites and the exit limits. |
| [Scope of the 2,752-byte proof](Uniform2754WorkerThreeScope2752.md) | Paper dependency check, unrefereed. | Trace the salt prefix, HT0 reads before release, player quantifiers and eleven older proof obligations to the current reader. |
| [The give-up loop at 2,752 bytes](Uniform2754WorkerThreeGiveUpReach2752.md) | Conditional paper proof, unrefereed. | Give the four run fields and the nine `CandidateJob` facts. Show that exact-log exhaustion implies bitmap-loop exhaustion at the same search limits. Machine simulation remains open. |
| [Interior](Uniform2754WorkerThreeInterior.md) | Paper, unrefereed. Reproduced all 75 width and load pairs. | Check the joint Y + C + G price below 2,033.777886 µG at the original loads 4–28. |
| [Grouping large center counts](Uniform2754WorkerThreeInteriorFold.md) | Paper, unrefereed. Replayed all 75 pairs and [comparison checks](scripts/Uniform2754WorkerThreeInteriorFoldCheck.py). | Bound the joint interior cost by 2,135.452458 µG with five center states from date eight. |
| [Lean plan for the grouped interior bound](Uniform2754WorkerThreeInteriorFoldPlan.md) | Paper plan. [Separate ceilings](scripts/Uniform2754WorkerThreeInteriorParts.py) and [positive mask counts](scripts/Uniform2754WorkerThreeInteriorMasks.py) reproduced. | Check the proposed F, J, L caps of 1,432, 2,135.5 and 1,144 µG. Rounding 21,114 cases separately leaves 36,525 ticks on J. |
| [Smaller per-band certificates](Uniform2754WorkerThreeInteriorCheap.md) | [Generator](scripts/Uniform2754WorkerThreeInteriorCheap.py), [hashes](scripts/Uniform2754WorkerThreeInteriorCheap.sha256) and [scalar checks](scripts/Uniform2754WorkerThreeInteriorCheapCheck.py) for 9,704 bounds. | Affine target J ≤ 2,121.473003 µG. Conditional Sound argument and finite comparison. New tick proofs and Lean cost test remain. |
| [Grouped retain with two width-specific steps and an empty rear lane](Uniform2754WorkerThreeGroupedPair2752.md) | Conditional paper port, [integer replay](scripts/Uniform2754WorkerThreeGroupedPair2752.py) and [unpacked check](scripts/Uniform2754WorkerThreeGroupedPairCheck2752.py). | The 26 direct ceilings total 1016.573717 µG at the original grouped cut. The terminal price is separate. |
| [The two physical bills at K = 5713](Uniform2754WorkerThreeSplitAudit2752.md) | Conditional paper and [integer replay](scripts/Uniform2754WorkerThreeSplitAudit2752.py). | Use the joint retained price, 75 interior comparisons and the permanent count test on 51 high-load pairs. The physical inputs remain open. |
| [One terminal price per center and recent count](Uniform2754WorkerThreeHighTerminal2752.md) | Conditional paper and [integer replay](scripts/Uniform2754WorkerThreeHighTerminal2752.py). | A degree-three weight gives 408 row ceilings totaling 108,970,753 ticks for dates 36–43 at loads 29–45. |
| [Raw calls on a successful sign](Uniform2754WorkerThreeSignCallFloor2752.md) | Paper port with proposed Lean statements. | Retained launch, three exact leaf builds and the first reached ring give at least 3,217,187 calls per successful signing action, including repeats. |
| [Termination of the bounded log signer](Uniform2754WorkerThreeLogTermination2752.md) | Proposed Lean obligations, index invariant and [arithmetic](scripts/Uniform2754WorkerThreeLogTermination2752.py). | The local bounds imply 67,017,582,400 cycles. Under the conditional row laws the model stop probability is below 0.0058 × 2^−395. |
| [Direct joint retain with one extra price at load 27](Uniform2754WorkerThreeRetainSat2752.md) | Conditional paper port, [integer replay](scripts/Uniform2754WorkerThreeRetainSat2752.py) and [direct checks](scripts/Uniform2754WorkerThreeRetainSatCheck2752.py). | The 26 direct ceilings total 1016.442277 µG with `--refine27`. The terminal input is separate. |
| [Refined Walk bills by width](Uniform2754WorkerThreeWalkBill2752.md) | Conditional paper port, [69 width ceilings](scripts/Uniform2754WorkerThreeWalkBill2752.py), [forward sweep](scripts/Uniform2754WorkerThreeWalkBill2752.cpp) and [exact checks](scripts/Uniform2754WorkerThreeWalkExact2752.py). | Supersedes the original Walk, Spill, High regions and Last walk price tables. The corrected total with the paid small loads is 114.847216979 µG. |
| [Four retained H1 comparisons](Uniform2754WorkerThreeRetainedH12752.md) | [Sweep, First, Middle and final dates](scripts/Uniform2754WorkerThreeRetainedH12752.py) under the published schedule and history bounds. | Adding exit 4 puts every Sweep row below 999/1000 of its original retained bound. The other three comparisons keep their caps. |
| [Log signer, exhaustion and fuel](Uniform2754WorkerThreeLogTail2752.md) | [First lists and prices](scripts/Uniform2754WorkerThreeLogTail2752.py). The shared instruction limit can expire before a model issue. | [Bounded design](Uniform2754WorkerThreeLogCap2752.md) and [word substitutions](scripts/Uniform2754WorkerThreeLogCap2752.py). Paper ceiling 67,017,582,400 cycles. Joint stop bound below 0.041152 × 2^−395 under the row laws. |
| [Projection](Uniform2754WorkerThreeProjection.md) | Paper, unrefereed. Finite examples reproduced. | Verify the maximal keep on each table and the minimum charge for an unrestricted projection. The installed mass inequality is open. |
| [Fourteen ordinary cells](Uniform2754WorkerThreeTrialMean.md) | Paper, unrefereed. Arithmetic reproduced. | Reuse the Lean literals on 70 cells, subtract the excess before bounding pairs and check the same nine windows. Only width 16 loads 11–24 need both new ordinary estimates. |
| [Trial excess](Uniform2754WorkerThreeTrial.md) | Paper, unrefereed. Arithmetic reproduced. | Apply the excess and mean columns on one clipped trial, check all nine windows and specialize the short and weak bounds to 2²⁵ attempts. |
| [Salt](Uniform2754WorkerThreeSalt.md) | Paper, unrefereed. Finite examples reproduced. | Check the first public match, the remaining slot credit and the independence required for the extra draw. |
| [Resampling](Uniform2754WorkerThreeStationary.md) | Paper, unrefereed. Finite example reproduced. | Check stationarity and retention at fixed counters and history, including the paid charge. |
| [Honest retries](Uniform2754WorkerThreeRetry.md) | Paper, unrefereed. Arithmetic reproduced. | Check H at 26 slots, both history bounds and the separate contribution of the key event. |
| [Paid](Uniform2754WorkerThreePaid.md) | Paper, unrefereed. Finite examples reproduced. | Check the exchange on each fibre and the credit for overlapping charges. The installed comparison still needs proof. |
| [Setup and cutoff](Uniform2754WorkerThreeRetrySetup.md) | Paper, unrefereed. Arithmetic reproduced. | Check setup on the two key events, the three width allowances and the split at the block cutoff. |
| [Rejections](scripts/Uniform2754WorkerThreeRejections.py) | Reproduced. | Check source and output hashes and all 34 single edits to the Projection, Salt and Paid examples only. |

**High loads.** [Large](Uniform2754WorkerThreeLarge.md) gives
10⁶ · `largeBill (during deepRate)` ≤ 520,025,277 / 2²⁰ < 495.934751 µG
on paper. It prices the actual loads and does not use a selector.
The [full replay](Uniform2754WorkerThreeLarge.md#5-replay-and-scope)
includes the early calculation.

**Earlier grouped bound.** In ticks of 2⁻²⁰ µG the paper prices are
P ≤ 17,294,963 for projected cells, 42,265,859 for 608 other
complete cells, 16,701,147 for partials and H ≤ 117,446,618
for the remaining 2,176 complete cells. These give J ≤ 193,708,587.
With B ≤ 395,776,955 for the early dates, B + J ≤ 589,485,542.
The test in [Deep §§2–4](Uniform2754WorkerThreeDeep.md) still needs
the match between grouped and original weights, the common selector,
`DeltaPriced` for the same 2,433 ordered cells, the reserve columns
and `OneTerminal`. The resulting D < 569.156 µG is conditional.

## Revisions

The main snapshots `63b993cc`, `ee113a28` and `a9012ef4` are in
ancestry order. They have the same `src` tree
(`97393de308eff58cdb6bdde9c991625b95205e37`), so line references
to the first two work on the third. For a later checkout compare
`git rev-parse HEAD:src` first. The following references are on
separate lines of development. Each note identifies the files it uses.

| Snapshot | Common ancestor with `a9012ef4` | Use |
|---|---|---|
| `d5cef1eb` | `748fac484d` | Endpoint accounting in Deep |
| `fdc99f47` | `4251bce86b` | Warm hypotheses and counterexamples |
| `a9c97f77` | `f844ea9610` | Repair of the unclaimed release rate in Warm |
| `054e2cfc` → `41f79ac4` → `214c1002` → `cf3eec46` | `88d116b4c7` | Series results in Threshold, Salt and Dependencies |

A result on one of these branches needs its dependencies and a
compatible statement before it can enter the main proof.

## Reading across notes

Letters have local meanings. In particular L in Trace, Threshold and
Dependencies is the **unnormalized** usable win mass called Lwin in
Salt and Paid. L in Deep and Guard and u in Partial §1 denote
`Load.unitCap`. For the relation between the integer prefix
numerator and the physical census see Prefix fold §6 and Partial §1.

| Symbol | Installed and sampled comparisons | Pricing notes |
|---|---|---|
| A | `allowanceAt n` in Threshold, maximal award ρ(G) in Projection, Salt and Paid | Discard schedule in Deep §2, A_d the census moment in Deep §5 and Partial |
| B | Output event in Trace, line guarantee in Threshold, reserve B(l,s) in Salt, allowance in Projection §7 | Early ticks in Deep and Early, review tariff B_S or slot product in Partial |
| H | 2¹²⁷ in Threshold, digest table in Trace and Projection | Remaining late complete ticks in Deep and Guard, horizon in Partial §3 |
| J | Salt requests, or the first nonclear debit in Projection §7 | P + R in ticks in Deep |
| N | 2¹²⁸ in Salt, table count in Projection §6 | 2,048 in Partial, N[π] the prefix numerator |
| f | 2⁻¹²⁸ | Dated fee in Partial §2, closing flag in Prefix fold §3 |
| β | Bias factor 1+2⁻⁸⁰ except for the mean of the salt-match indicator in Salt §8 | β_d weights the carry term in Guard §4 |
| ℓ | Local loss bit in Trace and Paid | Target factor 2n/2,048 in Partial, number of words in Prefix fold §3 |

## Reproducing the calculations

### Regenerating inputs for two optional checks

The short commands below for [Late projection](Uniform2754WorkerThreeLateProjection.md)
and [Combined receipt](Uniform2754WorkerThreeReceiptSum.md) run the
independent projection and ledger arithmetic. Use the following two
blocks from this directory to regenerate and check their input files.

For the additional check of the **late projection**, use Python with
NumPy, `clang++` with C++17 and `timeout` on the search path.
[The generator notes](../../data/README.md#reproducing-the-weighted-late-inputs)
describe platform differences in the proposed plans. The audit
checks the 50 shared plans and all 447 repriced rows.

```sh
out=$(mktemp -d)
python3 -B ../../generators/Uniform2754LateWeightedInputs.py "$out"
python3 -IB scripts/Uniform2754WorkerThreeLateProjection.py --audit "$out"
```

For the **combined receipt**, use a checkout containing both public
grid generators. Invoke them as modules from the repository root
so their relative imports resolve. The check compares all 84 keys,
the two grid digests, the common means and the ordering of excess
and fee.

```sh
out=$(mktemp -d)
(cd ../.. && python3 -B -m generators.CandidatePinnedBounds) > "$out/CandidatePinnedBounds.txt"
(cd ../.. && python3 -B -m generators.CandidateOrdinaryTables) > "$out/CandidateOrdinaryTables.txt"
python3 -IB scripts/Uniform2754WorkerThreeReceiptSum.py \
  --grid "$out/CandidatePinnedBounds.txt" --excess-grid "$out/CandidateOrdinaryTables.txt"
```

### Running the individual calculations

The companion programs were tested with Python 3.11 and 3.14. Run each command
from this directory with assertions enabled. HighWalk needs a C++20 compiler
with unsigned 128-bit integers. Set `CXX` to choose the compiler.

```sh
python3 -IB scripts/Uniform2754WorkerThreeDependencies.py
python3 -IB scripts/Uniform2754WorkerThreeQuiet.py
python3 -IB scripts/Uniform2754WorkerThreeWarm.py
python3 -IB scripts/Uniform2754WorkerThreeMoments.py
python3 -IB scripts/Uniform2754WorkerThreeProductEvents.py
python3 -IB scripts/Uniform2754WorkerThreeTargets.py
python3 -IB scripts/Uniform2754WorkerThreeSix.py
python3 -IB scripts/Uniform2754WorkerThreeProductLinear.py
python3 -IB scripts/Uniform2754WorkerThreeProductScalar.py
python3 -IB scripts/Uniform2754WorkerThreeStocks.py
python3 -IB scripts/Uniform2754WorkerThreeRankStep.py
python3 -IB scripts/Uniform2754WorkerThreeProductRank.py
python3 -IB scripts/Uniform2754WorkerThreeMenu.py
python3 -IB scripts/Uniform2754WorkerThreeWalkGuard.py
python3 -IB scripts/Uniform2754WorkerThreeWalk.py
python3 -IB scripts/Uniform2754WorkerThreeSpill.py
python3 -IB scripts/Uniform2754WorkerThreeWalk.py 10 11 12
python3 -IB scripts/Uniform2754WorkerThreeHighWalk.py 13 14 15 16 17 18 19
python3 -IB scripts/Uniform2754WorkerThreeSpill.py 20 21 22 23 24 25 26 27 28
python3 -IB scripts/Uniform2754WorkerThreeHighWalk.py 20 21 22 23 24 25 26 27 28
python3 -IB scripts/Uniform2754WorkerThreeTrialMean.py
python3 -IB scripts/Uniform2754WorkerThreeTrial.py
python3 -IB scripts/Uniform2754WorkerThreeWalkSum.py
python3 -IB scripts/Uniform2754WorkerThreeFourReceipt.py --rows
python3 -IB scripts/Uniform2754WorkerThreePhysicalFour.py
python3 -IB scripts/Uniform2754WorkerThreeLocalFour.py
python3 -IB scripts/Uniform2754WorkerThreeMixed.py --sample
python3 -IB scripts/Uniform2754WorkerThreePending.py
python3 -IB scripts/Uniform2754WorkerThreeIncoming.py
python3 -IB scripts/Uniform2754WorkerThreePending.py
python3 -IB scripts/Uniform2754WorkerThreeWitness.py --weighted-onset
python3 -IB scripts/Uniform2754WorkerThreeCheckSize.py 19 20 21 22 23 24 25 26 27 28
python3 -IB scripts/Uniform2754WorkerThreeProductPairs.py
python3 -IB scripts/Uniform2754WorkerThreeMachineReader.py
python3 -IB scripts/Uniform2754WorkerThreeTrace.py
python3 -IB scripts/Uniform2754WorkerThreeNamed.py
python3 -IB scripts/Uniform2754WorkerThreeFactors.py
python3 -IB scripts/Uniform2754WorkerThreeFactorCheck.py
python3 -IB scripts/Uniform2754WorkerThreeHistory.py
python3 -IB scripts/Uniform2754WorkerThreeFirstUse.py
python3 -IB scripts/Uniform2754WorkerThreeRestarts.py
python3 -IB scripts/Uniform2754WorkerThreeUnitReturn.py
python3 -IB scripts/Uniform2754WorkerThreeAllocation.py
python3 -IB scripts/Uniform2754WorkerThreeLeft.py
python3 -IB scripts/Uniform2754WorkerThreeSameCell.py
python3 -IB scripts/Uniform2754WorkerThreeProductGuard.py
python3 -IB scripts/Uniform2754WorkerThreeProductBand.py
python3 -IB scripts/Uniform2754WorkerThreeRepair.py
python3 -IB scripts/Uniform2754WorkerThreeTwoDays.py
python3 -IB scripts/Uniform2754WorkerThreeAnswers.py
python3 -IB scripts/Uniform2754WorkerThreeSampling.py
out=$(mktemp -d)
python3 -IB scripts/Uniform2754WorkerThreeLateProjection.py --export "$out/inputs"
python3 -IB scripts/Uniform2754WorkerThreeLateCheck.py "$out/inputs"
python3 -IB scripts/Uniform2754WorkerThreeThreshold.py
python3 -IB scripts/Uniform2754WorkerThreeInteriorCheck.py
python3 -IB scripts/Uniform2754WorkerThreeInteriorFoldCheck.py
python3 -IB scripts/Uniform2754WorkerThreeProjection.py
python3 -IB scripts/Uniform2754WorkerThreeReceiptSum.py
python3 -IB scripts/Uniform2754WorkerThreeColumns.py
python3 -IB scripts/Uniform2754WorkerThreeSalt.py
python3 -IB scripts/Uniform2754WorkerThreeRetryDraws.py
python3 -IB scripts/Uniform2754WorkerThreeRetryNumbers.py
python3 -IB scripts/Uniform2754WorkerThreePaid.py
python3 -IB scripts/Uniform2754WorkerThreeRetrySetup.py
python3 -IB scripts/Uniform2754WorkerThreeRejections.py
```

[Four retained layers](Uniform2754WorkerThreeFourReceipt.md) gives the full
stage check and its two source revisions. [Mixed rows](Uniform2754WorkerThreeMixedRows.md)
gives the full coefficient run. The longer [Incoming](Uniform2754WorkerThreeIncoming.md)
checks need C++20 and GMP.

The prefix check also needs a C++17 compiler with 128-bit integers
and Boost.Multiprecision headers.

```sh
python3 -IB scripts/Uniform2754WorkerThreeLate.py --check
python3 -IB scripts/Uniform2754WorkerThreePrefixFold.py
python3 -IB scripts/Uniform2754WorkerThreePrefixFold.py --sample
python3 -IB scripts/Uniform2754WorkerThreePrefixFold.py --row 16 29 26 110
python3 -IB scripts/Uniform2754WorkerThreeLarge.py --part check
python3 -IB scripts/Uniform2754WorkerThreeDeep.py --audit-only
python3 -IB scripts/Uniform2754WorkerThreeOpeningGrant.py
python3 -IB scripts/Uniform2754WorkerThreeLocalRows.py
python3 -IB scripts/Uniform2754WorkerThreeMaskCosts.py
python3 -IB scripts/Uniform2754WorkerThreeJointLoss.py
python3 -IB scripts/Uniform2754WorkerThreePlayerPath.py
python3 -IB scripts/Uniform2754WorkerThreeReaderLinks.py
python3 -IB scripts/Uniform2754WorkerThreeLaunchPrice.py
python3 -IB scripts/Uniform2754WorkerThreeDeepRead.py
python3 -IB scripts/Uniform2754WorkerThreeUpperLaw.py
python3 -IB scripts/Uniform2754WorkerThreePhysicalMenu.py
python3 -IB scripts/Uniform2754WorkerThreeNonceRisk.py
python3 -IB scripts/Uniform2754WorkerThreeReaderFees.py
python3 -IB scripts/Uniform2754WorkerThreeLowerInputs.py
python3 -IB scripts/Uniform2754WorkerThreeUpperInputs.py
python3 -IB scripts/Uniform2754WorkerThreeSelection.py
python3 -IB scripts/Uniform2754WorkerThreeSignerSlots.py
python3 -IB scripts/Uniform2754WorkerThreeVerifierPrice.py
python3 -IB scripts/Uniform2754WorkerThreeUpperCuts.py
python3 -IB scripts/Uniform2754WorkerThreeIssuedLeaves.py
python3 -IB scripts/Uniform2754WorkerThreeRingTrace.py
python3 -IB scripts/Uniform2754WorkerThreeBytes.py
python3 -IB scripts/Uniform2754WorkerThreePartial.py --audit-only
```

The last two commands omit the long prefix and side calculations.
[Deep §6](Uniform2754WorkerThreeDeep.md) and
[Partial §6](Uniform2754WorkerThreePartial.md) give the full runs.
The partial program includes the complete price calculation in Deep §5.
[Guard §6](Uniform2754WorkerThreeGuard.md) gives the separate run for H.
The [early replay](Uniform2754WorkerThreeEarly.md) gives the separate run for B and the alternate checks.

## Other notes by prefix

Notes not linked above, grouped by file-name prefix. Each entry gives the note's first heading.

### Audit* — Audits of named notes, worker batches and single constructions (nonce, retained, physical reader, R2, R9a)
- AuditBatch3_2752.md: Audit batch 3: two worker 17 notes and one worker 18 note at 2,752
- AuditBatchFuse2752.md: Audit of grouped Product terms with an isolated top
- AuditHeavyLean_2752.md: Audit of HeavyLean2752.md (worker 20)
- AuditInteriorParametric_2752.md: Audit of InteriorParametric2752.md (worker 22)
- AuditInteriorRows2752.md: Checking all source states and the per-call price
- AuditJointPopulation2752.md: Common population audit
- AuditLiveCounts2752.md: Selected suffix counts and actual payments
- AuditLocalUpper2752.md: Two actual origins and one auxiliary release
- AuditLookupSupport2752.md: Audit of the routed reader and the issued visit
- AuditNonceAlarm2752.md: Terminal alarm audit
- AuditNonceIssue2752.md: One issued ticket at two hashes
- AuditNonceLiterals2752.md: Audit of one-sided operand recovery
- AuditNonceRisk_2752.md: Audit of NonceRisk2752.md (worker 22)
- AuditNonceWinning2752.md: Audit of the unrestricted winning verifier
- AuditNonceWiring_2752.md: Audit of the NonceRisk wiring design (worker 22)
- AuditOwnerControl2752.md: Comparing two conditional owner constructions
- AuditPaidScope2752.md: Paid search and exterior audit
- AuditPhysicalInterfaces2752.md: Two local interfaces at the physical reader
- AuditPhysicalMenu_2752.md: Audit of PhysicalMenu2752.md (worker 23)
- AuditR2OldWidth_2752.md: Audit of R2OldWidth2752.md (worker 20)
- AuditR2_2752.md: Audit of R2Indicators2752.md (worker 17)
- AuditR9aFields_2752.md: Audit of R9aFields2752.md (worker 21)
- AuditR9aIndexed_2752.md: Audit of R9aIndexed2752.md (worker 17)
- AuditR9aOwner_2752.md: Audit of R9aOwner2752.md (worker 17)
- AuditR9aTraversal_2752.md: Audit of R9aTraversal2752.md (worker 17)
- AuditReaderMask2752.md: Reached exclusions for the ordinary writer
- AuditRetainedJoined_2752.md: Audit of worker 17's eight newer Retained notes (Edges, Join, Root, Calls, Pair, Order, Last, Birth)
- AuditRetainedList2752.md: Checking the last retained census row
- AuditRetainedLower_2752.md: Audit of worker 17's eleven later Retained notes (Archive, Readback, Resume, Spine, Moduli, Header, First, Tip, Triple, Batch, Ends)
- AuditRetainedNotes_2752.md: Audit of four Retained notes (worker 17)
- AuditRoute2752.md: Declaration audit of the legacy load proofs
- AuditSourceLean_2752.md: Audit of SourceLean2752.md (worker 23)
- AuditSyntheticPrepared2752.md: From the strengthened reset to the first successful exit
- AuditSyntheticSeek2752.md: A synthetic owner return at the same status
- AuditUpperAcross2752.md: Review of the saved upper trees
- AuditW16Batch2752.md: Audit of five worker 16 paper notes at 2,752
- AuditW17Batch2_2752.md: Audit of worker 17 notes, second batch

### Band* — Band allowances, covers and packed hM1 inputs for the interior trials at 2,752
- BandAffine2752.md: Direct hM1 balance for the 20-bit affine strict trial
- BandBalance2752.md: Allowances for retained and joint charges at 2,752 bytes
- BandCover2752.md: Pointwise coverage and simultaneous labels at 2,752
- BandGuardClosed2752.md: A four-vertex count for the guard at 2,752
- BandPacked2752.md: The packed interior input to hM1 at 2,752
- BandPort2752.md: From generated rows to the packed hM1 input at 2,752
- BandRebalance2752.md: Retain allowances for two interior trials at 2,752
- BandSchedule2752.md: A positive schedule on the selected bands
- BandSieve2752.md: A 160-endpoint option for the first-date sieve

### Candidate* — Maps of candidate obligations onto Lean names, notes and tables; candidate product and wire-layout specifications
- CandidateLawMap.md: Map of obligations 1, 2 and 17 onto the Lean names they cite
- CandidateObligationsMap.md: Map of the price-ledger obligations onto the notes
- CandidateOrdinaryMap.md: Map of obligations 11 to 13 onto the ordinary tables page and its scripts
- CandidateOrdinaryTables.md: Candidate ordinary tables · item 13
- CandidateProductCellsManifest.md: Product Cell Tables Manifest Notes (`Band.fields`, 40 Cells)
- CandidateProductEquations.md: Explicit Specification of the Candidate Product Recurrence (`K = 5713`)
- CandidateReceiptMap.md: Map of obligations 7 to 10 and 14 to 16 onto the Lean names and notes they cite
- CandidateWire2752.md: Field-by-Field Reconstruction of the 2,752-Byte (`22,016`-Bit) Signature Layout

### Chain* — Chain registers, prices and transitions (age, Ordered, Late, Terminal counter)
- ChainAge2752.md: Persistent Chain registers and the two exact specializations
- ChainHybrid2752.md: Refining a certified Terminal counter at arbitrary age states
- ChainLate2752.md: Late needs the precision index in the fine lane
- ChainOrdered2752.md: Exact Ordered prices with saturated badge counts
- ChainPacket2752.md: One countdown for both Repair tariffs
- ChainPeak2752.md: Ordered menu compression on the planned NativeGroup route
- ChainPrice2752.md: Charging persistent age compression under the original policy
- ChainResidual2752.md: The remaining small Chain transitions
- ChainStatus2752.md: Chain status before Front

### D1* — D1 schedule at 2,752: moments, price book, bands, interpolation checks, route choice
- D1Anchors2752.md: D1 moment estimates from date 9 through date 28
- D1AreaBands2752.md: Sharing the D1 area product at 2,752
- D1Book2752.md: The D1 price book at 2,752
- D1EndBands2752.md: D1 terminal price bands at 2,752
- D1EndZeta2752.md: Closed marked word tables for the D1 terminal cuts at 2,752
- D1Fields2752.md: From integer anchor bounds to D1 moments at 2,752
- D1MarkerPair2752.md: D1 grouped forest coefficients at 2,752
- D1Round2752.md: Integer interpolation checks for D1 at 2,752
- D1Routes2752.md: Route choice for the D1 schedule at 2,752
- D1Wave2752.md: D1 early rate nodes at 2,752

### Deep* — High-load dates at 2,752: First row, direct high-load bound and its referee checks
- DeepFinal.md: Finishing the eight high-load dates at 2,752 bytes
- DeepFirstInterval.md: The early First row with two-sided forward rounding
- DeepJointCensus.md: Counting centers in the high-load prefix
- DeepLargeClosure.md: Closing the direct high-load bound at 2,752 bytes
- DeepLargeReferee.md: Referee check of the direct high-load price
- DeepMiddle.md: Extending the First charge to dates 26 through 35
- DeepOther2752.md: Complete pieces of sizes three to six at 2752
- DeepSweep.md: A forward check of the Sweep premise

### FSOwner* and FSReserve — Fresh owner stage at 2,752: order, limits, coupling, failure log, redesign, FS reserve
- FSOwnerCount2752.md: Owner calls and the strict reserve at 2,752 bytes
- FSOwnerCoupling2752.md: Fresh owner coupling at 2,752 bytes
- FSOwnerImage2752.md: Image obligations for the exact failure log at 2,752
- FSOwnerLimits2752.md: Old signer limits and the 2,752 acceptance boundary
- FSOwnerOrder2752.md: Execution order and the strict 2,752 signing moment
- FSOwnerPhysicalMap2752.md: Physical signing law at 2,752, by hypothesis
- FSOwnerPrefix2752.md: Prefix projection and retry charges at 2,752
- FSOwnerRedesign2752.md: Longer searches at 2,752 bytes
- FSOwnerRedesignCheck2752.md: Independent exact-rational check of the 2,752 physical-order redesign
- FSOwnerReplay2752.md: Testing the proposed failure log at 2,752
- FSOwnerSecond2752.md: No second-list charge on an unflawed owner tape
- FSOwnerUpper2752.md: What can be compared pointwise at the fresh owner stage?
- FSReserve2752.md: The FS reserve 96 of the 2,752 strict sheet

### Focused* — Focused owner search: first decision, orders, twin flag, initial frames
- FocusedClear2752.md: Preserving the zero twin flag through the focused search
- FocusedOrders2752.md: First pass on the focused owner row
- FocusedOwner2752.md: Preserving the focused first decision
- FocusedStart2752.md: Initial frames and empty banks for the isolated traversal

### Fold* — Fold proof planning: suppliers, headers, imports, block products
- FoldHeader2752.md: Shared header and simulation facts before the leaf loop
- FoldImports2752.md: Delay the fold execution proof until the layout proof
- FoldPlan2752.md: A smaller few-time proof using block products
- FoldReview2752.md: Four candidate suppliers for the fold

### Front* — Front route: sieve, buckets, menus, selection, splits, totals, status
- FrontBuckets2752.md: Front sieve without a literal column tree
- FrontCap2752.md: A rate-independent field bound for the retained front
- FrontIndex2752.md: Generating the Selection dictionary without a second table witness
- FrontMask2752.md: Front prefix merge by a 231-bit menu
- FrontMass2752.md: A 288-bit retained walk from aggregate masses alone
- FrontMemo2752.md: Sharing relaxed suffix bounds through the Front route
- FrontMenu2752.md: Combining Front arrivals and verifying menu prices
- FrontReach2752.md: Regenerating Front profiles with a relaxed suffix bound
- FrontRound2752.md: Parallel ceiling division of packed main terms
- FrontSelect2752.md: Selection by shared monomial indices
- FrontSlice2752.md: Small closed test of the Front stream
- FrontSplit2752.md: Minimum shared splits for the two Front checks
- FrontStatus2752.md: Front and selection reconciliation
- FrontStream2752.md: Generating the records for the Front bucket fold
- FrontTotal2752.md: One checked total per ordinary Front rate
- FrontWork2752.md: Front routing work

### Fusion* — Fusion grid, interval certificates and moment formula
- FusionGrid2752.md: A degree-28-only Fusion grid
- FusionIntervals2752.md: Divisibility and interval certificates for Fusion
- FusionMoments2752.md: Integral formula for the centered Fusion test

### Heavy* — Heavy rows and the middle-date book (assembly, installation, picks, pins)
- HeavyBookAssembly2752.md: Combining the middle-date book checks
- HeavyBookInstallation2752.md: Middle-date book installation and the load-29 transport dispatch
- HeavyCommonPicks2752.md: Common first positions in a middle-date book
- HeavyOrdinaryPins2752.md: Ordinary sites for the middle-date book
- HeavyReview2752.md: Heavy rows at 2,752 bytes, second reading

### Interior* — Interior stage: J1-J3 leaves, pooling, prefixes, tickets, rates, rounding, joint reviews
- InteriorArithmetic2752.md: Interior H — arithmetic-only evaluator
- InteriorChain2752.md: The interior chain at 2,752: from `caseX` to `security_inputs` (28 Dec)
- InteriorCutRead2752.md: Read the rounded suffix or finish a separate Interior evaluation
- InteriorDictionary2752.md: Reuse exact residue witnesses in Interior transport
- InteriorDirectMembers2752.md: Direct member payment over the initial positions
- InteriorDrawRate2752.md: Choosing an Interior first rate from the draw
- InteriorExactSource2752.md: Stop the physical Interior proof before prefix rounding
- InteriorFlag2752.md: Ordered flags for a single shared Interior prefix
- InteriorFrontQuote2752.md: From trace to the first mixing rate
- InteriorFrozenQuote2752.md: Freeze the rate inside every Interior trace bill
- InteriorGroupCeil2752.md: J3 long-side group ceilings
- InteriorHandoff2752.md: J3 — small handoffs for the first-date sieve
- InteriorHistory2752.md: Interior joint payment by positive histories
- InteriorHistoryReview2752.md: Independent review of the Step E history sum
- InteriorJointClosure2752.md: Transcription-grade closure of interior leaves J1, J2, and J3 at 2,752
- InteriorJointReview2752.md: Interior joint review at 4b949e11e
- InteriorLaneWidth2752.md: J3 — reducing the lane width for the exact load formula
- InteriorLinearRow2752.md: Linear majorant for an actual rational prefix row
- InteriorLoadBound2752.md: J3 — one falling-factorial calculation per load for the interior H table
- InteriorLoadCost2752.md: J3 — arithmetic cost per load for the exact H vector
- InteriorMenuTrace2752.md: One first-menu rate per supported Interior trace
- InteriorOrderedPool2752.md: Propagate ordered bounds without ordering the exact suffix
- InteriorOrderedTickets2752.md: From ordered prefixes to the proposed Interior tickets
- InteriorPlainPrefix2752.md: Apply the ordered linear row to a physical prefix
- InteriorPool2752.md: Interior pooling before rounding
- InteriorPoolPair2752.md: A single Interior pair cap after the prefix sweep
- InteriorPoolRoute2752.md: From pooled schedules to the joint Interior cap
- InteriorPrefixBill2752.md: Pay a pooled Interior fibre with local integer inequalities
- InteriorQuotas2752.md: One exact natural quota per pair of width and load
- InteriorScaled2752.md: Scaled Interior groups on the ticket source
- InteriorSeparate2752.md: Interior fallback with independent case checks
- InteriorShares2752.md: Normalize the tickets inside each pair
- InteriorShiftRows2752.md: Three-bit shift certificates for Interior prefixes
- InteriorSiteCancel2752.md: Interior short separation after cancellation
- InteriorSix2752.md: Fewer products per Interior entry
- InteriorSuffixRound2752.md: Rounding arbitrary Interior suffixes
- InteriorUnlink2752.md: Separate the old Interior per-case endpoint

### Issued* — Issued records, paths, roots and catalog witnesses
- IssuedAdvance2752.md: One reached sign on the priced service
- IssuedPaths2752.md: Sibling data at different physical addresses
- IssuedRecords2752.md: Review of selected and inactive records
- IssuedRoots2752.md: Compare reached payments at their common row
- IssuedStage2752.md: Locality of an issued catalog witness
- IssuedUnique2752.md: Exactly when one fixed catalog returns the issued bytes

### Keygen* — Keygen at 2,752: call prefix, fuel, leaves, recovery, scan moment
- KeygenCallFloor2752.md: The 380724-call keygen prefix at 2752 bytes
- KeygenFuel2752.md: Fuel for the two keygen passes at 2,752 bytes
- KeygenLeaves2752.md: Keygen 2752 leaf simulation
- KeygenPrefixPort2752.md: Supplying the unconditional keygen prefix at 2752 bytes
- KeygenRecovery2752.md: Keygen 2752 recovery induction
- KeygenRecoveryLookup2752.md: Keygen recovery lookup on a label hit
- KeygenRecoveryOne2752.md: Cost of one recovery combine hit
- KeygenScanMoment.md: The keygen scan moment at 2,752
- KeygenUsual.md: The `usual` input of the keygen allowance (2,752)

### Large* — The six large-load sums at 2,752: inputs, port, physical comparisons
- LargePhysical2752.md: Physical comparisons for the six large-load sums at 2,752 bytes
- LargePort2752.md: Porting the six large-load certificates at 2,752 bytes
- LargeSums2752.md: The six large-load inputs at 2,752 bytes

### Late* — Late step: LateDirect page, grid and terminal-family checks, budgets, low-load port
- LateBudget2752.md: Exact integer budgets for a padded Late step
- LateDirectAtoms.md: Three terminal families at degree eight
- LateDirectCarry.md: Two views of each continuation page
- LateDirectClosedForm.md: O3 · A finite sum and a two-byte page certificate
- LateDirectDoubleLanes.md: Packing the fresh count with the terminal degree
- LateDirectFourth.md: Checking the fourth terminal family
- LateDirectFullBills.md: Extending the invoice table to every valid state
- LateDirectGridRun.md: Repeated factors in the two continuation grids
- LateDirectIdle.md: Zero incoming rows in block one
- LateDirectInterleave.md: A smaller late page certificate
- LateDirectInvoiceCache.md: Separating invoice checks from late continuation checks
- LateDirectInvoiceCut.md: Short terminal prefixes at 2,752 bytes
- LateDirectLevelScale.md: Integer checks for terminal levels
- LateDirectLowGrid.md: Low degrees in the late direct check
- LateDirectMass.md: A common bound on terminal mass
- LateDirectMidGrid.md: Univariate middle degrees
- LateDirectMiddle.md: Diagonal weights at the reset to age one
- LateDirectPages.md: Breaking the late calculation into checked pages
- LateDirectPairPage.md: One address for both incoming flags
- LateDirectRanges.md: Subdividing the frame checks
- LateDirectRateCache.md: A small upper table for the shared late rates
- LateDirectReferee.md: Review of the shared late operator at 2,752 bytes
- LateDirectRoot.md: Block zero of the late direct test
- LateDirectRoundedPool.md: Separate checks for the pooled terminal prices
- LateDirectShared.md: O3 · Compute the pages once per load
- LateDirectShortBank.md: Smaller rate bank for the late direct proof
- LateDirectSix.md: Pooling continuations from degree six
- LateDirectSlice.md: Summing a stored range of rate digits
- LateDirectTags.md: Sharing late rows by increasing tags
- LateDirectTerminalReuse.md: Terminal rate reuse and degree lanes
- LateDirectTwin.md: Two incoming flags in one weighted sum
- LateDirectUniformMass.md: Bounding each mask separately in the terminal sum
- LatePort2752.md: The twelve low-load statements for the 2752 late bound

### LogCap* — Capped log termination: owner and lower meters, owner start, tip inputs, decoder witness
- LogCapLowerMeter2752.md: Lower search charges at 2,752
- LogCapOfferReserve2752.md: Making room for orientation at a lower root
- LogCapOwnerMeter2752.md: Owner termination for arbitrary hash replies at 2,752
- LogCapOwnerStart2752.md: Preserving retry state at owner search entry
- LogCapTipInputs2752.md: Physical inputs to the owner tip at 2,752
- LogCapWitness2752.md: A fixed decoder witness for capped termination

### Meter* — Metered visit, pair and join reuse
- MeterFill2752.md: Reuse the metered visit and the indexed first pass
- MeterJoin2752.md: Derive the tight recovery join from its metered proof
- MeterPair2752.md: Reuse the indexed pair and arbitrary mode tip

### Nonce* — Nonce population and receipt interfaces
- NonceDirectCut2752.md: Keep reached receipt comparison independent of the selector
- NoncePoolTop2752.md: A single installed population witness
- NonceReceiptFold2752.md: A single receipt interface for the nonce population

### Outside* — OutsideTriple edge values, outside ledger, path rows
- OutsideBackward2752.md: Regenerate the 1,024 OutsideTriple edge values
- OutsideLedger2752.md: An independent outside ledger
- OutsidePaths2752.md: Sparse path rows for the 37-site probes

### Owner* — Owner modules and signer imports: inventories, bundles, headers, handoffs, completeness
- OwnerBundles2752.md: Signer imports after bypass
- OwnerCompletenessAudit2752.md: Owner completeness across the three inventories
- OwnerHandoffsReview2752.md: Audit of the two owner executions and the boot handoff
- OwnerHeaders2752.md: Sharing initial scope commands in the signer closure
- OwnerInventory2752.md: Which owner modules are still charged?
- OwnerReach2752.md: Which signer imports can actually disappear?

### Player* — Player path at 2,752: inputs, descent, guards, exceptions, residual
- PlayerDescent2752.md: Descent on the serviced player path at 2752
- PlayerExceptions2752.md: The four player exceptions at 2752
- PlayerGuards2752.md: Full deep domain and successful signs at 2,752 bytes
- PlayerInputs2752.md: Player path inputs at 2,752 bytes
- PlayerResidual2752.md: The player residual at 2,752 bytes

### Probe* — Probe bounds: classes, exceptions, flow, mass, scores, seeds
- ProbeClasses2752.md: Sum the partial probe bounds at the existing reader rate
- ProbeExceptions2752.md: Dense, exceptional and future probe rows
- ProbeFlow2752.md: Local capacity for each winning probe
- ProbeMass2752.md: Middle probes by pairwise transport of winning mass
- ProbeScores2752.md: Comparing fresh launches with frozen prices
- ProbeSeed2752.md: A separate seed for each adjacent comparison

### Product* — Product stage: cells, rank bank, guard, quota, scalar fold, support, padding, status
- ProductBorrow2752.md: A one-word comparison at the existing Product stride
- ProductEdges2752.md: Regenerating the Product rank bank and proving exit support
- ProductEntry2752.md: Generated Product cell bounds
- ProductGroups2752.md: Prove rank group checks at the point of use
- ProductGuard2752.md: Exact terminal sharing at Product block eleven
- ProductItems2752.md: Product successor support for every generated item
- ProductLeaf2752.md: One compact fee vector for the entire Product guard bank
- ProductLeast2752.md: Least supported Product receipt
- ProductMerge2752.md: Pricing dominating states on the forty Product cells
- ProductNative2752.md: Native 144-bit bank interface for all Product cells
- ProductPacked2752.md: Using the difference test at the Product check boundary
- ProductPadding2752.md: Two tests for the padding in a Product row
- ProductPhysical2752.md: Generated Product inputs at the physical boundary
- ProductPlane2752.md: FullLow without stored key trees or separate survivor checks
- ProductProposal2752.md: Backward Product proposal with separate checks by layer
- ProductQuota2752.md: Generating quota rows and moving the shift through a rank contraction
- ProductRankBank2752.md: Reusing rank checkpoints as proposed edges
- ProductReadout2752.md: Three detailed reads suffice for Product column comparison
- ProductScalarFold2752.md: Generating an accepted Product scalar page by construction
- ProductSegments2752.md: Consecutive rank checks as a fold
- ProductSparse2752.md: Comparing the least receipt on reachable rows
- ProductStatus2752.md: FinalP and ProductScalar reconciliation
- ProductStop2752.md: Stopping at the first discard, then mixing Product roots
- ProductSupport2752.md: Projecting Product successors and recovering each ranked state
- ProductTail2752.md: A common suffix for both Product widths
- ProductWork2752.md: Product replay work and packed comparisons

### Proof* — Proof budget, choices and shared headers for the 2,752 submission
- ProofBudget2752.md: Proof source and conditional writing budget
- ProofChoices2752.md: Proof choices for the 2,752-byte submission
- ProofHeaders2752.md: Shared headers and parallel proof files

### Rank* — Rank check partition, comparison masks, reuse
- RankBisection2752.md: Generate the rank check partition by bisection
- RankFlag2752.md: Sparse comparison masks for rank profiles
- RankReuse2752.md: One retained-sector proof for both rank inputs

### Reader* — Reader at 2,752: R-leaf notes, physical measure, population, placement, service, costs, timing, reviews
- ReaderAndHistoryReview2752.md: Three paper audits
- ReaderAssembly2752.md: Assembling the reader at 2,752 bytes
- ReaderColumnRepair2752.md: R.14.1 — fixed off the mask, then a failure at L6
- ReaderComparison2752.md: One amount for every row of Reader2752
- ReaderCoordinates2752.md: Free upper cells and editable quarter replies at 2,752
- ReaderCostAudit2752.md: Cost of the large certificates in the security closure
- ReaderCostRemainder2752.md: Second pass on closure size and measured time
- ReaderCrossChecks2752.md: Checks on F, R2–R3 and R10 at 307807da3
- ReaderDirectResidual2752.md: The direct allowance needs no second marker projection
- ReaderDirectTiming2752.md: PairedHighDirect timing before splitting
- ReaderEvidence2752.md: Reader evidence by revision
- ReaderExchange2752.md: From the fair reader tape to the installed marginal
- ReaderFirstPass2752.md: The first pass on an arbitrary replacement block at 2,752 bytes
- ReaderGateFold2752.md: Use the placement gate for both Reader population routes
- ReaderGridTransfer2752.md: R8 at 2,752 bytes — one uniform population for the installed trial and the path
- ReaderGuards2752.md: Finite payment for the four-family reader at 2,752 bytes
- ReaderIndexedPackets2752.md: Exact indexed packets for all four reader layers
- ReaderInputLaws2752.md: Conditional input laws at 2,752
- ReaderIssueBuckets2752.md: R3 — first-pass supply with indexed root children
- ReaderLaunchWitness2752.md: R9 — witnesses on the placed grid
- ReaderLiveCounts2752.md: R10 — live counts on the selected copy
- ReaderLocalInputs2752.md: Local inputs to the reader proofs at 2,752
- ReaderMarker2752.md: Transferring projected launch markers at 2,752
- ReaderMeasureFinal2752.md: Physical measure review — case 3b
- ReaderMeasureProof2752.md: Transcription-grade proof of the single-space physical measure $\mu$ (`R4.rep`, `CM`, `PM`, `FF`, `R7.placeT`, and `R10` weighted live-hit closure) at 2,752
- ReaderMeasureRecheck2752.md: Physical measure recheck
- ReaderMeasureReview2752.md: Referee report on the physical measure
- ReaderMediumWord2752.md: Reusing the high terminal word at q = 50
- ReaderMixture2752.md: One sampling law for the 2,752-byte reader
- ReaderOnePath2752.md: One population path for both gate types
- ReaderPath2752.md: The reader path estimate on the joint draw at 2,752 bytes
- ReaderPhysicalLaw2752.md: Suppliers of CM, PM and FF on one finite experiment
- ReaderPhysicalPlaces2752.md: R7 — placement on the physical grid
- ReaderPlacementDesign2752.md: R7 — Lean interfaces for the four placement checks
- ReaderPopulation2752.md: R9 — where to sum the residual estimates
- ReaderPopulationGates2752.md: R9 residuals at both R10 gate interfaces
- ReaderPopulationPath2752.md: Population averages in the 2,752 path estimate
- ReaderPosteriorLookup2752.md: R.12 — use the observed lookup for the desk
- ReaderPreparation2752.md: One physical preparation for both reader fields at 2,752
- ReaderProjectedMarkers2752.md: Deletion, first launches and the owner-map estimate
- ReaderR9Proof2752.md: Complete Grade T Proof of R9 Physical Witnesses and Population Residual Bounds at 2,752 Bytes
- ReaderR9Recheck2752.md: R9 recheck
- ReaderR9Review2752.md: R9 referee report
- ReaderResourceRows2752.md: Reader alternatives for the resource census
- ReaderRouteRisks2752.md: Reader route risks before population assembly
- ReaderRouteTime2752.md: Build time on the 41 integration roots
- ReaderRowsLog2752.md: Explicit `W*` row definitions and higher-set congruences for `SignerLog` at 2,752 (`R1`)
- ReaderSearchPublicAudit2752.md: R.5.4.3.3.7 and R.14.1 — which witness moves?
- ReaderService2752.md: The physical service and terminal charge at 2,752 bytes
- ReaderServiceRule2752.md: R6 — the rule on histories and the linked reserve
- ReaderShortListsLog2752.md: Deterministic short-list facts (`sp`, `short`, `pairs`, `carry`, `loss`) for `SignerLog` at 2,752 (`R2`)
- ReaderStartRepair2752.md: R.12 — pin the source before ordering
- ReaderStepFees2752.md: Live fee sums for the 2,752 reader
- ReaderTagLaw2752.md: R4 — a finite leaf type and its key fibres
- ReaderTagLeafProjection2752.md: R.12 — One reader desk per fresh tag
- ReaderTargets2752.md: Review of the three reader targets
- ReaderTime2752.md: Checking Product and Load with fewer repeated operations
- ReaderTop2752.md: The last expectation in Reader2752
- ReaderUntimed2752.md: Untimed closure and additional certificate pilots
- ReaderUpperRecovery2752.md: R9 upper recovery, cuts and the signed continuation
- ReaderVenueRules2752.md: Venue review of Pack41 evaluation flags

### Residual* — Residual imports, proof bodies and what remains after the priced cuts
- ResidualImports2752.md: Remaining client imports on the integrated snapshot
- ResidualMix2752.md: What remains after the priced cuts?
- ResidualProof2752.md: Residual proof bodies on the two-root projection

### Retain* — Retain bound at 2,752: forward walk, tariffs and fees, grouped rows, widths, packed and sparse rows, joint retain
- RetainAssembly2752.md: Retain assembly at 2,752
- RetainBatch2752.md: A sparse list implementation of the forward bound at 2,752
- RetainBundle2752.md: Grouping the early-coordinate vectors at 2,752
- RetainCached2752.md: Sharing fixed Walk rank arguments in the kernel
- RetainColumns2752.md: Sparse columns for the forward walk at 2,752
- RetainCommon2752.md: One exact denominator for all seven starts
- RetainCommonWidth2752.md: Closing one width with a common denominator
- RetainCost2752.md: Original-table certificate cost at 2,752 bytes
- RetainDelta2752.md: Same-state offset comparison at 2,752 bytes
- RetainDemand2752.md: Complete plans for packed menu requests
- RetainEmit2752.md: From packed rows to sparse lists at 2,752
- RetainExactSix2752.md: Exact forward snapshots at load six
- RetainFactored2752.md: Instantiating the factored tariff with the existing tables
- RetainFastCheck2752.md: First-block checks for the grouped score at 2,752
- RetainFastScore2752.md: The grouped score at 2,752
- RetainFeeBase2752.md: Base of the fee recurrence at 2,752
- RetainFeeKey2752.md: Sharing rounded terminal prices at 2,752
- RetainFeeNumerator2752.md: Reconstructing a reduced tariff at 2,752
- RetainFloorTotal2752.md: From the shortened lane to the terminal total
- RetainForward2752.md: Combining the six interior walk stages at 2,752
- RetainFresh62752.md: Reducing the first-count argument of the prefix weight
- RetainFrontBridge2752.md: The front layers as natural recurrences
- RetainGrid2752.md: A 512-bit digit for the grouped retain bound
- RetainGrouped2752.md: Three picks from one polynomial at 2,752
- RetainInvoice2752.md: Terminal monotonicity at the actual wide invoice
- RetainJoint2752.md: Direct joint retain at 2,752
- RetainJointPort2752.md: Joint retain port at 2,752
- RetainLanePrice2752.md: Combining the age and fee calculations at 2,752
- RetainLanes2752.md: Packed age lanes at 2,752
- RetainLastProjection2752.md: Projecting the final catalogue before expansion
- RetainLateRates2752.md: Common free rates after the second selection
- RetainMaskWeight2752.md: Terminal mask weights for 2,752
- RetainMerged2752.md: One grouped expansion per block at 2,752
- RetainMode2752.md: A projected walk with both incoming flags
- RetainObligations2752.md: Inputs to the installed retain bound at 2,752
- RetainPackedRows2752.md: Repacking after the forward merge
- RetainPairEnvelope2752.md: Separate rear maxima between the grouped row and the fee grid
- RetainPlan2752.md: Reading the forward plan from Setup at 2,752
- RetainProducts2752.md: Exact products for the refined Walk tariff
- RetainRadix2752.md: Kernel reduction of sparse batches
- RetainRankAxes2752.md: Sharing the signed projections over four output bits
- RetainRankPlan2752.md: Sparse terminal menu plans from one root
- RetainReach2752.md: Retained price brings Fusion and Chain into the closure
- RetainReachPrice2752.md: Upper replay for the reachable rear ticket maximum
- RetainRearBridge2752.md: A closed formula for the rear menu and a proof by recurrence
- RetainRefinedCaps2752.md: Corrected Walk targets in final-stage units at 2,752
- RetainRender2752.md: Rendering large row vectors at 2,752
- RetainReplay2752.md: Reusing the adjusted plans at 2,752 bytes
- RetainRoute2752.md: Retain without Current at 2,752 bytes (Fold F=1432 only)
- RetainShiftPack2752.md: Packed rows for the shifted Walk
- RetainSmallFees2752.md: Removing low-degree terminal charges
- RetainSource2752.md: Source comparisons for joint retain at 2,752
- RetainSparseMenu2752.md: Sparse menu products for 2,752
- RetainSplit2752.md: Width and rear-mask splits for the grouped retain row at 2,752
- RetainStructure2752.md: From the installed retain account to a binomial split
- RetainSuppliers2752.md: Proving the source fields from checked suppliers at 2,752
- RetainSweep2752.md: Six sparse transitions at 2,752
- RetainTMajorant.md: Tagless four-age step majorant for the natural terminal sum
- RetainTables2752.md: Three inputs to the tariff at 2,752
- RetainTariff2752.md: Factoring a selected terminal tariff
- RetainTerminal2752.md: Terminal contraction at 2,752
- RetainTransition2752.md: Transition before row grouping at 2,752
- RetainUpperTarget2752.md: The published upper numerators fit the exact width targets
- RetainWalkBudget2752.md: One integer budget per load at 2,752
- RetainWalkGroups2752.md: A common transition after unpacking
- RetainWarmLink2752.md: The packed menu reader for the two-wide Walk
- RetainWidthPool2752.md: Pooling the three widths at the second selection
- RetainWidthProduct2752.md: Clearing two free factors at width u
- RetainWidthProof2752.md: Width inequalities for the corrected Walk at 2,752
- RetainWitnessReplay2752.md: Replaying the load-six witnesses
- RetainYoung2752.md: Supplying the young digits at 2,752

### Retained* — Retained rows and checks: H1/H2 events, front sieve, fee words, suppliers, terminal charge
- RetainedBuckets2752.md: Four-date blocks for direct retained checks
- RetainedContact2752.md: From a prescribed contact history to the retained heavy rows
- RetainedDelta2752.md: Check the retained difference at the point of use
- RetainedFeeWord2752.md: Retained raw fee recurrence and shared block words
- RetainedFrontSieve2752.md: Retained front: the sieve certificate interface (2,752)
- RetainedH12752.md: H1 on retained ticket draws
- RetainedRows2752.md: H1, H2 and H2m — retained events and cell certificates
- RetainedSupply2752.md: Composing the retained suppliers
- RetainedTerminal2752.md: Retained terminal charge at 2,752 bytes

### Row* — Reference and reader rows: charges, exchange, gates, audit
- RowCharges2752.md: Reader charges on reference rows
- RowExchange2752.md: Transfer of the retained score by a masked mean
- RowGate2752.md: Common gates on the uniform reference rows
- RowStage2752.md: Audit of fixed reader rows

### Scalar* — Scalar continuations, words, suffix sharing, memory splits
- ScalarScreen2752.md: Scalar parent memory failures in the bundle plans
- ScalarSplit2752.md: Scalar C and E memory split for W11
- ScalarSuffix2752.md: Share scalar continuations across the paired widths
- ScalarWords2752.md: Packed continuations and local range proofs

### Search* — Search and Diff table reconstruction; search work window and memory map
- SearchDiffProposal2752.md: Reconstruct the eight Diff tables
- SearchProposal2752.md: Reconstruct the three V search tables
- SearchWindow2752.md: Search Work Window, Non-Power-of-Two Joins, and Tables-Below Memory Map for 2,752 Sign and Verify Images

### Selected* — Selected layer results, selections and last writer
- SelectedResidue2752.md: Exact comparison of successful layer results
- SelectedReview2752.md: Four selections with two trace lists
- SelectedWriter2752.md: Last writer with a selected ticket

### Shell* — Reduction shell: interfaces, contexts and byte budgets per component
- ShellComposition2752.md: Compose the issued reader within 24000 new bytes
- ShellContext2752.md: Sharing contexts across the reduction shell
- ShellInstalled2752.md: Installed source and lookup within 222000 new bytes
- ShellInterfaces2752.md: Interfaces for the unwritten reduction rows
- ShellNonce2752.md: Installed nonce and verifier within 145000 new bytes
- ShellSecurity2752.md: Security assembly within 96000 new bytes
- ShellTrials2752.md: What the four reduction interfaces can retire

### SignDirect* — Direct signing retry: stage rows, refusal lists, sampling, replay, averaging
- SignDirectAverage2752.md: Averaging a local retry bound over the full redraw
- SignDirectList2752.md: Refusal lists and the four stage retry scans
- SignDirectPaint2752.md: Sampling one stage inside a refreshed table
- SignDirectReplay2752.md: Replaying a shared stage under the signing selector
- SignDirectRows2752.md: From fresh stage fields to the signing retry rate
- SignDirectSelected2752.md: Ignore owner programs on inconsistent digest and place inputs

### SignLogA5* — Reviews of A5: owner proofs, ring bounds, callback credit
- SignLogA5CreditReview2752.md: Owner ring bounds, callback credit and projected lower reports
- SignLogA5OwnerReview2752.md: Paired owner proof review
- SignLogA5Review2752.md: Independent review of A5 through Front

### SignLogBoot* — Boot of the failure-log signer: from the HT3 or count return to the first scan
- SignLogBoot2752.md: Entering the first 2,752 failure-log scan
- SignLogBootCover2752.md: From the count return to the actual exit at 2,752
- SignLogBootFront2752.md: From the first boot endpoint to the first scan
- SignLogBootSeed2752.md: The first scan from the count return
- SignLogBootSelected2752.md: From the selected top return to the scan
- SignLogBootSpan2752.md: Boot order and owner path span after the HT3 return
- SignLogBootTop2752.md: Local startup obligation at the HT3 entry

### SignLogCap* (except SignLogCapChild*) — Capped signer at 2,752: buckets, directories and banks, owner sweeps, scans, lower rows, HT2 handoffs, resume, termination
- SignLogCapActive2752.md: From reached capped orders to the active row interface
- SignLogCapActiveTail2752.md: Capped rows for the per-message tail
- SignLogCapAdvance2752.md: Empty bucket exit
- SignLogCapAlternation2752.md: Matching a bucket sweep with alternating discovery
- SignLogCapAppend2752.md: Installing a fresh root child record
- SignLogCapAssembly2752.md: Capped signer assembly at 2,752
- SignLogCapBankArrival2752.md: From directory insertion to a root arrival
- SignLogCapBankFreeze2752.md: Preserving a directory until a descendant reaches insertion
- SignLogCapBanks2752.md: Keeping both head arrays throughout a bucket
- SignLogCapBoot2752.md: Initial resume on the capped signer
- SignLogCapBoundary2752.md: State after the final partner
- SignLogCapBucket2752.md: Labelled bucket updates
- SignLogCapBucketRun2752.md: A complete run through one opposite bucket
- SignLogCapBuilder2752.md: Lower builder and search boundaries at 2,752
- SignLogCapCaller2752.md: Caller exits at 2,752
- SignLogCapCarried2752.md: Keeping entry trees through a scan
- SignLogCapComplete2752.md: Capped termination interface at 2,752
- SignLogCapControl2752.md: Owner control at a bucket boundary
- SignLogCapCountRows2752.md: Count tables through lower success exits
- SignLogCapCountedAssembly2752.md: Connecting the counted lower rows
- SignLogCapCountedPaid2752.md: Counted search in the paid interface
- SignLogCapDirectory2752.md: The 128 ordered head lists
- SignLogCapDual2752.md: Both directories after an append
- SignLogCapEntry2752.md: Startup cut at the HT3 return for 2,752
- SignLogCapExit2752.md: Failed caller exits at 2,752
- SignLogCapFailure2752.md: Capped failure continuation at 2,752
- SignLogCapFirst2752.md: First capped scan at 2,752
- SignLogCapFixed2752.md: Fixed owner inputs during one bucket scan
- SignLogCapForest2752.md: Owner directory trees at a boundary
- SignLogCapFrame2752.md: Handoff frame independent of the retry program at 2,752
- SignLogCapFresh2752.md: First scan after a child returns
- SignLogCapFreshDescend2752.md: Sliced 13-step fresh root descent into a stopped interpreter prefix (2,752 bytes)
- SignLogCapFreshDraw2752.md: Fresh root draws, descendant subtree freeze and half-step advance in the capped signer
- SignLogCapFreshList2752.md: Fresh root draws from the stopped child lists
- SignLogCapGate2752.md: The callback decision and the remaining refusal budget
- SignLogCapGuard2752.md: Moving scan guard at 2,752
- SignLogCapHT2Exit2752.md: HT2 result to HT1 or retry at 2,752
- SignLogCapHT2Row2752.md: Composing the HT2 row at 2,752
- SignLogCapHalfSteps2752.md: Advancing only at real half-steps
- SignLogCapHit2752.md: HT2 success handoff at 2,752
- SignLogCapInsertionArrival2752.md: From a prepared owner append to a stopped scan
- SignLogCapInstalled2752.md: Installed capped signer windows at 2,752
- SignLogCapIssuance2752.md: S11 on the capped image and acceptance of the issued bytes
- SignLogCapJunction2752.md: From the scan call to live query limbs
- SignLogCapLand2752.md: Reaching the stopped success PC
- SignLogCapLimit2752.md: Resume limit helper at 2,752
- SignLogCapLive2752.md: The log lane's scan invariant on the capped signer at 2,752
- SignLogCapLiveSuffix2752.md: A live suffix at the next seek
- SignLogCapLowerDraw2752.md: Lower-layer draw at a fresh bucket
- SignLogCapLowerRows2752.md: From the selected scan through the three lower rows
- SignLogCapLowerSweep2752.md: Lower scans and resumptions
- SignLogCapMachine2752.md: Machine witnesses for the three lower capped rows
- SignLogCapMeeting2752.md: Matching a priced search to an ordered visit
- SignLogCapMenuRebase2752.md: Reusing the owner menu after a returning sweep
- SignLogCapNarrow2752.md: Exact narrow-table contents on the capped signer at 2,752
- SignLogCapNewTag2752.md: Keeping the tag of a newly inserted record
- SignLogCapNext2752.md: Returning to the next draw
- SignLogCapNextDemand2752.md: One more demand at a lazy join
- SignLogCapNormalize2752.md: Normalized lower caller at 2752
- SignLogCapOrders2752.md: Ordered offers at active capped stages
- SignLogCapOwnerAppend2752.md: Appending a fresh owner draw
- SignLogCapOwnerDraw2752.md: Owner sweep after a successful child draw
- SignLogCapOwnerFrame2752.md: Owner state at an offer
- SignLogCapOwnerHeap2752.md: Owner heap handoff for the capped first pass
- SignLogCapOwnerMachine2752.md: Owner failure at the projected stage
- SignLogCapOwnerRest2752.md: Retaining the partner list after an owner callback
- SignLogCapOwnerSweep2752.md: Charging the owner sweep
- SignLogCapPacket2752.md: From the live pair to a row packet
- SignLogCapPads2752.md: Preserving the packer inputs at 2752
- SignLogCapPhysical2752.md: Four active rows on one refreshed table
- SignLogCapPhysicalLists2752.md: Physical lists for the capped root
- SignLogCapPick2752.md: Current and opposite child pointers
- SignLogCapPickBank2752.md: Fresh scan from the opposite bank
- SignLogCapPop2752.md: A stopped read of the next labelled partner
- SignLogCapPriced2752.md: Capped first pass on the refreshed answer table
- SignLogCapProjection2752.md: The lower stage flag on a variable answer table
- SignLogCapReach2752.md: Untouched memory through a complete bucket
- SignLogCapRead2752.md: Transport of owner path reads
- SignLogCapReenter2752.md: Normalized HT1 and HT0 reentry at 2752
- SignLogCapReframe2752.md: Callback fields on a repeated scan
- SignLogCapReload2752.md: Reloading a live cursor
- SignLogCapReplant2752.md: Both directories after the child returns
- SignLogCapResident2752.md: Resident owner directories
- SignLogCapRestore2752.md: Restoring the scan invariant at 2,752
- SignLogCapResume2752.md: Capped resume and retry at 2,752
- SignLogCapResumed2752.md: From a completed callback to the next live seek
- SignLogCapRetain2752.md: Mark preservation under active row refresh
- SignLogCapReturn2752.md: HT2 return frame at 2,752
- SignLogCapReturnChild2752.md: Return of the newly appended child
- SignLogCapRootPoint2752.md: Physical root checkpoints
- SignLogCapRootWindow2752.md: Connecting the six root seek windows
- SignLogCapRoute2752.md: Routing a selected partner to a root offer
- SignLogCapRowBoot2752.md: Startup for an installed lower row
- SignLogCapRows2752.md: Conditional paid-row composition at 2,752
- SignLogCapScan2752.md: Scan to the capped history test at 2,752
- SignLogCapSearchArrival2752.md: First boundary for the capped HT2 search
- SignLogCapSeed2752.md: Counted startup to the first scan at 2,752
- SignLogCapSelect2752.md: Selecting from a single owner bucket
- SignLogCapSelected2752.md: Selected top to the first capped scan at 2,752
- SignLogCapSkip2752.md: Two skip continuations at 2,752
- SignLogCapSlots2752.md: Paid limit at 2,752
- SignLogCapStable2752.md: Stability of the current draw
- SignLogCapState2752.md: Capped scan state at 2,752
- SignLogCapStream2752.md: Capped discovery order across buckets
- SignLogCapSubmission2752.md: Capped submission termination at 2,752
- SignLogCapSupply2752.md: Supplying the three lower searches at 2,752
- SignLogCapSweep2752.md: From partner scans to a complete capped list
- SignLogCapTables2752.md: Counted lower reports at 2,752
- SignLogCapTailWord2752.md: Which word changes on a successful append
- SignLogCapTermination2752.md: Termination from capped signer segments at 2,752
- SignLogCapTopBack2752.md: HT3 return witnesses at 2,752
- SignLogCapTopEnter2752.md: Normalized HT2 entry at 2752
- SignLogCapTraversal2752.md: Discovery runs at the offer callback
- SignLogCapTree2752.md: From individual owner entries to an offered pair
- SignLogCapTreeFrame2752.md: Frame for append links and owner trees
- SignLogCapTwoBanks2752.md: Tracking both owner prefixes
- SignLogCapVisit2752.md: One capped scan at 2,752
- SignLogCapWalk2752.md: A successful offer list reaches a selected lower report
- SignLogCapWin2752.md: Following an accepted lower offer

### SignLogCapChild* — Owner child execution on the capped signer: entry, launch, normalized seek, insertion, packets, shared rows
- SignLogCapChildBeforePaid2752.md: Owner execution before the paid clause
- SignLogCapChildChoices2752.md: Preserving HT0 choices through the owner installation
- SignLogCapChildControl2752.md: Owner control through a completed child insertion
- SignLogCapChildEntry2752.md: Initial owner credit, carry and callback inputs at 2,752
- SignLogCapChildFixedTree2752.md: Reading a fixed owner model as heap rows
- SignLogCapChildInsert2752.md: Owner child execution to the pending root insertion
- SignLogCapChildLaunch2752.md: From startup to the normalized owner seek at 2,752
- SignLogCapChildLiveLoads2752.md: Prepared execution for every compatible owner load
- SignLogCapChildMenu2752.md: Owner menu on the capped signer
- SignLogCapChildNamedCells2752.md: Reading installed answers at owner calls
- SignLogCapChildNamedPackets2752.md: Matching owner model calls to signer words
- SignLogCapChildNormalized2752.md: Normalized seek to Prepared at 2,752
- SignLogCapChildPhysicalTree2752.md: From installed owner memory to the child rows at 2,752
- SignLogCapChildQuarterLoad2752.md: Reading quarter inputs from the actual query payload
- SignLogCapChildRingBounds2752.md: Ring fields at the normalized owner seek
- SignLogCapChildSharedEntry2752.md: One owner input bank for a family of installed tables
- SignLogCapChildSharedRows2752.md: Executing rows 45 through 2 with shared replies
- SignLogCapChildSteps2752.md: From physical owner returns to a prepared traversal
- SignLogCapChildSuccessorBanks2752.md: Occupied slots across a root sweep
- SignLogCapChildTarget2752.md: The reference target at the normalized owner entry
- SignLogCapChildTipSelectors2752.md: Owner tip selection from the embedded bytes
- SignLogCapChildVisitPackets2752.md: Tip packets on the physical and normalized visits at 2,752

### SignLogHT3* — HT3 launch, heap, leaf seek, walk return, slices, and their cost plans
- SignLogHT3Adapter2752.md: First seek as a walk reference
- SignLogHT3AdapterCost2752.md: Proof cost of the HT3 walk reference
- SignLogHT3BatchOccupied2752.md: Three words of each occupied HT3 batch record at 2,752
- SignLogHT3Bounds2752.md: All HT3 launch fetches lie in the shared interval
- SignLogHT3Clear2752.md: HT3 launch on the capped signer
- SignLogHT3HeapCost2752.md: Lean cost plan for SignLogHT3HeapReturn2752
- SignLogHT3HeapReturn2752.md: Connecting both HT3 outcomes to the capped boot frame
- SignLogHT3HeapReturnFrame2752.md: Composing the signer walk with the leaf frame
- SignLogHT3Launch2752.md: HT3 launch through the first seek
- SignLogHT3LeafCost2752.md: Cost plan for the leaf trace
- SignLogHT3LeafSeek2752.md: Capped signer from tree entry to the first HT3 seek
- SignLogHT3Loaded2752.md: HT3 heap after the first tip insertion
- SignLogHT3Offsets2752.md: HT3 list addresses at the first seek
- SignLogHT3SliceEntry2752.md: Applying the sliced simulation at 0x5808
- SignLogHT3SliceTrace2752.md: Recovering the signer trace from a simulation at 2,752
- SignLogHT3Span2752.md: Caller memory at the first HT3 seek
- SignLogHT3WalkReturn2752.md: Pricing the HT3 walk through both exits at 2,752
- SignLogHT3Window2752.md: Containing the HT3 builder

### SignLogHead* — Indexed child heads on the capped image: install, dispatch, seek, append, calls
- SignLogHeadAppend2752.md: Appending a record at a bucket link
- SignLogHeadCalls2752.md: Indexed call sites and cursor updates
- SignLogHeadClear2752.md: Clearing the indexed child heads
- SignLogHeadDispatch2752.md: Indexed dispatch on the capped image
- SignLogHeadFrameReview2752.md: Review of the saved-word frame
- SignLogHeadInstall2752.md: Installing the lower frames with the indexed cap
- SignLogHeadRequest2752.md: Lower requests from completed reveals
- SignLogHeadSeek2752.md: First seek on the capped image

### SignLogIndexed* — Indexed traversal: boot proof, cover, price, cost plan
- SignLogIndexedBootProof2752.md: Producing the capped boot frame
- SignLogIndexedCost2752.md: Cost plan for the indexed traversal at 2,752
- SignLogIndexedCover2752.md: Indexed failure cover at 2,752
- SignLogIndexedPrice2752.md: From a priced top call to the capped image cover

### SignLogIssue* — Successful issue exits and carry transfer
- SignLogIssue2752.md: Successful exit after entering HT2 at 2,752
- SignLogIssueCarry2752.md: Reading the same carry from two physical paths
- SignLogIssueOnly2752.md: Issue from a successful owner only
- SignLogIssueStages2752.md: Carry transfer at a successful lower tree

### SignLogOffer* — Lower offer callback: entry, body, draw, loop, return, cost
- SignLogOfferBack2752.md: Return from the lower offer callback
- SignLogOfferBody2752.md: Screen and return inside the lower offer
- SignLogOfferBuilder2752.md: From the lower tree request to the stopped report
- SignLogOfferCost2752.md: Ordinary cycles per lower offer
- SignLogOfferDraw2752.md: Ordinary execution inside the three offer callbacks
- SignLogOfferEnter2752.md: Entry to a lower offer callback
- SignLogOfferLoop2752.md: Repeated lower offers
- SignLogOfferSpan2752.md: A stopped prefix at the counted row report

### SignLogOwner* — Owner first pass, cycles, choice, report, return, slots
- SignLogOwnerChoice2752.md: Owner choice with separate terminal facts
- SignLogOwnerCycles2752.md: Selected owner cycles at 2,752
- SignLogOwnerFirstPass2752.md: Owner first-pass execution at 2,752
- SignLogOwnerReport2752.md: Owner report after the final reveal
- SignLogOwnerReturn2752.md: Successful owner return at 2,752
- SignLogOwnerSlots2752.md: Normalized owner inputs at 2,752

### SignLogPath* — Successful lower paths, their query traces and prefixes
- SignLogPath2752.md: Successful lower path on the log signer
- SignLogPathCalls2752.md: Query traces of completed lower paths
- SignLogPathPrefix2752.md: Stopping at the first reveal entry

### SignLogResume* — Continuing a retry: frames, saved tree, high memory, exit transfer
- SignLogResumeFrame2752.md: Transporting the retry data from HT2
- SignLogResumeHigh2752.md: High memory across the retry
- SignLogResumeLink2752.md: Exact exit transfer at a continuing retry
- SignLogResumePath2752.md: Continuing a failure from the physical HT2 entry
- SignLogResumeSaved2752.md: Preserve the saved tree through a continuing retry
- SignLogResumeWrite2752.md: From a failed stage or refusal to the next live scan

### SignLogRetry* — Retry branch: dispatch, entry, handoff, prefixes, stages, progress, route
- SignLogRetryBanksReview2752.md: Review of the physical mark bank handoffs
- SignLogRetryChain2752.md: First failure on the physical sequence of stopped runs
- SignLogRetryDispatch2752.md: Prefix to a retry handler
- SignLogRetryEntry2752.md: Retry argument at the counted scan entry
- SignLogRetryHandoff2752.md: Keeping the failure log during a lower path handoff
- SignLogRetryImports2752.md: Shared retry prefixes at 2,752
- SignLogRetryLeaf2752.md: Instruction allowance for the physical lower leaf builds
- SignLogRetryLower2752.md: Lower-frame return cases
- SignLogRetryPair2752.md: A single comparison for issue and retry
- SignLogRetryPrefix2752.md: Stopped prefixes for retry comparisons
- SignLogRetryProgress2752.md: Retry progress for the split physical cover
- SignLogRetryRoute2752.md: Route frames and the nine-instruction refusal return
- SignLogRetryStages2752.md: Stage-local comparisons for the retry branch
- SignLogRetryTrace2752.md: Composing lower paths up to a retry cut
- SignLogRetryZero2752.md: Direct zero status at the six caller tests

### SignLogRow* — Logged rows and the first pass: inputs, certificates, carries, regions, rate, reachability
- SignLogRowCarry2752.md: Earlier carries under a logged row replacement
- SignLogRowCertificate2752.md: First-pass certificates for the log signer
- SignLogRowDraw2752.md: Judge coordinates inside a logged row
- SignLogRowEarlier2752.md: Earlier stage locations on an installed log row
- SignLogRowExecution2752.md: Applying the logged search estimate at installed machine queries
- SignLogRowInput2752.md: Physical first-pass inputs for the failure-log signer
- SignLogRowLimits2752.md: Longer logged searches and first-pass prefixes
- SignLogRowLocal2752.md: Restrict the original-prefix obligation to a reached stage
- SignLogRowPriced2752.md: The original prefix suffices for the logged first pass
- SignLogRowRate2752.md: Retry rate from the failure-log row inputs
- SignLogRowReached2752.md: Failure implies reachability on the reference installation
- SignLogRowRegions2752.md: Common inputs and row regions for the logged visit

### SignLogSelected* — Selected model path, target and trace
- SignLogSelectedCells2752.md: Reading only the selected model path
- SignLogSelectedTarget2752.md: Selected target at the first reveal
- SignLogSelectedTrace2752.md: Selected trace from the prefix at the caller

### SignLog* (other) — Remaining failure-log signer notes whose sub-prefix has fewer than three members
- SignLogActualCover2752.md: Missing output on the actual top pair
- SignLogAgreement2752.md: Comparing the physical and normalized exits at 2,752
- SignLogAllReports2752.md: Both outcomes from tree and owner reports
- SignLogAtRequest2752.md: Paid-visit agreement (`AtRequest`) on the capped failure-log signer at 2,752
- SignLogAtRequestTraversal2752.md: Producing Reached and comparing lower returns
- SignLogChoicePair2752.md: Combining separate owner outcomes
- SignLogChoiceProgress2752.md: Progress under branch-specific owner obligations
- SignLogCompareReport2752.md: Comparing stopped trees from caller reports
- SignLogCompletenessRisks2752.md: CERT.2 risk read for #556
- SignLogCostReview2752.md: Cost of one bounded search
- SignLogCountedProgress2752.md: From the count return and paid visits to coverage at 2,752
- SignLogFirstFill2752.md: F — first fill on the failure-log image
- SignLogFirstPacket2752.md: First hash after lower heap initialization
- SignLogFrontCost2752.md: Proof cost of the first stopped scan
- SignLogHeapBounded2752.md: A bounded deterministic lower search
- SignLogHeapCaller2752.md: Lower search caller and return invariant
- SignLogHigh2752.md: Initial lower tree request and loaded data
- SignLogHighProgress2752.md: Progress for the chosen paid execution
- SignLogInstaller2752.md: Initializing lower heaps with the revised capacities
- SignLogKeyScan2752.md: Key queries in the two-pass top scan
- SignLogLeafPrefix2752.md: Exact stops and calls through the lower leaf routines
- SignLogLivePrefix2752.md: Live scan prefixes on the installed signer
- SignLogLocations2752.md: From logged query lists to replay
- SignLogLowerFrame2752.md: Lower path memory at a failure site
- SignLogLowerReturnsReview2752.md: Review of the lower return construction
- SignLogMarkTail2752.md: From conditioned rows to the signing failure term
- SignLogMarkedOrders2752.md: Reached orders for the marked 2,752 signer
- SignLogMarkedRows2752.md: Active rows for each key mark
- SignLogMatchedReturns2752.md: Selected return witnesses
- SignLogNonroot2752.md: A nonroot pair insertion at any list length
- SignLogOrderReached2752.md: Reached rows and first-pass orders at 2,752
- SignLogOrders2752.md: Nested search orders for the 2,752 failure log
- SignLogPackControl2752.md: Transport of the 2,752-byte pack routine
- SignLogPorts2752.md: Offer counters after the lower leaf calls
- SignLogReaderJoint2752.md: Joint service replay for the 2,752-byte log image
- SignLogReportMiss2752.md: Failed tree report at the caller
- SignLogReturnReports2752.md: Producing lower reports from tree return states
- SignLogReveal2752.md: Transferring the three reveal loops to the log signer
- SignLogRingComparison2752.md: Ring to owner comparison at 2,752
- SignLogSeed2752.md: Seed retention at 2,752
- SignLogSeekRow2752.md: Partner rows from the installed lower seek
- SignLogSibling2752.md: Moving from the first lower record to its sibling
- SignLogSkipRate2752.md: Physical skip rate on a refreshed tape
- SignLogSlice2752.md: A local code block for stopped ordinary proofs
- SignLogStageLocations2752.md: Query locations for the 2,752 failure-log stages
- SignLogStartupGuards2752.md: Classification of the startup queries
- SignLogStoppedRefusal2752.md: Refusal before caller dispatch
- SignLogStoppedZero2752.md: Zero status in the stopped interpreter
- SignLogSwitch2752.md: Installing the capped 2,752-byte signer
- SignLogTarget2752.md: Live stages of the failure-log signer
- SignLogTargetRate2752.md: Conditional rate of the concrete logged stages
- SignLogTipDraw2752.md: Repeated tip draws in the logging signer
- SignLogTipReply2752.md: From the first lower query to the saved tip record
- SignLogTopBackCut2752.md: Paying the frame-5 continuation from frame 2
- SignLogTopLoss2752.md: A4 for the 2,752-byte key-generation plan
- SignLogTreeIndex2752.md: Common tree index of paired requests
- SignLogTreeReports2752.md: Per-request conditions for all three stopped trees
- SignLogTripleAgree2752.md: Agreement of lower leaf triples on the log image
- SignLogWalk2752.md: Checking short ordinary paths with a step limit
- SignLogWalkWritesReview2752.md: HT3 write path review
- SignLogWeighted2752.md: Weighted tail for the failure-log selector

### Signer* — Signer imports, memory map and row covers at 2,752
- SignerFrontier2752.md: Two signer import changes on the combined graph
- SignerGiveUpCover2752.md: The give-up row cover restated for the 2,752 visit (T8)
- SignerInterior2752.md: Interior signer imports after the quote and packet cuts
- SignerMap2752.md: Memory Map, Offer Register Plan, and Carry Interface for a 2,752 Signer
- SignerRepeat2752.md: Repeated proofs in the SignLog selection
- SignerRowsCover2752.md: The four rows of a paid visit on the redesign signer (2,752)

### Terminal* — Terminal sums, recurrence, rows, menu, packing, trace
- TerminalCache2752.md: Two materialized columns per Terminal step
- TerminalDirect2752.md: Terminal certificates without archived recurrence inputs
- TerminalMenu2752.md: Computing the Terminal maximum and product
- TerminalNormalized2752.md: Terminal sums with a common scale
- TerminalPacked2752.md: Unit-scale packing for the two Terminal sums
- TerminalPairTrace2752.md: The two-row evaluator preserves the entire Terminal bill
- TerminalRate2752.md: Direct coefficients for the Terminal matrix
- TerminalRec2752.md: Rechecking the stored Terminal recurrence with two rows
- TerminalRow2752.md: Terminal pilot for all loads
- TerminalScale2752.md: Reuse the same two Terminal arrival tables at every width and date
- TerminalThree2752.md: Three choices suffice for the Terminal product
- TerminalTrace2752.md: Replacing all charged Terminal checkpoints
- TerminalTwo2752.md: Only two Terminal rows per state

### ThreeGrid* — Three-grid book: rows, cuts, restarts, return rates, pooled schedules, pilot, Lean plan
- ThreeGridAging.md: Age-dependent charges in the directed comparison
- ThreeGridAligned.md: Aligned cells and early restarts in rows 0 through 10
- ThreeGridCapLemma.md: Three-grid cap lemma, stage 1
- ThreeGridChanges.md: Seven changes to the three-grid book
- ThreeGridCombined.md: Two ordinary departures exceed the target after marked resizing
- ThreeGridDirect.md: The original three-grid price exceeds three cubic bookings at the replay continuation
- ThreeGridEarly.md: Early cells and the cost of observations unused by the rank tests
- ThreeGridEmpty.md: What the empty masks force
- ThreeGridExact.md: Exact rolling with full band enumeration
- ThreeGridForced.md: A uniform floor for the pilot
- ThreeGridGone.md: Departure credits for recorded visits and the dormant image
- ThreeGridHandoff.md: Handoffs and cold contacts after both departure changes
- ThreeGridIdle.md: Idle ordinary labels and delayed opening
- ThreeGridIdleRebate.md: Untouched idle labels
- ThreeGridInner.md: When a single outer offer can appear in a pass
- ThreeGridJ11.md: Date 11 at width 16
- ThreeGridLargePairing.md: Pairing the exceptional return with up to 28 originals
- ThreeGridLeanPlan.md: Lean plan for the rebooked three-grid table
- ThreeGridMany.md: Wider prefix calculation after marker resizing
- ThreeGridMargin.md: Row cost of the direct witness
- ThreeGridMarked.md: A full marker charge repeats on rare traces
- ThreeGridNamedAccounts.md: Paying the three named labels on first use
- ThreeGridNearCredit.md: Half charge for the encoded near helper
- ThreeGridOld.md: Old B and C at the aligned cut
- ThreeGridOpening.md: Keeping first-word contact information in the three-grid opening
- ThreeGridOuter.md: Following one selected outer at the aligned cut
- ThreeGridPairReview.md: Translating the exceptional return comparison
- ThreeGridPairs.md: Pilot upper with both children
- ThreeGridPilot.md: A direct-service pilot after all five changes
- ThreeGridPooled.md: A pooled observation for every three-grid schedule
- ThreeGridPooledPrices.md: Pricing all pooled schedules
- ThreeGridPriceSoundness.md: Does the replay price dominate the three-grid charge?
- ThreeGridRebooking.md: Within-row coverage for the 88 early restart cells
- ThreeGridReserved.md: Reserving return words in the pilot
- ThreeGridResize.md: Recomputing marked mass on the restricted pool
- ThreeGridRestartScreen.md: Screening unaligned restarts
- ThreeGridRestarts.md: Positive restarts at the cut at 8
- ThreeGridRestricted.md: Restricted direct comparison for unaligned restarts
- ThreeGridReturn.md: The return-rate relaxation alone can defeat the pilot
- ThreeGridReturnRate.md: Return rates at the three-grid cut
- ThreeGridRoll.md: Four-lane suffix tables through degree 29
- ThreeGridRow.md: Row 10 across all stopping policies
- ThreeGridRowEstimates.md: Direct proof-cost estimates across all 25 rows
- ThreeGridRowZero.md: Row zero cannot close at the unrestricted replay price
- ThreeGridRows.md: Three-grid rows at uniform caps (estimate)
- ThreeGridScreen.md: Screening all three-grid cells
- ThreeGridSecond.md: Which early charges can occur?
- ThreeGridSilent.md: Silent witness and provisional row transfers
- ThreeGridSix.md: Row floors with the named B test
- ThreeGridSlots.md: Which charges dominate with slot-dependent return rates?
- ThreeGridStopping.md: Stopping rules on the pooled calculation
- ThreeGridTrueCaps.md: Three-grid caps: booked levels and the true side (estimate)
- ThreeGridUpper.md: Row-zero coefficient upper bound after marked resize

### Tree* — Shared tree code, inputs, coefficient groups, seed terms
- TreeGroups2752.md: The common coefficient computation before execution
- TreeInputs2752.md: Shared tree code, search addresses and leaf computations
- TreeTerms2752.md: Tree seed projection and cost predicate

### Uniform* — Uniform2752Interior band tables and transport; uniform heavy bill
- Uniform2752InteriorBandEnds.md: Band ends of the interior sieve tables
- Uniform2752InteriorBandTicks.md: Replaying the interior band certificates
- Uniform2752InteriorFrozen.md: Fixed exit bands for the interior coverage bound
- Uniform2752InteriorTransport.md: Sharing exact transport arithmetic across bands
- UniformHeavy2752.md: A uniform heavy bill without the exceptional load certificate

### VacuityAudit* — Numbered vacuity audits of the 2,752 proof stacks
- VacuityAudit10_2752.md: Vacuity audit 10: failure-log signer closing chain on `SignerLog.image`
- VacuityAudit11_2752.md: Vacuity audit: H1 heavy retained chain (`heavy_of_retained`, `Marked*`, `LargeSweep*`)
- VacuityAudit12_2752.md: Vacuity audit 12: failure-log reader chain against `images2752 = SignerLog.sub`
- VacuityAudit13_2752.md: Vacuity Audit 13 (`2,752` Submission): Independent Review of the `80`-Word Bounded `SignerLog` Termination Remedy
- VacuityAudit14_2752.md: Vacuity Audit 14 (`2,752` Submission): `SignerLog` Lower-Path Stack and H1 `Donor` Fix
- VacuityAudit16_2752.md: Vacuity Audit 16 (`2,752` Submission): `Uniform2752ReaderLog*` Physical Reader Stack and `Uniform2752InteriorBand*` / `Sieve` Stack
- VacuityAudit17_2752.md: Vacuity Audit 17 (`2,752`): the four stacks landed on 29 December
- VacuityAudit18_2752.md: Vacuity Audit 18 (`2,752`): the lower-search traversal on `opus-c1-traversal`
- VacuityAudit2_2752.md: Vacuity audit: retain account bridge and reader path estimates at 2,752
- VacuityAudit3_2752.md: Vacuity audit: keygen off lost, tight scan fuel, and reader marginals at 2,752
- VacuityAudit4_2752.md: Vacuity audit: R7 single placement identity and `preparedReader` assembly at 2,752
- VacuityAudit5_2752.md: Vacuity audit: J3 75-pair band port and pointwise large-load heavy bill at 2,752
- VacuityAudit5b_2752.md: Vacuity audit: comparison-route near-image chain and named target average at 2,752
- VacuityAudit6_2752.md: Vacuity audit: top-level `images2752.Security` entry points and remaining R/M/H hypotheses
- VacuityAudit7_2752.md: Vacuity audit: four-layer chain placement (`PlaceLayers`) vs `Place T` and the 2,752 images
- VacuityAudit8_2752.md: Vacuity audit: `physicalReader` and the timed suffix/source-pricing stack at 2,752
- VacuityAudit9_2752.md: Vacuity audit: direct signing chain (`ofActual` / `stageTail`) vs `TargetStages.S` on `Signer.image`
- VacuityAuditRetainCompleteness2752.md: Vacuity audit: retain fee contraction and completeness off lost at 2,752

### Walk* — Walk client: supplier statements, receipts, replay, padding, terminal caps
- WalkMeasured2752.md: Direct large-index identity in the Walk client
- WalkPadding2752.md: Preserve the Walk cap identity at small loads
- WalkPort2752.md: Natural Walk supplier statements at 2,752
- WalkReceiptCorrection2752.md: W1 receipts on the refined Walk
- WalkReplay2752.md: Refined walk numerator replay
- WalkSigner2752.md: Disjoint additions for Walk and signer
- WalkTerminalCaps2752.md: W3 — revised terminal comparison and its consumer

### Warm* — Warm and terminal bound at 2,752: menus, rows, fees, masks, dual prices, direct lanes, plan, timings
- WarmAge2752.md: Computing all Warm third-age rows from one base vector
- WarmAgeBlock2752.md: Substitution inside the actual Warm transition
- WarmAll2752.md: All last masks for the selected warm component
- WarmAllFee2752.md: Exact fee words for the ten rear classes
- WarmBook2752.md: Interpreting the last book for the selected ledger entry
- WarmBound2752.md: From growth budgets to packed digits at 2,752
- WarmCaps2752.md: One invoice per residual at 2,752
- WarmCharge2752.md: Warm charge at cut 26 for 2,752 bytes
- WarmCompose2752.md: Composing slots before the maximum
- WarmConsumer2752.md: The guarded all-mask row consumer
- WarmDualCheck2752.md: Checking the two price words at load 28
- WarmDualInput2752.md: Connecting the selected dual to the last alphabet and raw numerators
- WarmFee2752.md: From a checked bank to the direct fee loop
- WarmFold2752.md: Computing the repaired warm rows at cut 26
- WarmFrontCheck2752.md: Checking the front words at load 28
- WarmGrowth2752.md: An integer menu growth certificate
- WarmInputs2752.md: Numerical inputs to the joint warm and terminal bound
- WarmInterval2752.md: A direct interval for the selected price
- WarmLanes2752.md: Smaller direct rectangles at 2,752
- WarmLedger2752.md: A natural-number consumer for the selected warm component
- WarmLinked2752.md: Discharging the selected rounding hypothesis
- WarmMasks2752.md: Checking the full last book at 2,752
- WarmMenu2752.md: A shared evaluator for the front and rear menus
- WarmMenuBound2752.md: Uniform digit bounds for menu evaluation at 2,752
- WarmMenuFields2752.md: Checking the selected fees and roots
- WarmMenuShare2752.md: Reusing the radius-two direct menu passes
- WarmModules2752.md: Generated direct schedules at 2,752
- WarmNormal2752.md: Normalizing rear menu words at 2,752
- WarmPass2752.md: From a checked schedule to an exact coefficient
- WarmPeaks2752.md: Menu resource measurements at 2,752
- WarmPieces2752.md: Packed single-slot measurements at 2,752
- WarmPlan2752.md: Lean plan for the warm and terminal bound at 2,752 bytes
- WarmPolicy2752.md: One menu policy for both prices
- WarmPool2752.md: Rear ceilings for all sixteen masks of the selected row
- WarmProduct2752.md: Warm as an exact age-preserving block product
- WarmProduction2752.md: Production budget for the high-load menus
- WarmProjection2752.md: Arithmetic projection for the 29 direct modules at 2,752
- WarmPruneCounts2752.md: Reachability over the high-load menu bank
- WarmRead2752.md: The two coefficients of the selected ledger read
- WarmRearCheck2752.md: Evaluating the four rear menus with the suffix in place
- WarmRegen2752.md: Reproducing the selected warm calculation
- WarmReindex2752.md: From guarded fees to direct summation
- WarmRound2752.md: A common radix for the warm direct calculation at 2,752
- WarmRouting2752.md: Interfaces for the exact high-load proof at 2,752
- WarmRowBridge2752.md: From the ledger loops to the selected warm row
- WarmScale2752.md: Scaling the selected warm component
- WarmSeries2752.md: A coefficient formula for the direct warm subtotal at 2,752
- WarmShared2752.md: Sharing the dual prices across loads at 2,752
- WarmShift2752.md: Two inner digits for the last rear slot
- WarmSource2752.md: Binding one direct component to the generated schedule
- WarmStages2752.md: Checking the 624 warm terminal inequalities at 2752
- WarmTiming2752.md: Measured direct lane timings at 2,752
- WarmTrim2752.md: Exact rear passes in four pieces
- WarmWeights2752.md: Contracting the price and fee arrays over all last masks

### Window* — Common Window: transition proof, projection, rounding
- WindowProduct2752.md: A common transition proof for block prices
- WindowProjection2752.md: Certifying a projection onto the common Window
- WindowRounding2752.md: Lifting rounded checkpoints through a projection

### Other — Notes whose name prefix has fewer than three members in Lists 1 and 2
- ActiveWriter2752.md: Specialize the physical writer at the active step
- AliasStage2752.md: Carry two checked functions between Alias stages
- AllocationProof2752.md: Allocation identities and their limits
- AreaBlocks2752.md: Area sides of the incomplete line by blocks of starts
- AreaMix2752.md: Area timing by length at 2752
- AttachedAnswer2752.md: Upper answers and table words at one ordinary member
- BatchLateMask2752.md: Mask after the Product sums
- BatchProposals2752.md: Keep all eleven histogram checks
- BeforePool2752.md: One population before exchange
- BinSharing2752.md: How often can one wide aggregate be reused?
- BlockReview2752.md: Review of the installed population inputs
- BookReview2752.md: Section 3 paper review and source cross-check
- BranchCoverage2752.md: Pending Lean coverage
- BundlePlan2752.md: Bundles and the critical path
- CacheBatch2752.md: One proposal per unmarked execution group
- CapCoverAudit2752.md: What the capped cover producers assume at 2,752
- CapRowsAudit2752.md: Independent check of the capped row and tail inputs at 2,752
- CarrierInverse2752.md: Invert a complete carrier transition before summing
- CarryOwner2752.md: Owner exit with a carry-indexed row permutation
- CarryReview2752.md: Transferring a successful prefix and its observations
- ChildRepairOffsets.md: Child repair: what the offset version of the line check has to state
- ChildScopes2752.md: Restrict initial scopes without combining signer modules
- ClosureChecks2752.md: Proof interfaces and the final acceptance check
- ColdReview2752.md: How much equality a menu fill uses
- CommonGate2752.md: Common gates on a completed grid
- ComparisonReview2752.md: Domains of the three comparisons
- CompleteBand2752.md: Complete covers outside the triple case at 2,752 bytes
- CostTasks2752.md: Certificate transcription cards
- CurrentDependents.md: Statements on main that assume `Current`
- CutInverse2752.md: Invert the two inner Incomplete sums
- DatedDifference2752.md: Mixed differences for the dated prices
- DigestStep2752.md: From the 2,752 digest to the strict sheet's step
- DonorMaximum2752.md: Short lists for later donor proposals
- DonorScale2752.md: One multiplier per later retained donor date
- ExactReadout2752.md: One exact certificate for each chosen column
- ExpansionReview2752.md: Checking the usable carrier and the filter on completions
- FactoryRows2752.md: Fixed records and the padded factory population
- FinalDate2752.md: H3 for the installed 408 last-date caps
- FirstBook2752.md: One height stream for Interior and LargeFirst
- FixedReader2752.md: Exactly when one log reader admits a unit record
- FloorAndWitnessReview2752.md: Capped call floor and verifier handoff audit
- FractionalSource2752.md: Split the mass of a paid row among reader atoms
- FrameLeaves2752.md: Keep the frame counts and tape types independent of the signer proof
- FreeFields2752.md: Free-Field Hunt Across the Selected 2,752 Security Route (`fc7853e0bb`)
- FreshReview2752.md: Conditional review of the fresh decoder route
- FullRoute2752.md: Full route after the nine fold trials
- FullScope2752.md: Estimating the full submission
- GateReview2752.md: Review of one gate over all columns
- GateVerdict2752.md: Joint gate verdict at 2752
- GridMarker2752.md: Eliminating an auxiliary marker witness
- GridRun2752.md: One population for the reader grid
- GridSplit2752.md: Free words on the same physical carrier
- HT3FirstPassWalk2752.md: HT3 first pass: the lazy walk and its potential
- HT3HeapLists2752.md: List and frame interfaces for HT3 recovery at 2,752
- HistoryFibres2752.md: Pay a cohort once per destination with the correct peak
- HistoryImports2752.md: High source and history imports
- HistoryReserveReview2752.md: First-date reserve and varying helper owners
- HonestSide2752Dependencies.md: Honest side at 2,752: what is proved from the top statement down to the layer-0 row
- ImageSharing2752.md: Removing duplicate image literals without changing a word
- ImplicitSweep2752.md: A ninth sweep endpoint in the same byte
- IncompletePacked2752.md: Reconstitute the Incomplete D1 rank words before validating them
- InstalledRowsTest2752.md: What the installed observation actually requires
- InterleaveJoin2752.md: Subchecks preserving every interleave piece
- InterleaveMask2752.md: Constant-size mask expressions for the short-set interleave
- JoinTails2752.md: Join collisions in the 2,752-byte tree search
- JointDefinitions2752.md: Share the word definitions separately from machine proofs
- KernelPairForecast2752.md: Kernel check pairs and the full-route forecast
- KeyEvidence2752.md: KeyEvidence for images2752: what each field needs
- LaterPolynomial2752.md: Compute the later fees from the selection polynomial
- LawRebuild2752.md: Regenerate all fourteen retained arithmetic tables
- Layer0TotalCount.md: 1D Total-Ball Fixed-Point Node Checker (`check1D` Specification)
- LeafValues2752.md: Separate the top leaf values from the machine loop
- LeanRemaining2752.md: Closing security at 2,752 bytes
- Ledger2752.md: Security ledger at 2,752 bytes
- LegacyImages2752.md: A stable name for the original 2,752-byte submission
- LinuxMemory2752.md: Linux memory screens for the packed build and replay
- LivePick2752.md: Use the live channel selector in the extended meter
- LoadQuarters2752.md: Four independent quarters for the recovery checks
- LogMissEndpoint2752.md: Stop the log heap miss before appending
- LogTopLossLean2752.md: Key loss in the two-pass HT3 model at 2,752
- LogWordReplay2752.md: Sparse replay of the installed log image for packaging
- LoopExitsNote.md: Unpaid Exits (`E2`, `E5`, `E8`), Fuel Invariant of `fullUP`, and Bottom-Join Leaf-Twin Bad Set (`Part 5`)
- LooseJoin2752.md: Use the tight join for both heap descents
- LostOpening2752.md: Separate valid openings from the loss event
- LowBalance2752.md: Low bill at the retained cap 1136
- LowRuns2752.md: Low table rows from line run lengths
- LowerTraversalInventory2752.md: Inventory: lower-tree frame-heap traversal on `SignerLog.image`, toward `Offers.Search`
- MarkStripe2752.md: Sparse marked differences certified by one equality per row
- MaskCore2752.md: Separate the concrete mask law from optional tops
- MaskPermutation2752.md: From replacement counts to the full column law
- MatchedPrior2752.md: Prior evidence on a matched ordinary table
- MatchingReview2752.md: Matching tickets and resampling tables
- MixedControl2752.md: Comparing physical snapshots through model suffixes
- NarrowRoots2752.md: Keep just the narrow root calculation
- OfferHeaderAudit2752.md: Offer slices and owner headers
- OffsetImports2752.md: Offset and point imports in FinalP
- OpenMath2752.md: Open and unrefereed mathematics for `Security` at 2,752 (`be24b005c9`)
- OrderedCallPrefix2752.md: An ordered prefix from the reached state
- OverlapRows2752.md: Reachable whole probes and overlap prices
- OverlapWindow2752.md: How much of one long job can its partners cover?
- PaidTotals2752.md: Paid totals on the installed carrier
- PairIdle2752.md: How much time can reordering recover?
- PairProposals2752.md: Two independent shell table boundaries
- PairedBudget2752.md: What would replacing the paired replays buy?
- PassBalance2752.md: Comparing central source passes with the census
- PayloadBlocks2752.md: Derive the signer payload from its field layout
- PaymentReview2752.md: Physical cuts used by the writer
- PhysicalRows2752.md: Coupling the four reader decisions to a fixed exposed record
- PhysicalUniform2752.md: One concrete grid for a reader with constant rows
- PinRows2752.md: Descending tile rows with fixed tests
- PlaneRows2752.md: Two bounded lookups for the six packed planes
- PolynomialInputs2752.md: Polynomial values and node projections without the routine
- PoolScore2752.md: The score of the final pool
- PoolTransport2752.md: Transporting room to the installed carrier
- PopulationReview2752.md: Checking the installed caller on one population
- PrivateReach2752.md: Main reach and the planned S replacements
- ProjectionTrees2752.md: Retaining the leaf decisions in Alias and Load
- R1bCheck2752.md: R1b check: higher-set congruences and common-request determinism of the lower tree calls
- RadiusRebuild2752.md: Rebuilding the radius bank from scalar continuations
- ReachBill2752.md: Vacuity audit of the six-block bill
- ReadPathFields2752.md: Numeric path fields of a retained visit
- ReadoutBefore2752.md: Use the same fallback for the final score
- RecordedUniform2752.md: From recorded zeros and actual owner orders to the reader
- RefusalTape2752.md: The refusal tape behind the two physical clients
- ReleaseChoice2752.md: One verifier witness for both release obligations
- ReplayRoutes2752.md: Three replay replacements after the ports
- ResourceLedger2752.md: Resource allocations for the 2,752-byte proof
- RetryService2752.md: Strict service bounds for honest signing at 2,752 bytes
- RingStage2752.md: Ordinary ring rows through the first seek
- RoleComparison2752.md: Where the extra 24.8 MB goes
- RollingExtrema2752.md: Extremal receipts and the least common archive
- RootApplication2752.md: Root application at the planned signing image
- RouteMenu2752.md: Which proof bounds can move?
- SPortReach2752.md: Which S ports have live predecessors?
- SPorts2752.md: S implementation handoff
- ScopeBridge2752.md: What the two-CPU forecast covers
- SectionSlices2752.md: Reuse the image words for section constants
- SectionTwoCorrections2752.md: Physical reader audit clarifications
- SeedPrefix2752.md: Rebuild the six seed rows without importing the planes
- SharedBuilder2752.md: Transport all three builder outputs with one comparison
- SignHT3LegacyCode2752.md: Two HT3 windows on the legacy signer
- SignIssuePaths2752.md: Issued signatures at one hash and one generated key
- SignedMenuReview2752.md: Direct construction at a matched member
- SizeRoutes2752.md: Ranked cuts after the planned replacements
- SourceNormalization2752.md: Normalize the five direct proof failures at the source boundary
- SourceReview2752.md: Source review of Z, W1 and A4 at 2,752
- StepRecurrenceMatch.md: The 26-level `step` recurrence: script against Lean
- SuffixSource2752.md: Direct source charge on the grid without a launch term
- SupportCuts2752.md: Imported support at 2,752
- SweepEight2752.md: Eight sweep brackets with a common predecessor
- SyntaxReach2752.md: Submission syntax inventory on the costed sources
- TOP2752_RECOVERY_TEST_NOTE.md: Execution Test & `A4` Audit of `Top2752Recovery.recover`
- TagPanels2752.md: Installing a quiet panel at a live tag
- TagReview2752.md: One leaf mass for the reader applications
- TailAndCardsReview2752.md: Tail sums and certificate card readiness
- ThreeQuiet2752.md: Quiet words for the three named roles at 2752
- TicketChainBound2752.md: Single-slot degree-sliced height-chain bounds for `initialRows` and `finalRows` at 2,752
- TicketPaths2752.md: Relating two descents on one issued ticket
- TopAssembly2752.md: Closing the capped 2752 security theorem
- TopEntryAndFrameReview2752.md: Isolated HT2 entry and deterministic head-frame statements
- TopInputs2752.md: The inputs of the 2,752 top theorem
- TradeRanks2752.md: Return on proposed changes after milestone C
- TrajectoryReview2752.md: One trial for the writer and the release
- TransportTagged2752.md: One settlement for tagged service at 2752
- TransportedMember2752.md: A single ordinary table for every use of a matched member
- TraversalCostPlan2752.md: Cost plan: modules 2–5 against SignLogAtRequestTraversal2752.md (w2-request-route 631696bacc)
- TrialScope2752.md: Transporting the launch and last writer to the grid oracle
- TrialUnion2752.md: Four edits against the same residual plan
- TrioFaceOnly2752.md: One latest estimate suffices for both clients
- TrioReuse2752.md: One Trio estimate for the overlapping loads
- TurnAndStepReview2752.md: Independent checks of the last turn and search length
- Untimed2752.md: Which untimed modules to measure next
- UntimedRuns2752.md: Keep the shared instruction facts on the timed path
- UsableRecord2752.md: The usable flag through a record map (UpperLaw §6.2)
- VisibleAnswer2752.md: Which upper words are visible?
- VisitSelector2752.md: Which failed visits can be installed without changing successes
- VisitedUniform2752.md: One visited reader on the existing log domain
- WriterStage2752.md: Active writer and oracle transfer audit
- WrittenCoverage2752.md: Written coverage of `images2752.Security` at 2,752
- ZRSlots2752.md: `ZR`, the slot weights and the acceptance of the 2,752 strict sheet
