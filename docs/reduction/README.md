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
