# Closing security at 2,752 bytes

Source inventory at main `ed4c550a1`, 30 December. Start with the
[checklist](../CHECKLIST.md) and the **dated update** in
[OpenMath](OpenMath2752.md). Later source takes precedence over the older
risk list. This is a read of declarations and proofs, without builds.
Branch tips below are source references, not validation results.

The deliverable is a theorem in namespace `Alias29.U2752` whose entire
type is `images2752.Security`. [SecurityClose2752](../../src/SecurityClose2752.lean)
already uses the requested name for a four-argument theorem. Rename that
one to `images2752_security_of_inputs` or use
[images2752_security_of_bills](../../src/SecurityBands2752.lean) internally
and free the requested name. No section variables, typeclass assumptions
or record parameters may escape. The last proof should have this shape,
where the three local names stand for **closed** suppliers.

```lean
theorem images2752_security : images2752.Security :=
  images2752_security_of_bills reader2752 low2752 high2752
```

**Main** classifies the concrete row. **Proved** means the indicated
result has a proof in source. **Stated** means a field, binder or
conditional theorem specifies the obligation but its actual supplier is
open. **Missing** means a new statement, instance or image change is
needed. **Sol** means transcribe the cited argument at the indicated
type, after its inputs are available. **Strong** means a concrete
construction, compatibility argument or invariant still needs work.
**Port** means reuse existing branch Lean and check it on integration.
A declaration-qualified field or argument below denotes its entire type,
including the preceding dependent binders. Note names omit `2752.md`.
A dash in the branch column means no additional supplier located in the
reviewed tips.

## Source map

Branch codes in all tables expand as follows. Names
are under `bramcohen/` with the prefix omitted for readability.

| Code | Branch and inspected tip | What to take |
|---|---|---|
| B | `w2-a5-integrate` `bd765d297f` | Capped image switch, A5 history and fronts, lower search, LowerReturnLoop.together and SearchSpan.finish. The integration tip reverted the HT3 launch glue. |
| C1 | `opus-c1-links` `220d338c76` | HeapEndUnique.complete_unique, HeapLinks, HeapSearchOffer.search conditional on FramedRuns. |
| H1s | `opus-h1-s11` `63a354e814` | CapIssue search and owner loops, refusal and callback frames, selected_result. |
| W12 | `w12-cap-walk` `3ab196cc68` | CapOwnerClose.owner from Walk, CapWalkBudget, CapWalkDescent and CacheOK.physicalLinks. |
| W8 | `w8-child-insert-b` `ed91b01d97` | CapChild normalized launch, HT0 target and targetOwner, owner installation and cache premises. |
| W11 | `w11-physical-supplier` `2c1b0c3c05` | RetainedWireBounds, LargeFirstRead and transport. Particular retained cell, not all heavy rows. |
| I17 | `astra-w17-history-lean` `fd8359741a` | InteriorHistory matching, trace, carry and positive_product. |
| L18 | `astra-w18-step-lean` `f3ea2de062` | HeapStepFrame, HeapFrameRun.search_det_paid, charged seven-case traversal. Overlaps B. |
| G1 | `opus-g1-sign-stack` `afd82582ef` | Includes `opus-g1-ht3walk` work (First.walk, handoff, walk_done and sign_done). Deliberately leaves image switch T separate. |
| E1s | `opus-e1-selection` `882261c220` → `e9265d769a` | RetainedSelectionCheck.selection_of and SelectionTabs. |
| E1t | `opus-e1-transport` `56843b4c5c` → `1b6c242561` | RetainedTransportCheck.spec_of and spec_of_triples. |
| D1f | `opus-d1-front-sieve` `3ebc958831` | RetainedFrontBound.rowB_eq for 20 rates. Distinct from the optional D1 area route. |
| P19 | `astra-w19-a5-permit` `3e6f3dcb0` | A5OwnerRank, HeadWrite, RootScan, OfferPair and Held. Needs the owner support files from the integration tree. |

## End-to-end dependency table

| ID | Main | Exact required result | Branch | Next proof |
|---|---|---|---|---|
| T | Missing | `images2752 = SignerLog.sub` | B, H1s, W8 | Port Images2752 and SignLogImage2752 together. Use `SignerLog.sub_eq.symm`. Main uses Signer.image. Keep one copy of legacy2752. B defines it and the four legacy2752_* lemmas in both Images2752 and LegacyImages2752. If keeping the block in Images2752, reduce LegacyImages2752 to a re-export. Neither G1 nor w10-capsplit at 9c1dd1ff6 closes T. Size equality alone cannot transfer the experiment. |
| G | Proved | `∀ h sk, 380724 ≤ Alias29.Contest.calls h (Alias29.Contest.machinePrograms images2752 .keygen sk)` | — | KeygenFloor.hkg in Uniform2752KeygenPrefix. Keygen unchanged by T. |
| X0 | Proved | `RankStepHoldsNarrow` and chosen root costs | — | Uniform2752FinalPProductRankSlicesAll and RootCostV5N. The 40 Product and 44 Aligned cells need no new supplier. |
| R | Stated | `∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ), 380724 ≤ Q → Q - 2 ≤ 2^127 → Reader2752 a Q` | B for T | Sol after R1–R11. Apply LogReader.ofRecord with the same four rows, RowFactors and T. |
| M | Stated | `10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375` | I17 partly | Sol after W, J3, L. Use images2752_low_bill with F = 1136, J = 4271/2, L = 1144. |
| H | Stated | `10^6 * largeBill coreHeavy ≤ 71358/100` | W11 partly | Sol after H1–H3. Apply LargePort.heavy_of_retained to its four estimates. |
| X | Missing | `Alias29.U2752.images2752_security : images2752.Security` | — | Sol after T, R, M, H. SecurityBands supplies G and X0. |

## Honest input and call floors

These feed R8 and R9. Use the same hash, secret, generated key, two-pass
top tree and actual capped signing program throughout. The older fixed
26-attempt joint tail cannot substitute for the moving limit.

| ID | Main | Exact required result | Branch | Next proof |
|---|---|---|---|---|
| K1–K4 | Proved | `∀ h sk, ∃ pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk` | — | Top2752KeygenTieFull.total_2752. For images2752_complete use tie_fits and path_of_tie_at (tie sk) rfl (tie_hm sk). No new first-pass theorem needed. |
| S1–S2 | Stated | Common `fuel` and `slots` of SecurityClose2752.images2752_complete.issue | H1s | Sol, SignLogCapIssuance §§1–3. Use absolute fuel 2^25 and 15 paid slots, i = 2^25 − n, j = 15 − k, limit 2^25 − j·2^21. Keep 26 − (j+1) only where the physical Request reads the log counter. |
| S8–S10, S12 | Proved | `wire`, salt query, `accepts` and `∀ h m pk, Issued.Verify images2752 wire h m pk (query m) (accepts h m pk)` | H1s | Reuse SignIssueWire2752.layout, wire, accepts, verify and stamp_same. Port their image references with T. |
| S11a | Stated | For all h sk m pk, keygen output some pk implies `Issued.Signing images2752 wire h sk m (query m) (accepts h m pk) (2^25) 15` | H1s | Port SignLogCapIssueStatement.Statement with query = Issued.SplitSalt.ask and the paid scan paths. Sol for VisitsCap exactly as displayed in SignLogCapIssuance §1 and the one-scan induction §§2–3. The older Visits' with the old counter is insufficient. |
| S11b | Missing | On every actual selected branch supply selected_result.typed, lo, hi, pad and `(evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack sig))).output = some ()` | H1s, B, W12 | Strong for the writer-to-verifier witness at the actual generated key. SignLogCapIssuance §§4–7 and SignIssuePaths give local inversion steps for Sol. selected_result assumes the last equality. |
| A2–A4 | Proved | For every sk, probability of `capPlan.lost sk` ≤ 717 / 2^142 | — | Top2752LostBound.keygenTie_lost_bound. capPlan is definitionally the narrowed KeygenTie.plan. Alternatively apply plan_lost_bound with capPlan_model. SourceReview A4. |
| A5 | Stated | `∀ sk m, Pr[fun r => r.1 = false ∧ r.2.output = none \| withRandomOracle (CostBound.joint (capPlan.lost sk) (SignerLog.sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395` | B, W8, C1, L18, P19 | Sol after the three suppliers below. Use SignLogCapTail2752.cap_tail_le at a single visit and stage family. |
| C | Stated | `SignerLog.sub.Completeness` | B for T | Sol after K, S11 and A. Apply images2752_complete and transport by T, or completeness_of_lost_key_run with total_2752 and Issued.verify_sign. Use frames_only_budget. The sum is 725 / 2^142. Keep every message for each fixed key. |
| F | Missing | `∀ sk m h, (evalWithAnswerFn h (machinePrograms images2752 .sign (sk,m))).isSome = true → 3217187 ≤ calls h (machinePrograms images2752 .sign (sk,m))` | H1s, W12 for traces | Strong for the capped successful-path decomposition. Sol for fill_floor and the retained-run sum in Uniform2754WorkerThreeSignCallFloor §§5–6 after replacing its Signer.image execution. Include repeated calls. |

### A5 and the shared machine work

Use the three binders of [cap_tail_le](../../src/SignLogCapTail2752.lean).
In the following rows `sub` means SignerLog.sub. B and P19 note names
refer to the branch copies where absent on main.

| ID | Main | Exact supplier or local goal | Branch | Next proof |
|---|---|---|---|---|
| A5s | Stated | `∀ sk m, CapStageModel sub visit S sk m` | B | Sol, SignLogTarget and SignLogStageLocations. Use ofLocations with loaded, Guarded guardAt, StageFlags and StageLocations for every D with Covers D. Derive replay with the actual mark, salt and visit. |
| A5r | Stated | `∀ sk m μ, HasCappedRows sub visit S sk m μ` | W8, C1, L18, B | Strong at the installed first-pass interface shared with R2–R3. For every D enlarge to E with D ⊆ E, Covers E and Nonempty (ActiveCappedRows sub visit S sk m μ E). Supply its first field for all Active/ReadyCap histories, selected p, eligible k and replacement w. SignLogRowRate, ReaderShortListsLog. |
| A5c | Stated | `∀ sk m, CapActualCover sub visit sk m` | B | Sol for SignLogActualCover induction once the live stopped paths are supplied. On a real top pair and missing output prove gaveUpCap = true. Include skip, paid failure and limit, excluding timeout. |
| Boot | Missing | B SignLogA5BootGoal.returnedRootsGoal or returnedBoundsGoal, then launchGoal | G1, B | Strong for actual HT3 scan-to-root provenance, loaded banks and saved data. Sol for SignLogWalkWritesReview and SignLogRetryBanksReview local path extensions. A fixed segment to done does not export the reached root or copied cells. |
| Lower | Missing | B SignLogA5Projected.LowerReturns x d w l y u s for every argument | B, C1, L18 | Port commonSeek, together and search_det_paid. Sol for the three-lane assembly in SignLogLowerReturnsReview after keeping the same priced decision, occupied children and bank frames. Strong for any missing frame or successful selected-path witness. Quantify over f after Launch and Entry. |
| Lower projections | Missing | `Reports f x.v s l y x.p (baseAt x.p l) (chosenAt x.p l) (reportSteps l)` and `ProductAt x l y s` | B | Port reportsAtHash and LowerReturns.product. Use the replacement oracle for W8, x.h for lowerBodyFromReport. Keep nextBank, TopBank and sourceBounds. |
| History | Missing | B SignLogA5History.history and Front at both owner seeks, including Stored, Prior, HeadTrail.Inputs and marks | B, P19 | Port history, Front.tables and fresh counters. SignLogA5Review, SignLogA5OwnerReview. The historical prefix stays under x.h. |
| Owner | Missing | P19 `Advances x a b I` and `I a b n` with n ≤ 507441643, then `pairBudget x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580)` | P19, W12, W8 | Strong for the concrete phase invariant, menu certificates and aggregate event counts. Sol for the reviewed rank, RootScan, HeadWrite and OfferPair local transitions. SignLogAtRequestTraversal and SignLogA5OwnerReview give 114772490 spare conditional on counting all 24500 attempts including terminal failure. |
| Owner return | Missing | `pairedCounted h p s (ownerStart v r a p y) 700000000` and ownerBodyFromPair's 359-step prelude, frame, counts and bank | B, P19 | Port SignLogA5Budget.ownerBodyFromSeeks after Owner. It composes Front directly and supplies the full owner conclusion. Sol for trace concatenation and packet permission via SignLogA5Permit, goodAtIff, goodLoop and goodFinish. Prove permission at every actual hash input. |

## Reader

Fix a and Q as in R. Work with one D, one row family, one set of tags
and one population throughout. The exact constructors are
[physicalReader](../../src/Uniform2752ReaderLogAssembly.lean) and
[gridBounds_of_gates_pop](../../src/ReaderPopulation2752.lean).
Use the latter's full binder list for the names in the table. The
population migration is on main. The fixed-exterior I and L inequalities
in the older route are too strong because the exterior fixes the tape.

| ID | Main | Exact required result | Branch | Next proof |
|---|---|---|---|---|
| R1a | Stated | LogReader.Dm, hDm, Ut, Us, Ub, Uo and retained_transfer.sites, covers | B | Sol, ReaderRowsLog §§1–3 and ReaderLocalInputs. Enlarge D before sampling to contain logDomain, seed requests and all honest-test footprints. Define rows even off support. |
| R1b | Stated | UpperRow.enabled_hi, e_hi and OwnerRow.t_hi, nb_F for those rows | C1, L18, W8 | Strong for actual common-request determinism including occupied child slots, saved payloads and owner cache. Port complete_unique on its completed lower runs only. Sol for the higher-set projections in ReaderRowsLog §3 after that interface. |
| R2 | Stated | For each of LogReader.ft, fs, fb, fo, supply sp, short, pairs, carry, loss in Uniform2752MaskFirstFacts | W8, C1 | Sol, ReaderShortListsLog §§2–3, old-width stopping and conditional fresh slots. Use the nondraw component alone for the injection on every nonshort input. Strong for tying the capped and old machine prefixes to that split if the projected execution is absent. |
| R3u | Stated | UpperFacts.issue at 3, 2, 1 for every replacement v satisfying nonshort and nonexhaustion | B, C1, L18 | Port the deterministic charged lower traversal. Sol for ReaderFirstPass and ReaderIssueBuckets local windows after linking the actual installation. Exclude membership in U.zeros for each completed run. |
| R3o | Stated | OwnerFacts.issue at 0, yielding Uo.exitOne on the installed replacement | W8, W12, P19 | Strong for targetOwner's TipUnique, Good, no overflow, Choices, RingFields and actual finite owner progress, even for unvisited rows. Sol for SignLogCapChildInsert and ReaderIssueBuckets window and cache lemmas. W12's Walk → OwnerWithDecode is a cost implication. |
| R4 | Stated | `T.Represents (avgKeys nu (Experiment.original D))`, hu, full for F = productFail (L2752 D) (W2752 Ut Us Ub Uo) | — | Sol, ReaderMeasureProof §§1–4, ReaderMeasureFinal, ReaderTagLaw. Supply Marginal.projection and at_key, use prepared. Prove live implies usable and the converse at positive mass. |
| R5 | Stated | `RowsPremise D Ut Us Ub Uo` and `RowFactors (D := D) κ Ut Us Ub Uo` | — | Sol, ReaderAssembly, ReaderRowsLog and Uniform2752ReaderRecord. Give the diagonal joint law and decision projections. For the same row definitions supply rep, top, suffix, branch, owner at referenceTable. fixedFactors requires literally constant rows. |
| R6 | Stated | `panels : T.B → PhysicalTag SignerLog.sub.sizes I`, all finite instances and the slots of physicalReader | — | Sol, ReaderServiceRule and ReaderComparison. Construct leaf : T.B → ReaderLeaf. Use Uniform2752ReaderLogPrice.panels, panels_service and walk_price for the exposed service argument. preparedReader packages Msg, C, coin, v, adv, amount and cmp. |
| R7 | Stated | `G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateOff sz K V`, hΔ and hk | W8 for owner data | Sol for CM, PM, FF and placeT in ReaderMeasureProof §§2–4 and ReaderPhysicalPlaces. Strong for the installed data in Uniform2752ReaderPhysicalGates.Data, especially history-indexed releases, hidden, available, VarSel, FixedIn, ValOut, UniqueM and upper live operand equality. Check all four families. |
| R8a | Stated | `logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X)` | — | Sol, ReaderGridTransfer §6, ReaderMeasureProof §4. Apply retained_transfer with C and R1a, then compare installed to gridMean X by the common exchange. Keep the honest test and coins joint. |
| R8b | Stated | GridBounds.count and source, with the same X, fee, η and Us for every default b₀ | — | Sol, ReaderMeasureProof §§3–5 and ReaderR9Proof §1. Unusable cardinality is lostMass F Tg times card Ω₀. Bound the mean fee plus marker by the weighted restAt sum for those slots. |
| R9a | Stated | gridBounds_of_gates_pop.x1, hX, lastWriter, fits, hIL | H1s, W8, B | Strong for the concrete capped writer, F and honest invocation trace. Sol for ReaderR9Proof §2, ReaderIndexedPackets and ReaderSupply2752.signSplitKG_launch on those witnesses. Count every indexed occurrence. |
| R9b | Stated | gridBounds_of_gates_pop.so and signal at every usable exterior and both key coordinates | H1s, W8 | Strong for the installed verifier release and same signed opening. Sol for ReaderR9Proof §3 with ReaderUpperRecovery and ReaderAndHistoryReview. HT0 uses the recorded active owner draw. A pair of earlier endpoints from tp_index does not identify one issued buffer. |
| R9c | Stated | gridBounds_of_gates_pop.hI_pop, hKb and hL_pop | — | Sol, ReaderPopulation, ReaderPopulationPath, ReaderProjectedMarkers, ReaderR9Proof §§4–5. Use Population.grid_risk, grid_slots, grid_links. Sum I and L over the population. K remains per exterior with factor 119808. Supply actual launch, marker and good-map hypotheses from R9a–b. |
| R10 | Stated | hD0, hM, hA, hJ, d0, m0, a0, z0, j0, eD, eM, eA, budget of gridBounds_of_gates_pop | — | Sol, ReaderMeasureProof §5, ReaderInputLaws and ReaderStepFees. Supply the same D0, M, A, H0, Z, Hu, Kc, star and Jx. Count first live hits, with zero extension outside usable draws. |
| R11 | Proved | Conditional assembly from `∀ b₀, GridBounds F T Q (slots T a Q panels b₀) hu Us X fee η` and transfer | — | gridBounds_of_gates_pop after R7–R10, then physicalReader with R1–R6. law_of_facts and the grid fee absorption are internal. The physical instances remain open. |

## Heavy bill

Use the four **exact binders** of
[LargePort.heavy_of_retained](../../src/Uniform2752LargeRetained.lean)
at q = i+1, i ∈ range 98, live k i. This avoids creating a second
Prices table. The retained spill in each row is part of its type.

| ID | Main | Exact required result | Branch | Next proof |
|---|---|---|---|---|
| H0 | Proved | Pointwise → physical_direct, arithmetic_direct → heavy_of_pointwise | — | Uniform2752LargeDirect and LargeRetained discharge the common reconciliation, revised sums and spill. |
| H1 | Stated | sweepRetained, q ≥ 46, W times (sweepCharge + retained regular probability) ≤ sweepTicks | — | Sol, RetainedH1 §2 and RetainedRows. 78 live rows. Totals 1199707, 4037459, 47150. |
| H2 | Stated | firstRetained, q < 46, W times the allowed sum over range 26 plus spillS inside the product ≤ firstPrice | W11, D1f, E1s, E1t for (1,29) | Sol, RetainedH1 §3, RetainedContact and HeavyReview. Supply all 51 live rows including the split cell. Total 388974387. |
| H2m | Stated | middleRetained, q < 46, W times the allowed sum over Ico 26 36 ≤ midPrice | Same as H2 | Sol, RetainedContact §§1–10 and HeavyReview. Transport compulsory arrivals and exact masks. The 9256927 allocation has 8217 spare. The separate 21242 spill is already charged. |
| H2 split | Missing | W11 Retained.Recorded.Tables.front, middle and transport at every supported e,j,b and j < s < 36 for middle | W11, D1f, E1s, E1t | Port rowB_eq, selection_of and spec_of_triples. Sol for finite checks and index conversion at the exact domains in Uniform2752RetainedWireBounds. Supply frontCheck, Selection and TransportSpec, then first_bound_of_tables and middle_bound_of_tables. A checker implication still needs its true evaluations. |
| H3 | Stated | finalDate, q < 46 and j ∈ Ico 36 44, `W k q * prob q (deepAt j k q) ≤ dateCap k q j` | — | Sol, FinalDate and HeavyReview. No retained restriction on these 408 cells. Use stop 44, total 114961936 with zero spare. |

## Retain, joint interior and late bill

| ID | Main | Exact required result | Branch | Next proof |
|---|---|---|---|---|
| Z | Stated | `CommonPairRows`, i.e. `∀ t : Fin 28, 3 ≤ t.val + 1 → commonPairRow t ≤ pairCap t` | — | Sol, Uniform2754WorkerThreeGroupedPair §5, TicketChainBound and SourceReview. Use triangular support, installed fuel 521 and the corrected height-zero case. Certify the 26 individual bounds. |
| W1 | Missing | 69 bounds `widthCost S t i ≤ (U : ℚ) / 10^9`, t = q−1, q = 6–28, i : Fin 3 | — | Sol, WalkReceiptCorrection §§2–4 and SourceReview. Use settingsAt through q = 19, then WalkBill §6. Supply six Stored premises. WalkPort.Receipt needs U+6 with the corrected ceilings, or pass the bound at U directly. Certify prefix, transition and terminal upper keys. |
| W2 | Proved | Reuse.check_grid and ready_grid at the same cuts | — | Uniform2752WalkGuardGrid, specialize for the 27 late setups. |
| W3 | Stated | `dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6` | — | Sol, WalkTerminalCaps and WalkReceiptCorrection, close the grid from W1–W2. |
| W4, W | Proved | CommonPairRows and W3 imply `(∑ i : Fin 26, Ordinary2754.retainedAt i) ≤ 1136 + 123/1000` | — | Uniform2752RetainAssembly.retainOfCommon. Its pairSum is 1016573717 / 10^6. Z and W3 still need suppliers. |
| J1 | Stated | PathsAt.pos, valid and the pointwise `Covers p` of BandPort for the actual indexed families | — | Sol, InteriorJointClosure §2 and InteriorJointReview. Use Uniform2752InteriorJointPaths.Family.cover after giving the actual positive support, filling, path keys and simultaneous distinctness. |
| J2a | Stated | Uniform2752InteriorBandProgramSound.BandProof.inputs, prog, v, e, trace, checks, recur and eval at matrixKernel | I17 partly | Sol, InteriorJointClosure §§3.1–3.3, InteriorLoadBound. Supply Checked, RecurTarget, Ends, MixFit, EntryFit and the rounded evaluation at previous k q c. |
| J2b | Stated | BandProof.pay for every trace u, summing the entire selected fibre multiplied by `(16 * 2^k.val : ℚ)^q * 2^200` | I17 | Sol, InteriorJointClosure §3.4 with InteriorHistory, InteriorHistoryReview and InteriorJointReview. Preserve forced and extra arrivals, suppressed edges and multiplicity. Only assert L ≥ q at live dates. Complete the mapping to the 6032 trace states and the physical entry certificates. |
| J3 | Missing | `2^20 * totalCost exactRows ≤ 2233210306` and hence `totalCost exactRows ≤ 4271/2` | I17 upstream | Sol, InteriorJointClosure §4, InteriorHandoff and InteriorJointReview. Certify all 75 PairBound cells, then sum 2220768243 plus spill 3752528. Scale once by 257/256, round up. Use BandProof.bound and multiply back before the original price comparison. |
| L | Proved | `lateSum ≤ 1144` | — | Uniform2752LatePort.lateSum2752 includes direct and batched comparisons. |

The chosen J cap is 2239234048 ticks. The scaled bound leaves 6023742.
It does **not** imply the 2224520771 premise of images2752_low_bill_of_ticks.
Use the generic fold in M. Use the same target for the rank instance, reader and bills.

## Scope and handoff

After T, prioritize the common HT3 launch and lower/owner witnesses.
They feed A5, S11 and R1–R3. Keep the R9 release and writer proofs
attached to the same endpoints. In parallel the retained cells, 69
receipts and 75 joint comparisons can be transcribed independently.
A conditional wrapper, a numerical replay and a branch file are three
different forms of evidence. None by itself closes a physical premise.

K5–K7, S3–S7, A1, certificate resource gates, the alternative H4
count test, D1 area schedule and revised triple chain are outside this
security route. A local cost or stop bound used by A5 or S11 is still
required. Do not import the entire termination or average-moment chain
solely to get completeness.
