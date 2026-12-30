# Assumptions of the 2,752-byte security theorem

Source audit at `33de913e3b`. The starting point is [Alias29.U2752.images2752_security](../../src/SecurityClose2752.lean#L66). **Three arguments still need witnesses on main** — the reader, the low bill and the heavy bill. The fourth argument has a proof. This is a dependency audit of the fixed submission. A result about another signer, an arithmetic replay or a proposed declaration in a note does not discharge a Lean premise.

Below, **open** means no complete supplier found on this snapshot. **Unreviewed** means I found no independent acceptance of the stated claim in [CHECKLIST](../CHECKLIST.md), [OpenMath](OpenMath2752.md) or the reduction notes. **Partial** identifies the part actually reviewed. Review of a conditional argument leaves its hypotheses open. I follow one sufficient set of suppliers for each argument and distinguish alternative interfaces. Witness data in the tables must be chosen together.

## The outer application

[security_images2752_rankStep](../../src/Uniform2752FinalPProductRootCostV5N.lean#L110) supplies `rootCostV_chosen` to [security_images2752_rootCostV](../../src/Uniform2752SecurityImagesRootCost.lean). The implicit rank fact is [rankStepHoldsNarrow_fact](../../src/Uniform2752FinalPProductRankSlicesAll.lean). The aligned and Product cases thus supply `rc` for every chosen cell. `tbounds_of_rootCostV` turns it into the three target bounds `hT` used by [security_images2752](../../src/Uniform2752SecurityImages2752.lean). Its two small-budget branches use `security_below_keygen_of` and `machine_experiment`. The remaining branch feeds the reader fields and both bills to `security_2752_targets`, then `security_of_leaf`. No further scalar, rank or cell hypothesis escapes this application.

| Argument | Exact obligation | Supplier |
|---|---|---|
| `hkg` | For all hashes and secret keys the fixed keygen machine makes at least 380724 calls. | **Proved** by [KeygenFloor.hkg](../../src/Uniform2752KeygenPrefix.lean#L618), already applied in [images2752_security_of_bills](../../src/SecurityBands2752.lean). |
| `hH1` | `10^6 * largeBill coreHeavy ≤ 71358/100` | Open, [RetainedH1](RetainedH12752.md), unreviewed. |
| `hM1` | `10^6 * (5713/4002) * tableCost repairRate ≤ 10375` | Open, [LowBalance](LowBalance2752.md) and [InteriorJointClosure §1.2](InteriorJointClosure2752.md), arithmetic bridge proved, inputs partially reviewed. |
| `R` | For every adversary and natural Q with `380724 ≤ Q` and `Q − 2 ≤ 2^127`, construct `Reader2752 a Q`. | Open, [ReaderAssembly](ReaderAssembly2752.md) and [ReaderPreparation](ReaderPreparation2752.md), partial coverage detailed below. |

## Heavy bill

[LargePort.heavy_of_retained](../../src/Uniform2752LargeRetained.lean#L20) supplies the unrestricted rows of `heavy_of_pointwise` by the sweep, early and middle spill lemmas. Its four remaining comparisons are all over live `k,i`, `i < 98`, with `q = i+1`. Multiply each left side by `W k q`. The restrictions use `MiddleBand.physical k q`.

| Open argument | Quantity and cap | Paper proof and review |
|---|---|---|
| `sweepRetained` | q ≥ 46, sweepCharge plus probability of regular and sweepAllowed ≤ sweepTicks. | [RetainedH1 §2](RetainedH12752.md), [RetainedRows](RetainedRows2752.md), unreviewed. |
| `firstRetained` | q < 46, sum of probabilities of deepAt j and allowed over j < 26, plus spillS at the event width, ≤ firstPrice. | [RetainedH1 §3](RetainedH12752.md), [RetainedContact](RetainedContact2752.md), unreviewed. |
| `middleRetained` | q < 46, restricted sum over dates 26 through 35 at most midPrice (no extra spill in this row). | [RetainedH1 §3](RetainedH12752.md), [RetainedContact](RetainedContact2752.md) and [RetainedRows](RetainedRows2752.md), unreviewed. |
| `finalDate` | q < 46, for each 36 ≤ j < 44 the unrestricted probability of deepAt j is priced at most dateCap k q j after weighting. | [RetainedH1 §4](RetainedH12752.md), [FinalDate](FinalDate2752.md), unreviewed. Use the corrected 408 caps discussed in [OpenMath §4](OpenMath2752.md). |

## Low bill

Use [images2752_low_bill](../../src/SecurityClose2752.lean) → [hM1_of_fold](../../src/Uniform2752LocalFourHM1Fold.lean) with F = 1136, J = 4271/2 and L = 1144. The three cap tests `hF,hJ,hL` are rational arithmetic. [lateSum2752](../../src/Uniform2752LatePort.lean#L99) proves `late : lateSum ≤ 1144` outright. Alternatively [images2752_low_bill_of_bands](../../src/LowBalance2752.lean) accepts the same retain and late bounds and 2530580843 joint ticks. The older `images2752_low_bill_of_ticks` asks for the much tighter 1023.28 before fee. A proof at 1136 cannot use that wrapper.

### Open retain — sum of retainedAt over Fin 26 ≤ 1136 + 123/1000

[Bulk.retain_natural](../../src/Uniform2752LocalFourM1.lean#L96) uses unit 2⁵⁰⁰, so `hu` is immediate. Use D = 1016.573717 and T = 114.847216979. Then D + T = 1131.420933979. The newer pair of estimates replaces both numbers together in [LeanRemaining W](LeanRemaining2752.md).

| Input | Required statement | Paper proof and review |
|---|---|---|
| `direct` | directPrice at 2⁵⁰⁰ of Temperature.joint sharedRaw.expand ≤ D. Sum the 26 nonzero load bounds zRow ≤ groupedPairRow ≤ pairCap. | [GroupedPair §§1,5](Uniform2754WorkerThreeGroupedPair2752.md), unreviewed source comparisons. |
| Z, direct rows | Bound the actual initialRows and finalRows by the grouped prices at each q = 3…28, using the reachable count restriction for zMax. | [RetainGrouped](RetainGrouped2752.md), [RetainGrid](RetainGrid2752.md), [TicketChainBound §§3–4](TicketChainBound2752.md), unreviewed for this estimate. |
| `terminal` | dutyPrice of naturalDeck gridUnit ≤ T via the 28 load caps. | [RetainJointPort](RetainJointPort2752.md) and [Walk bill §6](Uniform2754WorkerThreeWalkBill2752.md), unreviewed at the revised caps. |
| W1, W3 | At the source cuts, pay the small loads and all 69 width/load comparisons q = 6…28, combining the joined sum through 19 and the whole-flight bound from 20. | [Walk bill §§1,3–6](Uniform2754WorkerThreeWalkBill2752.md), [WalkPort](WalkPort2752.md), unreviewed. [Source definitions](../../src/RetainSourceDefs2752.lean) alone give no numeric receipts. |
| W4 | Identify the two sets of rows with the same physical source and thresholds before adding fees. | [RetainSource](RetainSource2752.md), [RetainJointPort](RetainJointPort2752.md), unreviewed for these caps. |
| Cap sum | The chosen load caps sum to 114847216979 billionths. | [Walk bill](Uniform2754WorkerThreeWalkBill2752.md), unreviewed table arithmetic. |

The guard calculation W2 has a [grid proof](../../src/Uniform2752WalkGuardGrid.lean). Applying it to the same settings is part of the identification. On the alternative [warm route](../../src/Uniform2752LightWarmTerminal.lean), `warm` requires the retained sum ≤ W + dutyPrice E + 123/1000 for every Due deck E. [WarmFee](WarmFee2752.md) payment was reviewed, [WarmCharge](WarmCharge2752.md) and [WarmFold](WarmFold2752.md) were reviewed conditionally. These reviews do not certify the new direct rows.

### Open joint — totalCost exactRows ≤ 4271/2

[InteriorJointClosure §§1–4](InteriorJointClosure2752.md) proposes a pair total through [joint_of_rows](../../src/Uniform2752InteriorFoldRows.lean). Its 2224520771 ticks, or 2233210306 ticks with the [share handoff](InteriorHandoff2752.md), fit 2239234048 ticks. This uses 2²⁰ ticks per unit. For the looser Bands allocation the fully stated [joint_of_kernel](../../src/Uniform2752InteriorBandAssembly.lean) gives a different last step. Its `pos,dom,hf,cert` split as follows.

| Open input | Required statement | Paper proof and review |
|---|---|---|
| J1, [PathsAt](../../src/Uniform2752InteriorBandSchedule.lean) | Choose finite paths, key and mass. `pos` gives nonnegative mass and `valid` gives a valid key wherever a member has nonzero mass. | [InteriorJointClosure §2](InteriorJointClosure2752.md), unreviewed. |
| J1, `dom` | On interiorD and Helpers.A the selected schedules sum to at least one for q = 4…28. Supply pointwise cover and use PathsAt.dom and nonneg. | [BandCover](BandCover2752.md), [InteriorJointClosure §2.3](InteriorJointClosure2752.md), unreviewed. |
| J2, `hf : Sound` via [sound_of_programs](../../src/Uniform2752InteriorBandProgramSound.lean) | For each case, `cost` bounds the double average of each member's mass by its price and `proofs` supplies a finite BandProof. | [InteriorJointClosure §§2–3](InteriorJointClosure2752.md), unreviewed. |
| `BandProof.checks,recur,eval` | Choose inputs, prog, v, e and trace. Prove program checks, RecurTarget and roundedValue = some kernel value at previous. | [InteriorJointClosure §§3.1–3.3](InteriorJointClosure2752.md), [BandPacked](BandPacked2752.md), unreviewed for the physical instance. |
| `BandProof.pay` | For every trace, bound the sum of prices scaled by (16 · 2ᵏ)ᑫ · 2²⁰⁰ over its entire fibre by the program allowance. | [InteriorJointClosure §3](InteriorJointClosure2752.md), unreviewed, specifically flagged in [OpenMath §5](OpenMath2752.md). |
| J3, pair plan | Bound the kernel by the affine envelope and the 75 weighted width/load sums including spill, then sum their ceilings. | [InteriorLoadBound](InteriorLoadBound2752.md) sieve and 208 points reviewed. [InteriorJointClosure §4](InteriorJointClosure2752.md) and handoff unreviewed. |
| J3 alternative, `cert : Certified f` | At every selected case q = 4…28, f at previous ≤ xOf (bandsAt k q) c. | [BandPort](BandPort2752.md) describes the individual fallback. No review found for a complete casewise certificate. A pair total alone does not establish this stronger comparison. |

[Helpers](../../src/Uniform2752InteriorFoldHelpers.lean) supplies A, B₁…B₄, h₁…h₄ and cover for joint_of_rows. [spill_ceil and spill_ceil_sum](../../src/Uniform2752InteriorFoldSpill.lean) supply the spill part hsp and its sum. J3 must still give `hcs` for the weighted probability of interiorD ∧ A and `total` for the combined prices. The independent replay of [InteriorFold](Uniform2754WorkerThreeInteriorFold.md) recorded in [CHECKLIST](../CHECKLIST.md) concerns another schedule. Neither that replay nor the per-load review verifies the full conditional chain above.

## Reader

### Which program is being read?

[images2752](../../src/Images2752.lean) uses `Signer.image`. [LogReader.ofRecord](../../src/Uniform2752ReaderLogRecord.lean) requires **`same : images2752 = SignerLog.sub`** in addition to row factorization. **Uncovered for the fixed images.** [ReaderR9Proof introduction](ReaderR9Proof2752.md) explicitly distinguishes the baseline, [SignerLog.sub](../../src/SignLogImage2752.lean) and the proposed capped log submission. Equality of sizes, keygen and verify does not supply submission equality. There is a direct fixed-image route below which avoids `same`. It still needs evidence about the baseline signer wherever the cited papers use logging or a cap. Changing the target would require rechecking the outer application.

[Reader2752](../../src/Uniform2752SecurityImages2752.lean#L87) is data, even for fields the final proof does not project. Follow [physicalReader](../../src/Uniform2752ReaderPhysical.lean#L57) → [preparedReader](../../src/Uniform2752ReaderAssembly.lean#L42). The budget gives `low,hi`. The row facts give `law_of_facts`, then `active_exists` gives the idle representative. `slots` and `PhysicalTag.paid` discharge `idle,paid`. [fineMap](../../src/Uniform2752ReaderRecord.lean) supplies `Bx,recMap`. Message and the optional tag paired with a tape supply `Msg,C,fMsg,dMsg,fC`. The paired tag law, slot input, player and tag expectation define `coin,v,adv,amount`. `prepared_comparison` gives `cmp` and `grid_top` gives `top` from the bounds and transfer below. These steps need no separate comparison or fourth fee premise.

### Rows and records

All four rows and facts are needed uniformly, including off support. The physical constructor first takes rows indexed by raw table and secret key and uses the following factorization to turn them into key-record rows.

| Input | Required statement | Paper proof and review |
|---|---|---|
| `Dm,hDm` / `D,domain` | Choose a finite domain containing runDomain2752 a and the sites and footprints used for transfer. | [ReaderRowsLog](ReaderRowsLog2752.md), [ReaderTop](ReaderTop2752.md), unreviewed. A full finite domain suffices for inclusion alone. |
| `K,keyRec` / `κ,fact` | [RowFactors](../../src/Uniform2752ReaderRecord.lean) supplies rep and equalities top, suffix, branch, owner to the reference-table rows at rep (κ sk), for every raw table. | [ReaderRowsLog](ReaderRowsLog2752.md), unreviewed. `fixedFactors` handles rows defined independently of the raw table. |
| `Ut,Us,Ub` | [UpperRow](../../src/Uniform2752MaskUpperWitness.lean) requires E, enabled, e, zeros and dependence only on high coordinates for enabled_hi and e_hi at top, suffix and branch. | [ReaderRowsLog §3](ReaderRowsLog2752.md), unreviewed. |
| `Uo` | [OwnerRow](../../src/Uniform2752MaskOwnerWitness.lean) requires T,N,t,nb,exitOne with t_hi fixed by upperHiLeaf and nb_F by the owner's F. | [ReaderRowsLog](ReaderRowsLog2752.md), unreviewed. |
| `ft,fs,fb,fo` | [UpperFacts and OwnerFacts](../../src/Uniform2752MaskFirstFacts.lean) for each row and exterior at levels 3,2,1,0 respectively. Choose split sp, short predicate, injective pairs for each nonshort prefix and carry. | [ReaderFirstPass](ReaderFirstPass2752.md), [ReaderShortListsLog](ReaderShortListsLog2752.md), unreviewed. |
| `loss` in each | Under a fresh block draw the short-prefix probability is ≤ Rates.loss at its level. | [ReaderShortListsLog §3](ReaderShortListsLog2752.md), unreviewed, see [OpenMath §3](OpenMath2752.md). |
| `issue` in each | Nonshort and success of the nonexhaustion test with parameter 14 exclude upper zero membership or give owner exitOne on the installed draw. | [ReaderIssueBuckets §§2–4](ReaderIssueBuckets2752.md), [ReaderFirstPass](ReaderFirstPass2752.md), unreviewed. **Baseline machine identification uncovered by the capped-log argument.** |
| `rows` | [RowsPremise](../../src/Uniform2752SecurityImages2752.lean#L61) needs B₀, record and bt,bs,bb,bo with rec_top, rec_suffix, rec_branch, rec_owner reproducing the four W decisions. | [ReaderPreparation](ReaderPreparation2752.md), [LeanRemaining R5](LeanRemaining2752.md), unreviewed diagonal construction. |
| `rows.joint_fst,rec_keep` | Choose B, keep and joint so the first law is avgKeys nu (original D) and record equals keep on support. | Same R5. Use the whole input for both types, identity maps and the diagonal pushforward. This alone does not give a physical tag law. |

### Population, panels and source charge

Use F for the product of row failures, keys for `avgKeys nu (Experiment.original D)`, and Us for usability on the finite nonempty copy space Ω. References to **measure review** mean [ReaderMeasureRecheck](ReaderMeasureRecheck2752.md) and [ReaderMeasureFinal](ReaderMeasureFinal2752.md). The latter closes the conditioning hold in §5.2 case 3b. Their acceptance is conditional on the local machine, placement and release laws. This updates [OpenMath §1](OpenMath2752.md).

| Open input | Required statement | Paper proof and review |
|---|---|---|
| [T : Tags](../../src/Uniform2752ReaderPreparation.lean) | Finite leaves Z and tags B with maps key and tagKey, nonnegative weights p,w (`p_nn,w_nn`), and live predicate. | [ReaderTagLaw](ReaderTagLaw2752.md), [ReaderMeasureProof §§3–4](ReaderMeasureProof2752.md), measure review. |
| `live_pos,tag_live,tag_mass` | Live keys have positive mass, every tag has a live key, and weights on each live fibre sum to its mass. | Same §4.1, measure review. |
| `rep,hu,full` | Leaf pushforward equals keys, live implies usable, and usable with positive mass implies live. | Same §§4.1–4.2, measure review. |
| `panels` | One [PhysicalTag](../../src/Uniform2752ReaderClock.lean) per tag. [ReaderLeaf.physical](../../src/Uniform2752ReaderPanels.lean) supplies v, quiet, panel, x, cls, coins and pk given carry, coins, pk and a [Desk](../../src/Uniform2752ReaderEmpty.lean) with back, selector, payload, partialWord and bid. | [ReaderService §§1–4](ReaderService2752.md), [ReaderServiceRule](ReaderServiceRule2752.md), unreviewed for the complete instance. |
| `bounds.count` | For every idle representative, number of unusable ω = lostMass F T times card Ω. | [ReaderGridTransfer §4](ReaderGridTransfer2752.md), [ReaderR9Proof §1](ReaderR9Proof2752.md), copy argument reviewed. |
| `bounds.source` | Mean of fee + indicator η is at most the tag-weighted sum of restAt for the same slots. | [ReaderPreparation §§3–4](ReaderPreparation2752.md), [ReaderService §5](ReaderService2752.md), partial review of the measure only. |
| [source_counts](../../src/Uniform2752ReaderSource.lean) `idle,active` | Choose tag and observation maps. Untagged copies pay zero. For tagged copies a calm service pays the charge from its bill. | [ReaderService §§3–5](ReaderService2752.md), unreviewed. The [WalkTest](../../src/Uniform2752ReaderWalkPrice.lean) route needs distinct earlier unused links, fee domination and terminal signal or a marked small target. |
| `source_counts.count` | Each tag/observation frequency on the whole grid is ≤ tag weight times the corresponding atomLaw probability. | [ReaderPreparation](ReaderPreparation2752.md), [ReaderGridTransfer](ReaderGridTransfer2752.md), [ReaderMeasureProof §§3–4](ReaderMeasureProof2752.md), measure reviewed. No separate review found of the concrete observation-to-atomLaw identification. |

### Transfer and the completeness used for deletion

`transfer` asks for win ≤ FAILURE + biasFactor times the mean of X. [retained_win](../../src/Uniform2752ReaderRetained.lean#L102) gives the installed experiment bound. `failure_floor` accounts for the constant. The remaining identification must use the very same Ω and X as [GridBounds](../../src/Uniform2752ReaderGrid.lean). [ReaderGridTransfer](ReaderGridTransfer2752.md) describes the log version. Completeness is a dependency of this route to transfer, not a fifth premise of security.

| Input | Required statement | Paper proof and review |
|---|---|---|
| `σ,sites,ok,covers` | Choose the secret-indexed request seed and include every request, machine domain and everyMessageSucceeds footprint in D. | [ReaderTop](ReaderTop2752.md), [ReaderGridTransfer §1](ReaderGridTransfer2752.md), unreviewed, domain inclusions can be obtained by enlargement. |
| Installed mean | castQ (gridMean X) = installed for this submission, adversary, Q, domain and sites. Need common exterior CM, physical marginal PM with raw index retained, free completion FF and suffix exchange before copying. | [ReaderGridTransfer §§2–5](ReaderGridTransfer2752.md), [ReaderMeasureProof §4](ReaderMeasureProof2752.md), [ReaderR9Proof §1](ReaderR9Proof2752.md), reviewed under the physical identifications. |
| `complete` | The submission in retained_win satisfies Completeness. | [TopInputs](TopInputs2752.md), [WrittenCoverage](WrittenCoverage2752.md), partial only. Baseline gaps below. |

For [images2752_complete](../../src/SecurityClose2752.lean#L16) the plan, budget, `fits,path` are available via [KeygenTie.tie, tie_hm, tie_fits, keyEvidence and total_2752](../../src/Top2752KeygenTieFull.lean). This has advanced since WrittenCoverage. [SignIssueWire](../../src/SignIssueWire2752.lean) supplies wire, SplitSalt.ask, accepts and verify. [SignIssuePaths](../../src/SignIssuePaths2752.lean) uses fuel 2²⁵ and 26 slots. Verifier cycles and the cycle comparison are proved inside the wrapper. For eK = 2047/2¹³⁹ and eT = 1/2³⁹⁵, [frames_only_budget](../../src/HonestPointwise.lean) pays `budget`.

| Open input | Required statement | Paper proof and review |
|---|---|---|
| S11 `issue` via `Issuance.Paths` | For every hash, key, message and generated pk choose an invariant P. `Tree` must reach the scan entry with chosen mark and preserved P on success. `Visits` must return ready or issue an accepted signature after each live paying selection. | [SignIssuePaths](SignIssuePaths2752.md) proves the reduction. **No complete baseline Paths proof found.** [SignLogCapIssuance](SignLogCapIssuance2752.md) treats the capped signer, unreviewed. |
| A4 `key` | For lost = KeygenTie.plan.lost, [Plan.lost_bound](../../src/Uniform2752TopKey.lean#L84) needs D covering the lost footprint, draws x at every site and onMiss taking each tree miss to EmptyRoot x. [key_direct](../../src/Uniform2752KeyFailure.lean) weakens 717/2¹⁴² to eK. | [SignLogTopLoss](SignLogTopLoss2752.md), unreviewed as a whole. [JoinTails](JoinTails2752.md) HT3 pair bounds reviewed. |
| A5 `tail` | For each sk,m the joint probability of a nonlost key and no signature on the same oracle is ≤ eT. | **No complete baseline proof found.** [SignLogTarget](SignLogTarget2752.md), [SignLogAtRequest](SignLogAtRequest2752.md) and [SignLogActualCover](SignLogActualCover2752.md) concern the log route, unreviewed. |
| A5 log alternative | [cap_tail_le](../../src/SignLogCapTail2752.lean) still takes stage (CapStageModel), rows (HasCappedRows for every μ) and work (CapActualCover), all at one visit and submission. | [CapCoverAudit](CapCoverAudit2752.md), [SignLogCapFailure](SignLogCapFailure2752.md), [SignLogActualCover](SignLogActualCover2752.md), no complete review found. This does not discharge the baseline tail. |

### Path, physical gates and payment

`bounds.path` is the unnormalized bound on ΣX by the unusable count times B, plus Σ(fee + indicator η), plus CB times `2⁻¹⁵⁰⁰ + 3115008 · 2⁴⁰ f ε + 6 N f²`. Here B = 2²⁵⁶, C = card Ω, f = floorQ, ε = lostMass F T and N = Q − 6. Use [installedPath2752_place](../../src/ReaderGridP2752.lean) → [installedPath2752](../../src/ReaderPath2752.lean). The alternative [installedPath2752_gates](../../src/ReaderGrid2752.lean) uses the off-set form. Both have the two quantifier gaps below.

For each usable ω choose deep bank Δω, tape dω, raw input tω and labels xω shared by all pairs, and a gate G for each pair. Use the fixed machine programs. Choose Keep, I, L, η, point P, answer y, Active, Fits, actual lists xsA and answers yA, with payments D0, M, A, H0, Z, Hu, T = fee, Kc, star and Jx on these same copies. [ReaderPath](ReaderPath2752.md) describes the reduction. The independent reading of [PlayerPath](Uniform2754WorkerThreePlayerPath.md) in CHECKLIST covers conditional payment only.

| Open input | Required statement | Paper proof and review |
|---|---|---|
| `x1,hX` | X ≤ 1 everywhere and X ≤ indicator Keep at usable copies. | [ReaderGridTransfer §§1,4](ReaderGridTransfer2752.md), retained-win indicator choice, no separate review found. |
| `hΔ,hk` | Gate bank equals Δω and gate secret equals key a s. | [ReaderPhysicalPlaces §§1–2](ReaderPhysicalPlaces2752.md), unreviewed local instance. |
| [ReaderGateP](../../src/ReaderPlace2752.lean#L105) `Δ,allSites,Q,zavail,M,hid,R,U,bg,T,sk` | Supply the deep sites, quarter, middle, record and upper data, availability and hiding predicates, background, table and secret from the same physical record. | [ReaderPhysicalPlaces §§2–4](ReaderPhysicalPlaces2752.md), [ReaderPlacementDesign](ReaderPlacementDesign2752.md), local construction unreviewed. |
| `vs,fi,vo,un` | Variable sources use selected indices, fixed half sources lie in the selected exclusions, variable values lie outside them and matching candidates are unique. | [ReaderMeasureProof §2](ReaderMeasureProof2752.md), measure review conditional on local replay. |
| `pl,rs,us` | Physical chain packets have liveOp = liveLab, and record and upper cells each satisfy Shape. | [ReaderPhysicalPlaces §§2–4](ReaderPhysicalPlaces2752.md), unreviewed. |
| `ho,hb,place` | Δ.other is the four-family gate rule and Δ.bg is bg. T satisfies the prescribed, table-word and background conditions. | [ReaderPhysicalPlaces §5](ReaderPhysicalPlaces2752.md), [ReaderMeasureProof §4.3](ReaderMeasureProof2752.md), fixed-point argument reviewed under local assumptions. |
| `hε` | Count of unusable copies equals εC. | Same as bounds.count. |

`ReaderGateP.ofPlaced` proves placement for the constructed table. Identification with the actual table is essential for transfer. `coupled_gridP` then supplies coupling. On the off-set route [ReaderGateOff](../../src/ReaderGateOff2752.lean) additionally names `hN` (agreement off free cells), `hD,hQ,cw,hR,hU` (deep, quarter, middle candidate, record and upper prescribed words) and `Inst,hT,hI` (background exceptions are generated sites). [ReaderR9Proof introduction](ReaderR9Proof2752.md) derives them from the same placed table. They are alternative conditions.

**R9 review** below refers to [the recheck](ReaderR9Recheck2752.md) following [the initial review](ReaderR9Review2752.md). It accepts the population argument conditionally and calls out the physical cursor stride, the distinction between 15 and 26 payments and the stated qualifications. It does not certify a baseline machine implementation.

| Open input | Required statement | Paper proof and review |
|---|---|---|
| `lastWriter` | On retained synchronized prefixes off generation and input exceptions, active sign steps have no Diff. | [ReaderR9Proof §2.3](ReaderR9Proof2752.md), partial R9 review for log images. **No baseline writer identification found.** |
| `fits` | Under the same exclusions each sign before N satisfies Fits, including Clear and room. | [ReaderR9Proof §2](ReaderR9Proof2752.md), R9 review conditional on the floor. [SignCallFloor](Uniform2754WorkerThreeSignCallFloor2752.md) for the old image, [SignLogFirstFill](SignLogFirstFill2752.md) for log, no full machine review found. |
| `hIL` | Each ILaunch implies I on that usable pair. | [ReaderLaunchWitness §1](ReaderLaunchWitness2752.md), [ReaderR9Proof §2](ReaderR9Proof2752.md), conditional R9 review. |
| `so` | [StepsOff](../../src/Uniform2752DescentAssembly.lean#L99) gives StepsAt for the actual list and answer on synchronized kept runs off generation, input, I, L and η. | [ReaderR9Proof §3](ReaderR9Proof2752.md), conditional R9 review of descent and release. |
| `signal` | On synchronized kept runs off generation and input, the scan event implies η. [signal_of_parts](../../src/ReaderSignal2752.lean) uses bytes excluding signed wins, issueLog giving Core and hη taking Core to η. | [ReaderR9Proof §3](ReaderR9Proof2752.md), conditional R9 review, depends on the actual issuance and binding laws. |
| `hKb` | At each ω, 119808 ΣKc ≤ Σstar + 119808 ΣM + 3115008 · 2⁴⁰ B indicator(unusable). | [ReaderR9Proof §4](ReaderR9Proof2752.md), R9 review with the invocation-count qualification. |
| **`hIb`** | At each ω, Σ indicator I ≤ B/2¹⁵⁰⁰ + 119808 f ΣKc. | **Uncovered as stated.** [ReaderPopulation](ReaderPopulation2752.md) explains the missing averaging over hidden values. [ReaderR9Proof §5](ReaderR9Proof2752.md) proves the reviewed population version. |
| **`hLb`** | At each ω, Σ indicator L ≤ B · 6 N f². | **Uncovered as stated.** The tape is fixed at ω. Same references and review for the population version only. |

The proposed `hI_pop,hL_pop` sum both sides over ω. The desired GridBounds conclusion already sums over ω. A population version of the path lemma could therefore retain that conclusion and `hKb`. I found no `installedPath2752_place_pop` or equivalent population replacement for both binders in this snapshot. A proof of either summed estimate cannot be applied backwards to each ω.

| Open live-fee input | Required statement | Paper proof and review |
|---|---|---|
| `hD0,hM,hA` | On usable pairs the indicators of any HitDQ, HitMid and HitUp before N are bounded respectively by D0, M and A. | [ReaderLiveCounts §1](ReaderLiveCounts2752.md), event definitions, no separate physical review found. |
| `hJ` | J of the service states through N is ≤ Jx ω. | [ReaderLiveCounts §1](ReaderLiveCounts2752.md), unreviewed local identification. |
| `d0,m0,a0,z0,j0` | D0, M, A, Z and Jx are nonnegative everywhere, including unusable copies. | Same §1, immediate for the indicated counts with zero extension. |
| `eD,eM,eA` | Over the whole grid ΣD0 ≤ ΣH0, ΣM ≤ readerGamma ΣZ and ΣA ≤ ΣHu. | [ReaderLiveCounts §§2–4](ReaderLiveCounts2752.md), [ReaderMeasureProof §5](ReaderMeasureProof2752.md), measure review conditional on the test and release laws. |
| `budget` | At every copy f Jx + H0 + readerGamma' Z + Hu + f star ≤ fee. | [ReaderLiveCounts §§1,5](ReaderLiveCounts2752.md), [ReaderCrossChecks](ReaderCrossChecks2752.md), conditional arithmetic. |

[ReaderLiveFees](../../src/ReaderLiveFees2752.lean) provides `eD_of` from event domination hD, rate decomposition hH, hit cover and the per-test bound per. Its `budget_of_kinds` proves the numeric comparison given hrow matching each live kind to the charged row. The physical matches remain necessary.

## Implications for closure

The two concrete interface gaps are submission identity on the log route and the two per-ω residual bounds on the current path route. For the literal fixed submission the direct route still needs a consistent baseline construction of rows, issuance, tail, service and writer. The log proofs identify useful conditional replacements. The reviews of the measure and population arguments leave these machine identifications and the numerical bills to be supplied.
