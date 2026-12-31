# Full route after the nine fold trials

**The current conditional route is 35,110,484 B, or 1,556,052 B over
32 MiB.** Meeting every original [FoldPlan](FoldPlan2752.md) target
would still leave 6,164,407 B to save. With the measured source substitutions
below, matching the accepted shell would put this scenario
1,553,179 B under the gate. That would require replacing the entire
6,418,122 B reduction shell by 3,308,891 B. The unwritten section
targets alone leave a gap of 861,976 B.

[Owner inventory](OwnerInventory2752.md) checks the d92a4a6c3 landing.
Of 332 additions outside its combined test roots, 239 remain charged
at 618,613 B here. No further saving is assumed.

The first eight lines reconcile the input to the allocation. Sum only
the rows between the allocation line and the total. All sizes are B.
Raw differences do not measure the linked route. No
column measures a linked submission.

| Scope | Before folds | Conditional now | Original target | Basis |
|---|---:|---:|---:|---|
| [Full scope](FullScope2752.md) | 74,664,543 | | | Forecast including unwritten proofs |
| Int3 changes, raw old → new | 209,552 → 3,243,830 | 0 extra credit | 0 extra credit | Measured, outside sum |
| Int3b relative to Int3 | 1,048,679 → 1,859,514 | 0 extra credit | 0 extra credit | Measured, outside sum |
| Int3c relative to Int3b | 291,536 → 271 | 0 extra credit | 0 extra credit | Measured, outside sum |
| Int3g relative to Int3c | 25,506 → 30,182 | 0 extra credit | 0 extra credit | Measured, outside sum |
| Int3i relative to Int3g | 276,546 → 271 | 0 extra credit | 0 extra credit | Measured, outside sum |
| [Data cuts](SizeRoutes2752.md) | −13,554,137 | included | included | Conditional |
| [Replay cuts](ResidualMix2752.md) | −2,955,022 | included | included | Conditional after overlap reserves |
| **Allocation after cuts** | **58,155,384** | | | Starting ledger |
| 1 [Front and selection](FrontStatus2752.md) | 6,845,476 | 989,498 | 1,134,493 | Projection before integration overhead |
| 2 [Chain](ChainStatus2752.md) | 5,436,413 | 1,475,156 | 1,475,156 | Design allowance only |
| 3 [FinalP and ProductScalar](ProductGroups2752.md) | 5,515,114 | 1,776,303 | 1,711,840 | Rank trial, masks and narrow roots |
| 4 [Retained arithmetic, donor and rank](RetainedSupply2752.md) | 3,637,490 | 253,097 | 1,294,379 | Generated source and helpers measured, substitution conditional |
| 5 InteriorBand and InteriorFold | 1,583,554 | 859,557 | 666,321 | Pool and scaled adapter, conditional |
| 6 LargeFirst and HighSource | 1,874,430 | 1,672,239 | 1,017,303 | Books, rolling bounds and shared decoder |
| 7 OrdinaryHistory and OutsideTriple | 1,613,817 | 1,507,258 | 952,501 | Edge replacement and history helper |
| 8 IncompleteD and LatePrefix | 848,793 | 584,562 | 597,820 | Packed ranks and two helpers |
| 9 Cached execution and PairedLow/High | 695,072 | 394,967 | 490,830 | Cache proposals, paired costs held |
| Other few-time proofs | 6,562,741 | 5,928,464 | 6,562,741 | Outside ledger, Concrete and Dated, including 1,367,676 unwritten |
| Shared fold proofs | 0 | 272,971 | 272,971 | New allowance counted once |
| Tree and search | 3,955,236 | 1,662,690 | 3,955,236 | Mask core, low runs, Diff and scan |
| Programs | 11,176,301 | 10,553,864 | 11,176,301 | Frame, word, leaf and image substitutions |
| Reduction shell | 7,299,387 | 6,418,122 | 7,299,387 | Shell trials including 1,246,076 unwritten |
| Support | 950,431 | 600,607 | 950,431 | Word, leaf and Alias checks |
| Assembly | 161,129 | 161,129 | 161,129 | Includes allowances |
| **Full route** | **58,155,384** | **35,110,484** | **39,718,839** | Conditional |
| **Above 33,554,432** | **24,600,952** | **1,556,052** | **6,164,407** | Conditional |

## Conditional changes since the first four designs

These replace only the allocated residuals. Raw replacement sizes include
proof code. No extra reduction for minification or shared
helper reuse. No μG or build-time credit.

* 1. Charge the full 25,662 B for ShortData, SetReplay and six
  SetsData replacements at b33990c64 in addition to the 963,836
  design. All six old SetsData checks timed out at 165513edfb.
  [Closed masks](InterleaveMask2752.md) add 3,120 of these bytes.
  Exclude pilots and optional [join](InterleaveJoin2752.md). Only keep
  this charge once if the stream plan replaces the queue lists.
* 4. [Direct differences](RetainedDelta2752.md) 54f42f48c
  combines the reduced suppliers with the 612 direct checks. Charge
  622,791 for three suppliers, four helpers and their probes, replacing
  845,345. Replace the discounted 154,995 for RetainedConcrete in
  other few-time proofs by the full 178,681. Net conditional saving
  198,868. Revert both entries together if the checks exhaust resources
  or an independent consumer requires intermediate equalities.
  On the same stack [Dated](DatedDifference2752.md) 7caa32611
  replaces 93,268 in other few-time proofs by 26,069. All 648
  words agree. [Later fees](LaterPolynomial2752.md) e6a868c7d
  then replaces the seven suppliers and helpers at 622,791 by
  403,441 using the existing tariff polynomial. This second step
  assumes the tariff checker already required by Concrete. Recheck
  both the generated ledger and the price consumers.
  [Donor maxima](DonorMaximum2752.md) f08f0f77b replaces the
  403,441 subtotal by 337,211. [Bisection](RankBisection2752.md)
  5f62127c7 reduces it to 253,097. All changes use the same
  seven files, with no further compression factor. Keep the
  original selection checks at every prescription and verify
  heartbeat and memory use of the batched segment proofs.
  [Four-date blocks](RetainedBuckets2752.md) dd3892580 separately
  replaces 178,681 Concrete bytes by 111,055. All 612 supported
  inputs remain in the same order. Check kernel costs on the queue.
* 5. [Dictionary](InteriorDictionary2752.md) c1bcd2d81 and pool helpers
  save 715,866 B conditional on replacing the full tick route. Add
  3,499 for [scaling](InteriorScaled2752.md) a2f2e5a3b and replace
  98,669 by 42,438 for the first 25 books. Add 1,114 for member
  reduction a713ad9cd, 3,444 for [quotas](InteriorQuotas2752.md)
  dfd1a2fcb and 1,442 for [grants](InteriorShares2752.md) 518f03380.
  At 13f413ef6 charge 1,440 for the grant consumer, 1,191 for the
  concrete proposal and 4,896 for the share word.
  Replace the earlier 10,565 pool allowance by 41,639. Against
  13f413ef6 the eight edits through 1a647b632 cost 1,809 net.
  [Draw rate](InteriorDrawRate2752.md), MenuTrace, FrontQuote and
  FrozenQuote (15c95e212) cost 10,436. OrderedPool,
  [OrderedTickets](InteriorOrderedTickets2752.md), BandLinearRow,
  PlainPrefix and ShiftRows (d3a9074ff) cost 15,857 with
  [direct payment](InteriorDirectMembers2752.md) at 5e33aa9c9 excluding
  the optional PrefixBill. Suffix, SuffixFlag,
  SuffixBlock and [CutRead](InteriorCutRead2752.md) cost 13,537.
  Concrete member witnesses and final wiring remain unpriced. Exclude the optional [fallback](InteriorSeparate2752.md).
* 6. [FirstBook](FirstBook2752.md) replaces 138,888 by 45,527.
  Charge the 913 B decoder at 0f0858b95 once across stages
  5 and 6, plus 2,268 for [carrier inversion](CarrierInverse2752.md)
  7f08d4bf5. No savings assumed for the inverse itself.
  [Rolling bounds](RollingExtrema2752.md) 3be20c474 replaces
  34,099 + 34,097 + 29,661 by 18,962, saving 78,895 against
  discounted allocations. Both receipt tables increase weakly
  and the covering archive decreases weakly. This requires client
  validation on the changed values, including the margin and
  threshold tests. No additional credit for the original literals.
* 7. Replace 28,238 by 5,172 for [backward edges](OutsideBackward2752.md)
  25db2a550 and charge 3,396 for the history helper 9a90e5fb3.
* [Probe paths](OutsidePaths2752.md) 7f2f4b745 and
  [overlap prices](OverlapRows2752.md) 3ccb87e8f replace
  62,537 + 5,023 + 36,979 B of OutsideStored, charged to other
  few-time proofs, with 2,087 + 2,693 + 3,955 B. The conditional
  saving of 95,804 requires the three computed providers to replace
  the archived ones. Keep the four independent test slices, their
  assembly and the digits consumer. No saving for InteriorFuture.
  [Weighted and exceptional](ProbeExceptions2752.md) 69b36a4d8
  replaces a further 3,360 + 12,667 + 6,137 B by 6,632, including
  the shared recurrence. Keep the original shift tests.
* [Recovery quarters](LoadQuarters2752.md) bdf7700cb replaces
  162,445 planned bytes by 63,362 across 62 changed Load files.
  The 99,083 saving belongs to other few-time proofs. Keep the two
  independent stage-one joins and the original stage-nine and
  stage-ten checks. Only the Load21 stage-two pilot was submitted
  initially. Check all seven Sizes roots before claiming the change.
* 8. Replace 401,259 by 140,513 for [rank suppliers](IncompletePacked2752.md)
  96a650fc4 and charge 2,652 and 955 for 434ccedfe and a9d7c0ed6.
  Count only one late budget proof.
* 9. [Cache batches](CacheBatch2752.md) 4154bdc79 replace 513,729 by
  213,624. Keep 181,343 paired bytes. The 396 independent integer
  matches check the proposal calculation. Kernel results remain separate.

## Shell trials and the mask closure

In this scenario, replace the previous planned charges by the new
raw files. Require successful validation and no independent need
for the displaced proofs. No credit for the header trial or removing the conflicting reader roots.

* [Dependent Trio estimates](TrioFaceOnly2752.md) 9f2138d9b replace
  34,857 by 30,773 across the six clients and two optional finishes.
  Use this instead of the previous 4,959 saving. It charges all four
  callers at their actual new sizes.
* [Direct receipts](NonceDirectCut2752.md) 144905187 replace 117,419
  by 63,506. This counts 31 folded files plus Allowance and ReaderInputs
  against the five bodies and those two consumers. Retain GrantCount,
  GrantSource, VectorCount and the physical trial allowance pending
  final reachability. No other header or selector discount. The
  2,031-byte readout specialization b4b025ae2 consumes part of the
  existing section 4 estimate. Keep that estimate in full.
* [One path](ReaderOnePath2752.md) b1b3122f5 saves 35,522 B across
  seven files. Also charge the 205 B increase for an off-plan caller.
  [Gate conversion](ReaderGateFold2752.md) e865aa370 saves 5,580 more
  in Population. Replace 15,050 by 16,482 in GateOff, GridP and Place.
  The incremental change is a saving of 4,148.
  [Direct residual](ReaderDirectResidual2752.md) cca222e11 replaces
  32,440 already charged for Residual plus 5,366 for PopSuppliers
  by 26,382, assuming the alternative marker proof is optional.
* [Transport](TransportTagged2752.md) 942aeba0a saves 10,167 raw
  bytes across eight modules excluding the optional budget. At 19,595
  versus 17,435 planned this still needs 2,160 further savings to fit.
  Hold the original plan. With Budget included only 41 raw bytes fall.
* [Diff](SearchDiffProposal2752.md) 02751b106 charges the eight tables
  and one helper at 46,164 raw bytes against 292,646 discounted tree
  bytes in the RoleComparison inventory. Conditional saving 246,482.
  The 427,423 original raw bytes would overstate the available cut.
  Keep all 75 checks and the fee consumer. No second credit for the
  same rows in 10.10.97–99. The V levels below are separate.
* [Search](SearchProposal2752.md) 676b41292 replaces 74,170 by 9,965.
  [Pair and More](PairProposals2752.md) 32b94b58f and 33e3db33f
  replace 70,646 by 13,584 and 79,568 by 4,063. Combined 196,772 B
  conditional saving. Do not add W19.10, W19.15 or W19.17.
* [Narrow roots](NarrowRoots2752.md) 58be7ded5 removes the only
  planned users of the broad chain. In the frozen inventory RootCostV2
  to V4 feed only their N variants. V1 feeds only those three broad
  files. StepsR8 feeds V1 and StepsR8N, while R6 and R7 feed only
  the next broad step. None of these seven is a root. Replace 124,983
  planned B by the 26,733 raw increase across the four narrow files.
  The 98,250 saving assumes no new broad caller at integration.
* [Mask core](MaskCore2752.md) e28834a6e removes 37,898 shell B
  and 61,971 of the other FinalP allocation from ProductStatus.
  None of those 12 FinalP files is in the Product or Rank replacements.
  Replace 30,973 tree bytes by 3,218. Keep the original 200 roots and
  verify the signer overlay still uses only the retained interface.
* [Frame leaves](FrameLeaves2752.md) 81f3f7972 removes 113,270 shell
  and 6,684 program bytes after MaskCore. Charge all 15,159 bytes
  of the two leaves and both clients to the shell. Keep their old
  9,067 allocation as a reserve. This saves 104,795 conditionally.
* [Outside ledger](OutsideLedger2752.md) 792c8ac4f then removes
  127,728 shell and 157,928 count bytes. Reserve 1,791 for FinalPrefix
  under FinalP and 1,732 plus 2,325 for PairedLowWidth and PairedLowRows
  under replay. The other count files are outside the nine families.
  Charge all 6,821 bytes of the new interface and both callers to
  other few-time proofs, keeping their old 2,717 allocation in Chain
  and History. This saves 272,987 conditionally. No separate transport
  saving. Re-entry through any required new root voids the affected
  savings. Both projections require the queued client proofs to pass.
* [Live selector](LivePick2752.md) 66f1406e6 removes another 209,880
  shell bytes after the preceding cuts. Charge 35,569 for both changed
  clients including the extra axiom queries. Hold their original
  allocation as a reserve. The 174,311 saving depends on successful
  validation and continued absence of the old meter from all roots.
* [Low runs](LowRuns2752.md) 93328f60f replaces the entire 1,968,165
  allocation for the twelve LowTables parts with 83,934 for the
  parts and LowTripleReplay together. Keep all three root charges.
  The previous ledger overlooked this [earlier trial](TrialUnion2752.md)
  in the tree row. The lowtrip1 queue report passed all three roots
  with 72 built and zero failed. This 1,884,231 saving still depends
  on integration and replaces the differential list proposal. With the meter change
  alone the gap at that step would be 6,378,734. No CPU saving is assumed.
* [Metered join](MeterJoin2752.md), [heap descent](LooseJoin2752.md)
  and [shared visits](MeterFill2752.md) b1219b496 replace 90,269
  tree bytes by 34,814 across eight scan sources. Charge 8 extra
  for the root import. In Programs replace 4,706 by 1,496 for
  HeapFirst and add 2,355 across the six meter sources against
  d52a3b2e2. The HeapJoin import costs the same. This saves 56,302
  only if both meter and scan are already required. Check the root,
  descent, signer heap and cycle proofs together. The new fill
  premise is restricted to the metered visit witnesses.
  Removing the displaced loop inductions at 3afcb8f59 replaces
  38,155 tree bytes by 18,729 in LoopB, LoopW and LoopEntry.
  [Indexed pair](MeterPair2752.md) 8c645b4c8 replaces another
  53,631 by 23,110 across Tip, Pair, AnyMode, PairWide and UseTurn.
  Add 2,402 for PairIdx, 34 for the optional UseOne edit and
  52 for two meter imports in Programs. Cumulative saving 103,761.
  Recheck the optional one-hit root with the three shared roots.
* [Signer imports](SignerFrontier2752.md) 21c252e51 removes
  33,256 B in the shell, 33,119 plus 4,830 in Programs and 17,613
  in the tree row. Charge 49 in Programs and 118 in the tree row.
  The conditional 88,651 saving overlaps 10.10.46. Keep the
  shared retry prices and check all clients after integration.
* [Interior signer imports](SignerInterior2752.md) 5ea7ad0ca removes
  41,834 B and adds 783 B in owner clients. a53fbf79a removes
  15,827 B and adds 281 B in child clients. The 56,597 B net
  reduction in Programs assumes the frozen clients still suffice.
  Recheck other importers when linking. Count these cuts only once.
* [Alias joins](ProjectionTrees2752.md) fb47747c8 replaces
  200,195 discounted support bytes by 149,526. These 110 files are
  stages B through F of loads 07 through 28. The earlier SS17
  discount is already in the baseline. Retain all 3,026 decisions
  in 198 local trees, including the original joins above height
  four. Only 07F and 28F were submitted for the initial pilot.
  Recheck all bundles and measure the kernel cost before adoption.
  [Checked stages](AliasStage2752.md) 1200eba18 replaces that
  149,526 by 86,353 plus 901 for the common helper and a 704 B
  increase in 22 size users. This incremental charge holds the
  original size allocations. The 07I and 28I pilot supersedes the
  earlier one and checks both the consumer projections and joins.
* [Word definitions](JointDefinitions2752.md) 55ad2c65f removes
  159,036 program and 19,442 support bytes. Charge 18,741 program
  bytes for the two new files and all three clients. Keep their
  original client allocations in reserve. The older JointWord wrapper
  retains both original imports, so an independent use can undo this cut.
* [Leaf values](LeafValues2752.md) 952daf053 removes another 128,851
  program and 42,192 support bytes. Charge 4,056 program bytes for
  the leaf and SrStable, again keeping the previous client allocation.
  Both changes need client validation and verification of the linked
  roots. Combined conditional saving is 326,724.
* [Fold execution](FoldImports2752.md) 6a2082ae9 on 55ad2c65f
  removes 3,205 in Programs and 21,105 in Support. Add 24 and 1
  respectively. The extra 26 B in LeafCodes are outside this closure,
  making the full branch delta 51 B.
* [History imports](HistoryImports2752.md) f44fbb977 on 3be20c474
  removes 33,499 in stage 6 and adds 383. In stage 7 a733f50da
  on 07cc29e1e removes 34,023 and 55,353 and adds 347 and 2,140.
  Preserve the supplier redirects on both stacks and check the
  combined roots. This counts no change to the books or tables.
* [Offset imports](OffsetImports2752.md) 3b89e1a3e removes
  74,512 other FinalP bytes and adds 2,325. Apply all eleven edits.
* [Residual imports](ResidualImports2752.md) f31bae9eb adds
  1,109 B and removes 109,569. Charge the changes by the six
  rows there. The other few-time row includes the extra byte
  at ChainCompactWindowPrice. The net shell cut is 40,862 B,
  so only 67,598 of this saving survives replacing the shell
  completely. Verify the 92 clients on the history stack and
  recompute reachability before treating any cuts as realized.
* [Tree inputs](TreeInputs2752.md) 3f658e1ac combines LeafValues
  with FoldImports. Count LeafValues only once. In Programs replace
  84,910 by 695 plus 7 import bytes. In Support replace 53,537 by
  1,143 plus one import byte. This saves 136,601 B conditionally.
* [Fold header](FoldHeader2752.md) 2a67063e7 removes 37,445 in
  Support, adds 1,831 and saves 3 in the same row. The tree row
  saves another 26. Both steps require the layout proofs to remain
  outside the linked roots. Keep the flat bind in the keygen path.
* [Tree terms](TreeTerms2752.md) 0f8c9c2ba removes 23,529 program
  and 4,703 support bytes. Save two import bytes in each row and
  add 684 in Support. The remaining three imports are equal in size.
* [Coefficient groups](TreeGroups2752.md) b09e0797a removes 40,140
  in Support. Add 819, 2,611 and four import bytes there, three
  in Programs and two in Reduction. The two coefficient changes
  save 64,253 conditional bytes. Check both execution clients and
  the independent computational path.
* [Exact readouts](ExactReadout2752.md) b3f5c657f replaces 31,438
  in other few-time proofs by 21,512. The raw file was 45,916.
  Count only 9,926 saved. All 33 nonzero checks remain.
* [Polynomial inputs](PolynomialInputs2752.md) 0204acfda replaces
  27,629 in Support by 2,870 and 2,965 plus six import bytes. Add
  six more in Programs. Both savings and the execution split require
  the final import closure to retain only the arithmetic interface.
* [Histogram proposals](BatchProposals2752.md) dc89429af replaces
  31,996 in Other FinalP by 9,274, saving 22,722 conditional bytes.
  Keep all eleven kernel checks. The raw original was 47,511.
* [Tile weights](PinRows2752.md) a3a956713 replaces 15,671 by
  1,996 in other few-time proofs. This implements 10.10.48.
* [Seed rows](SeedPrefix2752.md) 7377c550e replaces 24,655 by 5,780
  in the same row. [Plane rows](PlaneRows2752.md) 0829321d1 replaces
  12,505 by 2,151 plus 179 for the helper increment. Keep all
  replay checks, slab checks and border entries. Count W19.76 and
  the built portion of W19.53 only here. These three changes together
  save 42,725 conditional bytes.
* [Openings](LostOpening2752.md) 2be852bc6 removes 10,409 in
  Tree conditional on the two successful-opening theorems staying
  off the loss path. Reserve the entire original loss proof price.
* [Untimed runs](UntimedRuns2752.md) 743f1e0e2 replaces 27,363
  in Programs by 6,998 plus 13,057 and six import bytes. Check
  both execution paths. The general modules must remain off the
  timed verifier path.
* [Archive provider](OwnerCompletenessAudit2752.md) 5ea7ad0ca adds
  966 in Programs for SignLogRetainedResume2752. SignLogA5History2752
  uses ArchiveAt. Keep this charge until the combined closure confirms
  that another allocation already includes the provider.
* [Source repairs](SourceNormalization2752.md) e1a7cf9c0 reserves
  903 more in Reduction. Take the full raw increments of 9, 31,
  33, 179 and 651 over 9526854db in note order pending validation.
* [Walk default](WalkMeasured2752.md) 9526854db removes 62,717
  other few-time and 64,346 reduction bytes after ResidualImports.
  In other few-time proofs also replace the 2,864 client by 3,295.
  This saves 126,632 conditionally. Do not count the earlier LT
  estimate or apply any new header discount.
* [Section words](SectionSlices2752.md) cab824e21 replaces
  85,076 planned program bytes by 36,908. Keep Alias29Images.
  [Hot windows](SectionSlices2752.md) c321d5cdb separately replaces
  the 26,997 B charge for Alias29Blocks by 12,236.
  [Block payload](PayloadBlocks2752.md) e8da4100f replaces 102,481
  by 68,504 including the new helper. [Log replay](LogWordReplay2752.md)
  replaces 47,091 by 6,350. Keep the original literal sources for the
  reference replays. Apply the last two substitutions only during
  packaging, after checking the complete image digests, and build
  the resulting providers. The separate audits at fb9c7c4c6 and
  1efcc8717 compare to original literals. No separate savings on
  the shared payload in SignLogCode.
* [Reader endpoint](FixedReader2752.md) c72dedcbb uses 3,118 of the
  4,000 design bytes for section 1 assembly on the log signer branch.
  This conditional theorem leaves the uniform reader and three numeric
  premises. Keep the original forecast for the whole section.

## Scope

Int3 at b45a02cdd changes 760 Lean sources relative to 1c37db3f2,
674 added and 86 modified. The raw increase is 3,034,278 B. These
ports implement supplier changes already assumed by [the private
graph](PrivateReach2752.md). Only a fresh reachable closure can price
their incremental contribution. No separate cut for old profile
literals, Fusion, selection witnesses, minification or pruning is added.
Holding Chain instead of assuming its design allowance raises the
current gap to 5,517,309 B. Spending the unused Front allowance would
add another 144,995 B. Compare [roles](RoleComparison2752.md) on the
same basis before replacing the shell figure.

Run `python3 -I -B docs/reduction/scripts/FullRoute2752.py`. The 19
lines have SHA256
`f72f50efd5d08cef040b5febd5d95ed05c8611ee9a16a9d8510edb3e02ac4553`.
With the Git trees present, append `--recount` for Int3 or
`--recount --int3b` for the subsequent 86 additions and 13 edits.
Use `--recount --int3c` for c1134dff0, changing only the scalar E
wrapper to the eight imports at 6e0acc182. Its cut dependencies
were already on the integration branch and in the forecast.
Use the same switch with `--int3g` for 63f144bd7, one addition
and 24 edits in Gather, then `--int3i` for 07cc29e1e, the single
scalar C wrapper. These are raw integration deltas only. The
history stack starts after both, with no additional credit for
either change.

Use `--direct` for the Git size checks. See the separate
[unwritten interfaces](ShellInterfaces2752.md) for design limits.
