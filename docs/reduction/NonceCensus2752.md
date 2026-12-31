# Nonce, injection and R9 release at 2752

Section 5 has 471 rows. Stages 0 = 0, 1 = 117, 2 = 21, 3 = 41, 4 = 32, 5 = 257, 6 = 3. Risks low = 331, med = 83, high = 57. Milestone B has 117 remaining steps.

A cited definition identifies the interface. For stages 0 and 1 the reference may supply only part of the argument. Evidence searched includes main 9b5586cc3, carried arguments, the checklist, reduction notes and reviews, and the unmerged remote branches.

Parent 1.1 consumes row 5. The owner column tracks the census handoff. Stage 5 records source written, including conditional lemmas on worker branches. Stage 0 leaves are open stubs. The size column estimates remaining paper. See [NonceCount2752](NonceCount2752.md), [NonceRun2752](NonceRun2752.md), [ReaderLaunchWitness2752](ReaderLaunchWitness2752.md) and [ReaderR9Recheck2752](ReaderR9Recheck2752.md).

| id | statement | consumed by | stage | owner | risk | size | evidence |
|---|---|---|---|---|---|---|---|
| 5 | Instantiate the nonce, service and verifier inputs of installedPath2752_place_pop for the switched programs | 1.1 | 1 | astra-w22 | high | L | ReaderGridPPop2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1 | Construct one finite installed population carrying the reader charges | 5 | 1 | astra-w22 | high | L | ReaderGridPPop2752.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPopulationGates2752.md (main 9b5586cc3) |
| 5.1.1 | ReaderGridPPop2752.installedPath2752_place_pop combines the supplied hypotheses | 5.1 | 6 | astra-w22 | low | S | ReaderGridPPop2752.lean (main 9b5586cc3) |
| 5.1.2 | Migrate readerPopulation to the support selector under its two new trial premises | 5.1 | 3 | astra-w22 | med | M | Uniform2752NonceReaderPopulation.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f) |
| 5.1.2.1 | PopulationScope.domain includes bank sites, trial sites and the message pair image | 5.1.2 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.2 | Sampling.scope restricts the projection to that domain | 5.1.2 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.3 | T.Represents keys for the concrete installed basis | 5.1.2 | 5 | astra-w22 | low | S | ReaderMeasureRep2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.3.1 | Identify every installed coordinate with its indexed table entry | 5.1.2.3 | 3 | astra-w22 | med | M | ReaderMeasureSpace2752.lean, ReaderMeasureSpace2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.3.2 | Supply finite Z and R, nonempty R and decidable equality on J | 5.1.2.3 | 1 | astra-w22 | low | S | ReaderMeasureRep2752.lean, Uniform2752NonceReaderPopulation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.4 | PoolReadout.index retains two key halves, raw and coin tickets, extras and remaining coordinates | 5.1.2 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.5 | Sampling.fillFallback completes fibres assuming Room | 5.1.2 | 5 | astra-w22 | low | S | Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.5.1 | roomOfColumn specializes ColumnLaw.room for the chosen rows under 5.1.2.6 | 5.1.2.5 | 5 | astra-w22 | low | S | Uniform2752NoncePoolComplete.lean, SignLogInstalledGridColumn2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.5.1.1 | ColumnLaw.prescribed embeds usable cylinders into the full sample fibre | 5.1.2.5.1 | 5 | astra-w22 | low | S | SignLogInstalledGridColumn2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.5.1.2 | fillFallback partitions leftover capacity separately for each key pair | 5.1.2.5.1 | 5 | astra-w22 | low | S | Uniform2752NoncePoolReadout.lean, SignLogInstalledGridTemplate2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.5.2 | Template.poolIndex retains the population equivalence | 5.1.2.5 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.5.3 | Draw.free on the declared fibres gives the free coordinates | 5.1.2.5 | 5 | astra-w22 | low | S | Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.6 | Realize 4.6 jointly with the tag-dependent service and actual selectedRows mask | 5.1.2 | 1 | astra-w22 | high | L | SignLogInstalledGridSource2752.md (bramcohen/astra-w22-nonce 16bdc0301), ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.2.6.1 | Identify the coin and table fibres in 4.6.1 without equating independent copies | 5.1.2.6 | 1 | astra-w22 | high | L | SignLogInstalledGridSource2752.md (bramcohen/astra-w22-nonce 16bdc0301), ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.2.6.2 | Check live_eq from 4.6.2 on the enlarged recorded and fixed sets | 5.1.2.6 | 1 | astra-w22 | high | M | SignLogInstalledGridSource2752.md (bramcohen/astra-w22-nonce 16bdc0301), ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.2.6.3 | Reject pointwise identification of independent Pool and tag coordinates by the two-bit test | 5.1.2.6 | 2 | astra-w22 | high | S | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.1.2.6.4 | Construct a joint producer for Pool raw coefficients, ordinary background and tag data | 5.1.2.6 | 1 | astra-w22 | high | L | SignLogInstalledGridSource2752.md (bramcohen/astra-w22-nonce 16bdc0301), ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.2.6.4.1 | Couple the prescribed coordinates to the conditional source rather than a fresh independent copy | 5.1.2.6.4 | 1 | astra-w22 | high | L | SignLogInstalledGridSource2752.md (bramcohen/astra-w22-nonce 16bdc0301), ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.2.6.4.2 | Preserve the physical law and reader service simultaneously after reindexing | 5.1.2.6.4 | 1 | astra-w22 | high | L | SignLogInstalledGridSource2752.md (bramcohen/astra-w22-nonce 16bdc0301), ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.2.7 | SignedRow.poolRows supplies rows and BaseRules under the bank bound | 5.1.2 | 5 | astra-w22 | low | S | Uniform2752NoncePoolFields.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.7.1 | installedRaw recovers Gen from lastKeeps and Ordinary.installed_raw | 5.1.2.7 | 5 | astra-w22 | low | S | Uniform2752NoncePoolRaw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.7.2 | memberRaw transports the same raw table into each member | 5.1.2.7 | 5 | astra-w22 | low | S | Uniform2752NoncePoolRaw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.7.3 | Instantiate BaseRules and SignedRow for each member | 5.1.2.7 | 1 | astra-w22 | med | M | Uniform2752NoncePoolFields.lean, NonceCount2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.7.3.1 | Fix profile with the shared menu law | 5.1.2.7.3 | 1 | astra-w22 | med | M | Uniform2752NoncePoolFields.lean, NonceCount2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.7.3.2 | Identify cap with the retained prefix | 5.1.2.7.3 | 1 | astra-w22 | med | M | Uniform2752NoncePoolFields.lean, NonceCount2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.7.3.3 | Identify release with the grant chronology in 5.8 | 5.1.2.7.3 | 1 | astra-w22 | med | M | Uniform2752NoncePoolFields.lean, NonceCount2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.7.3.4 | Check hb on the chosen basis | 5.1.2.7.3 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.8 | Construct LiveData at the final rows from visits, common fields and paired Controls | 5.1.2 | 3 | astra-w22 | med | S | NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.8.1 | Supply paired Controls via 2.1.6 at distinct retained places | 5.1.2.8 | 1 | astra-w19 | high | L | ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.1.2.8.1.1 | Use the actual member after b,u to specialize the one-sided comparison | 5.1.2.8.1 | 3 | astra-w19 | med | S | ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.1.2.8.2 | Supply EligibleOffer at each actual inactive payment on selectedRows | 5.1.2.8 | 1 | astra-w22 | high | L | NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.8.2.1 | Convert EligibleOffer to OnSupport using shot_iff and inactiveVector | 5.1.2.8.2 | 3 | astra-w22 | low | S | NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.8.2.2 | Prove eligibility for the exact record retained in the returned branch of bankOffer | 5.1.2.8.2 | 1 | astra-w22 | high | M | NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.8.2.3 | Rewrite label data after extract without transporting the witness choice | 5.1.2.8.2 | 3 | astra-w22 | low | S | NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.8.3 | Re-establish Room and the joint law for the changed menu at 4.6 | 5.1.2.8 | 1 | astra-w22 | high | L | ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7), ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.2.8.4 | Re-establish SupplierEvidence for the reference source fixed at each member | 5.1.2.8 | 1 | astra-w22 | high | L | NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.9 | Specialize vectorPopulation using liveSource and the two new trial premises | 5.1.2 | 3 | astra-w22 | med | S | Uniform2752NonceVectorCount.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f) |
| 5.1.2.9.1 | Quantify eligibility and control after completePopulation chooses b and u | 5.1.2.9 | 3 | astra-w22 | med | S | ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.9.2 | Specialize the new trial premises at scanInput and use scanOfMembers | 5.1.2.9 | 3 | astra-w22 | low | S | Uniform2752NonceTopInstalled.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.9.3 | Specialize the premises at returnInput and use returnPrior for these rows | 5.1.2.9 | 3 | astra-w22 | low | S | Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.9.4 | PoolReadout.split, identity, shuffle and seed give the PM coordinates | 5.1.2.9 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.9.5 | PoolReadout.cover proves coverage for each site | 5.1.2.9 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.9.6 | destinationAt identifies the transported lastTableAt | 5.1.2.9 | 5 | astra-w22 | low | S | Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.9.7 | secretAt gives keyAt for the two halves | 5.1.2.9 | 5 | astra-w22 | low | S | Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.9.8 | commonCoins proves coins agree for two rows of equal base | 5.1.2.9 | 5 | astra-w22 | low | S | Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.9.9 | Retain the common raw, release, profile and cap equalities as LiveData.fields | 5.1.2.9 | 3 | astra-w22 | low | S | Uniform2752NoncePoolFields.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.9.10 | Supply LiveData.control by pairing Controls with the separate hidden comparison | 5.1.2.9 | 3 | astra-w22 | low | S | Uniform2752NonceLiveSource.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f) |
| 5.1.2.9.11 | unusableMass supplies the size input at lostMass | 5.1.2.9 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.10 | ReaderInputs converts aggregate I to hI_pop with auxiliary Kc | 5.1.2 | 5 | astra-w22 | low | S | Uniform2752NonceReaderInputs.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.11 | ReaderAllowance proves hKb per row by expanding auxiliary Kc | 5.1.2 | 5 | astra-w22 | low | S | Uniform2752NonceAllowance.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.11.1 | Compute 26 × 119808 = 3115008 for the unusable allowance | 5.1.2.11 | 2 | astra-w22 | low | S | Uniform2752NonceAllowance.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.11.2 | Identify star and M in the count with the installed per-row charges | 5.1.2.11 | 1 | astra-w22 | med | M | Uniform2752NonceDrawCharge.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.3 | unusableMass derives hε via Sampling.carrier_count | 5.1 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.3.1 | Use lostMass as ε on the installed carrier | 5.1.3 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.4 | Share Δω, dω, tω, xω and G across charge suppliers and both exchanges | 5.1 | 1 | astra-w22 | med | M | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.1 | Prove hΔ for each usable row | 5.1.4 | 5 | astra-w22 | low | S | SignLogInstalledGridTemplate2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.4.2 | Prove hk for each pair of key halves | 5.1.4 | 5 | astra-w22 | low | S | SignLogInstalledGridTemplate2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.4.3 | Match hD0 and eD to the Q charge supplier | 5.1.4 | 1 | astra-w22 | med | M | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.3.1 | hD0 retains one HitDQ summand from the witness | 5.1.4.3 | 3 | astra-w22 | low | S | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.3.2 | eD sums the DQ charges over the common installed population | 5.1.4.3 | 1 | astra-w22 | med | L | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.4 | Match hM and eM to the middle supplier | 5.1.4 | 1 | astra-w22 | med | M | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.4.1 | hM retains one HitMid summand from the witness | 5.1.4.4 | 3 | astra-w22 | low | S | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.4.2 | eM sums the middle charges over the same population | 5.1.4.4 | 1 | astra-w22 | high | L | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.5 | Match hA and eA to the upper supplier | 5.1.4 | 1 | astra-w22 | med | M | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.5.1 | hA retains one HitUp summand from the witness | 5.1.4.5 | 3 | astra-w22 | low | S | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.5.2 | eA sums the upper charges over the same population | 5.1.4.5 | 1 | astra-w22 | high | L | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.6 | Match hJ to the stopped state count | 5.1.4 | 3 | astra-w22 | med | M | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.7 | Derive d0 for D0 | 5.1.4 | 3 | astra-w22 | low | S | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.8 | Derive m0 for M | 5.1.4 | 3 | astra-w22 | low | S | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.9 | Derive a0 for A | 5.1.4 | 3 | astra-w22 | low | S | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.10 | Derive z0 for Z | 5.1.4 | 3 | astra-w22 | low | S | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.11 | Derive j0 for Jx | 5.1.4 | 3 | astra-w22 | low | S | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.12 | Transport budget to the same T and star | 5.1.4 | 1 | astra-w22 | med | M | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.2 | Install the capped launch on every usable trial | 5 | 1 | astra-w22 | med | L | ReaderWriterLaunch2752.lean, R9aWriter2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1 | ReaderWriterLaunch2752.Trial provides x1, hX, fits and hIL | 5.2 | 5 | astra-w22 | low | S | ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1.1 | x1 follows from the win indicator | 5.2.1 | 5 | astra-w22 | low | S | ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1.2 | hX retains successful execution off failure | 5.2.1 | 5 | astra-w22 | low | S | ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1.3 | fits bounds every sign before the terminal call | 5.2.1 | 5 | astra-w22 | low | S | ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1.4 | hIL places the first inactive launch in I | 5.2.1 | 5 | astra-w22 | low | S | ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1.5 | Use programs = machinePrograms SignerLog.sub in Trial | 5.2.1 | 5 | astra-w22 | low | S | Uniform2752NonceTopInstalled.lean, ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1.6 | Match the Q−2 raw cap to N = Q−6 and compiled padding | 5.2.1 | 5 | astra-w22 | low | S | R9aWriter2752.md, ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.2 | scanOfMembers proves scanAt for scanRows including default top on failure | 5.2 | 5 | astra-w22 | med | S | Uniform2752NonceTopInstalled.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.2.1 | Keygen.Local.run preserves the key on fallback | 5.2.2 | 5 | astra-w22 | low | S | Uniform2752NonceKeygen.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.2.2 | activeTop excludes the default pair at a retained successful sign | 5.2.2 | 5 | astra-w22 | low | S | ReaderInstalledRunGrid2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.2.3 | TopReplay.optional enumerates the leaf schedule and coefficients | 5.2.2 | 5 | astra-w22 | low | S | Uniform2752NonceTopOptional.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.2.4 | scanOptional and scanOfMembers classify upper reads without prior success | 5.2.2 | 5 | astra-w22 | low | S | Uniform2752NonceTopInstalled.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.3 | Establish lastWriter for every Active sign with an agreeing prefix | 5.2 | 1 | astra-w22 | high | L | ReaderWriterActive2752.lean, R9aPaymentReply2752.lean, R9aWriter2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.3.1 | Identify the actual retained successful call and Clear and First witnesses | 5.2.3 | 5 | astra-w22 | low | S | ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.3.2 | Recover its entire returned record using 5.6 and 5.7 | 5.2.3 | 3 | astra-w22 | high | L | ReaderLaunchWitness2752.md, R9aWriter2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.3.3 | Apply lastWriter under Inputs to exclude Diff | 5.2.3 | 5 | astra-w22 | low | S | ReaderWriterActive2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3 | Place launch markers on the PM projection given 5.1.2 and 5.6 | 5 | 5 | astra-w22 | med | S | Uniform2752NonceRunPopulation.lean, Uniform2752NonceRunGrid.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.1 | Count.Grid.physical transfers count bounds to places | 5.3 | 5 | astra-w22 | low | S | Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2 | Supply RunGrid fields from the installed exchange | 5.3 | 5 | astra-w22 | low | S | Uniform2752NonceRecipe.lean, Uniform2752NonceRunGrid.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.1 | Identify hash on the completed table | 5.3.2 | 5 | astra-w22 | low | S | Uniform2752NonceRecipe.lean, Uniform2752NonceRunGrid.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.2 | Identify common retained data on every fibre | 5.3.2 | 5 | astra-w22 | low | S | Uniform2752NonceCacheGrid.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.2.1 | Compare sk in two completions of one retained projection | 5.3.2.2 | 5 | astra-w22 | low | S | Uniform2752NonceCacheGrid.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.2.2 | Compare tree in the two completions via common coins | 5.3.2.2 | 5 | astra-w22 | low | S | Uniform2752NonceCacheGrid.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.2.3 | Compare N in the two completions | 5.3.2.2 | 5 | astra-w22 | low | S | Uniform2752NonceCacheGrid.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.3 | Identify pay with the actual ordered payments | 5.3.2 | 5 | astra-w22 | low | S | Uniform2752NonceRecipe.lean, Uniform2752NonceIssuedPay.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.3.1 | Compute point2752.h = 197 | 5.3.2.3 | 2 | astra-w22 | low | S | Uniform2752NonceRecipe.lean, Uniform2752NonceIssuedPay.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.3.2 | Compute point2752.T = 75723 | 5.3.2.3 | 2 | astra-w22 | low | S | Uniform2752NonceRecipe.lean, Uniform2752NonceIssuedPay.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.3.3 | installedPay turns Clear into PaySupport at the chosen sign | 5.3.2.3 | 5 | astra-w22 | low | S | Uniform2752NonceRecipe.lean, Uniform2752NonceIssuedPay.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4 | Identify gate predicates on all genuine packets | 5.3.2 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.1 | sourceRow uses Traced and off to exclude an unusable witness | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.2 | Supply QuarterGate.service at the witness tape | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.3 | Supply event by unfolding InputEvent and OtherEvent | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.4 | Identify Q.isQ with isQuarter for shape | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.5 | Supply apart from FamDisj | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.6 | Choose L and prove layout on every genuine ring | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.7 | Match pair.zeros to siteZeros | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.8 | Exclude releasedAt through the stop for hidden | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5 | Supply OnDraw on usable rows and choose loc on queries | 5.3.2 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.1 | Identify OnDraw.size with Q−6 | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.2 | Identify seed with key i j | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.3 | Identify hash with the extension of lastTable | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.4 | Identify service with the installed grid service | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.5 | Identify tree with the member tree | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.6 | Identify labels with the member labels | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.7 | Identify event with gridIEP | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.8 | Prove domain by covering rawScope | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6 | Build facts from physical prefix and grant witnesses | 5.3.2 | 5 | astra-w22 | low | S | Uniform2752NonceReplayFields.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.1 | replayRow.point identifies the old and new point | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceReplayFields.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.2 | Recorded.active characterizes kept at a different place | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceRecorded.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.3 | Recorded.fromRow compares the installed gate with the snapshot | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceRecorded.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.4 | Recorded.toRow compares the snapshot with the installed gate | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceRecorded.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.5 | localFacts.retain transports kept across two snapshots via readTest | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceReplayFields.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.6 | localFacts.write restricts the usable writer to times below stop | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceReplayFields.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.7 | localFacts.obs selects a readTest on the recovered view | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceReplayFields.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.8 | localFacts.source turns a seen source test into an old input | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceReplayFields.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.9 | localFacts.target recovers the test on the target away from the decoded middle | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceReplayFields.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.3 | Split the unconditional destination population as retained base × Vp at each p | 5.3 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean, Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.3.1 | Construct destEquiv including unusable trials | 5.3.3 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean, Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.3.2 | Prove splitP by erasing exactly the genuine quarter packets | 5.3.3 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean, Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.3.3 | Transport the PM marginal without conditioning on usability | 5.3.3 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean, Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.4 | Cover I by bad or a marked clearIssue with a repeat | 5.3 | 5 | astra-w22 | low | S | Uniform2752NonceSource.lean, Uniform2752NonceRunPopulation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.4.1 | Select the first offending launch and its place | 5.3.4 | 5 | astra-w22 | low | S | Uniform2752NonceSource.lean, Uniform2752NonceRunPopulation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.4.2 | Expose the retained projection witness for the marker | 5.3.4 | 5 | astra-w22 | low | S | Uniform2752NonceSource.lean, Uniform2752NonceRunPopulation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.4.3 | Show the observed repeat evaluates on the actual Vp | 5.3.4 | 5 | astra-w22 | low | S | Uniform2752NonceSource.lean, Uniform2752NonceRunPopulation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4 | Bound nonce repeats on each marked fibre and price the global exception | 5 | 5 | astra-w22 | med | S | Uniform2752NonceCounted.lean, Uniform2752NonceCatalog.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1 | catalogRare gives exceptional fraction at most 2^(-1500) | 5.4 | 5 | astra-w22 | low | S | Uniform2752NonceCatalog.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1 | Comparison.price splits heavy, crowded and clipped failures | 5.4.1 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.1 | Bound heavy preimages by backward row exposure | 5.4.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceReverse.lean, Uniform2752NonceTails.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.1.1 | Erase the current row while retaining the prior target set | 5.4.1.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceReverse.lean, Uniform2752NonceTails.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.1.1.1 | Check disjoint row addresses in each ordered path | 5.4.1.1.1.1 | 5 | astra-w22 | low | S | Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.1.2 | Iterate the exponential moment for the inverse image size | 5.4.1.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceReverse.lean, Uniform2752NonceTails.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.1.2.1 | Compute the one-step coefficient bound 1 + 2^(-56) | 5.4.1.1.1.2 | 2 | astra-w22 | low | S | Uniform2752NonceReverse.lean, Uniform2752NonceTails.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.1.2.2 | preimageTail bounds the last exponent for k ≤ 15 | 5.4.1.1.1.2 | 5 | astra-w22 | low | S | Uniform2752NonceReverse.lean, Uniform2752NonceTails.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.2 | Bound bucket occupancy above 2048 | 5.4.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceRowBound.lean, Uniform2752NonceRow.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.2.1 | Specialize the row moment to a singleton output | 5.4.1.1.2 | 5 | astra-w22 | low | S | Uniform2752NonceRowBound.lean, Uniform2752NonceRow.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.2.2 | Compute the occupancy threshold from the atom bound | 5.4.1.1.2 | 2 | astra-w22 | low | S | Uniform2752NonceRowBound.lean, Uniform2752NonceRow.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3 | clippedTail bounds the fluctuation of the clipped shared-row comparison | 5.4.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceExposure.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.1 | Off-diagonal mean is at most 63 fee / 64 | 5.4.1.1.3 | 5 | astra-w22 | low | S | Uniform2752NonceRowBound.lean, Uniform2752NonceDiagonal.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.1.1 | pairPrice uses the two-coordinate estimate for distinct inputs | 5.4.1.1.3.1 | 5 | astra-w22 | low | S | Uniform2752NonceRowBound.lean, Uniform2752NonceDiagonal.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.1.2 | Diagonal term is zero by definition | 5.4.1.1.3.1 | 2 | astra-w22 | low | S | Uniform2752NonceRowBound.lean, Uniform2752NonceDiagonal.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.2 | Clip both bucket masses before diagonal subtraction | 5.4.1.1.3 | 5 | astra-w22 | low | S | Uniform2752NonceClip.lean, Uniform2752NonceRowBound.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.2.1 | Compute cap as 2048 × 2^20 × fee | 5.4.1.1.3.2 | 2 | astra-w22 | low | S | Uniform2752NonceClip.lean, Uniform2752NonceRowBound.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.2.2 | Show clipping is inactive for light vectors on uncrowded rows | 5.4.1.1.3.2 | 5 | astra-w22 | low | S | Uniform2752NonceClip.lean, Uniform2752NonceRowBound.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.3 | Bound the change after exposing one coordinate and sum the squares | 5.4.1.1.3 | 5 | astra-w22 | low | S | Uniform2752NonceExposure.lean, Uniform2752NonceSplice.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.3.1 | Compare the two affected output buckets | 5.4.1.1.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceExposure.lean, Uniform2752NonceSplice.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.3.2 | Apply the prefix moment to the conditional differences | 5.4.1.1.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceExposure.lean, Uniform2752NonceSplice.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4 | Construct the actual Comparison for the selected array | 5.4.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4.1 | Prove size for n at most twice the alphabet cardinal | 5.4.1.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4.2 | Prove depth for both paths of length at most 15 | 5.4.1.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4.3 | Prove Backward.flat for each projection and read | 5.4.1.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4.4 | Prove Backward.apart for each earlier read | 5.4.1.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4.5 | Give injective entry maps from both alphabets into the comparison row | 5.4.1.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4.6 | Show flat for the final row over the remaining coordinates | 5.4.1.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4.7 | Prove earlier by comparing two completions of the final projection | 5.4.1.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.2 | Compute 512 × 992 × 512 × 412 ≤ 2^37 and total catalog size ≤ 2^320 | 5.4.1 | 2 | astra-w22 | low | S | Uniform2752NonceCatalog.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2 | allComparisons bounds each ordered first test off the catalog exception | 5.4 | 5 | astra-w22 | low | S | Uniform2752NonceHalfCase.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.1 | Descend a repeated half or quarter to distinct earlier inputs | 5.4.2 | 5 | astra-w22 | low | S | Uniform2752NonceEarliest.lean, Uniform2752NonceOrdered.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.1.1 | Specialize Width.prior and earliest to this owner | 5.4.2.1 | 5 | astra-w22 | low | S | Uniform2752NonceEarliest.lean, Uniform2752NonceOrdered.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.2 | Quarter position zero costs at most one atom | 5.4.2 | 5 | astra-w22 | low | S | Uniform2752NonceQuarterCase.lean, Uniform2752NonceAtom.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.2.1 | Replace the two distinct entries and sum over the projected answer | 5.4.2.2 | 5 | astra-w22 | low | S | Uniform2752NonceQuarterCase.lean, Uniform2752NonceAtom.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.3 | Later steps use the comparison indexed by the two opposite labels | 5.4.2 | 5 | astra-w22 | low | S | Uniform2752NonceHalfCase.lean, Uniform2752NonceCompare.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.3.1 | Fix both opposite labels before replacing the two entries | 5.4.2.3 | 5 | astra-w22 | low | S | Uniform2752NonceHalfCase.lean, Uniform2752NonceCompare.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.3.2 | Apply pairSum in the fixed tuple and then freshness | 5.4.2.3 | 5 | astra-w22 | low | S | Uniform2752NonceHalfCase.lean, Uniform2752NonceCompare.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.4 | Sum the ordered sector budgets to at most 119808 tests | 5.4.2 | 2 | astra-w22 | low | S | Uniform2752NonceOrdered.lean, NonceCount2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3 | Grid.countAt and countedPopulation lift the pointwise comparison | 5.4 | 5 | astra-w22 | med | S | Uniform2752NonceCounted.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.1 | UpperWalk.recover and fromColumns reconstruct the pre-exchange menu | 5.4.3 | 5 | astra-w22 | low | S | Uniform2752NoncePreColumn.lean, Uniform2752NonceUpperRows.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.1.1 | MenuSource.build installs the cache and UndoWalk.undoPlaced | 5.4.3.1 | 5 | astra-w22 | low | S | Uniform2752NonceColumnMenu.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.1.2 | Connect the normalized snapshot to the actual cache from 2.2 | 5.4.3.1 | 1 | astra-w22 | med | M | Uniform2752NonceColumnMenu.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.4.3.2 | measuredPopulation retains all charged markers | 5.4.3 | 5 | astra-w22 | low | S | Uniform2752NonceMeasured.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3 | Transport examined ranks via LiveData under the physical support predicate | 5.4.3 | 3 | astra-w22 | med | M | NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f) |
| 5.4.3.3.1 | Use indexDecoded for extract at each decoded slot on the chosen support | 5.4.3.3 | 3 | astra-w22 | med | S | NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.4.3.3.2 | InactiveVector reads the untouched leaf vector | 5.4.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceInactiveVector.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.3 | Snapshot.realOperands recovers operands from Realized and DeepAllowed | 5.4.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceRealOperands.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.3.1 | SeedPort ties Frame to actual selected signer rows | 5.4.3.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceSeedPort.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.3.2 | StoredOperands and QuarterLoads identify the physical loads | 5.4.3.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceStoredOperands.lean, Uniform2752NonceQuarterLoads.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.3.3 | DeepAddress, DeepReply and DeepClose validate the row recursion | 5.4.3.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceDeepAddress.lean, Uniform2752NonceDeepClose.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.3.4 | SupplierBlocks supplies actualZeros and machineOfCache | 5.4.3.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceSupplierBlocks.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.3.5 | Instantiate Realized on the successful snapshots from 2.3 | 5.4.3.3.3 | 1 | astra-w22 | med | M | Uniform2752NonceRealOperands.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.4.3.3.4 | ranksOfBlocks derives rank evidence from Block.rankEvidence | 5.4.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceGateRanks.lean, Uniform2752NonceBlockRanks.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.4.1 | atPlaceOffer ties the offered value to reachable paid x | 5.4.3.3.4 | 5 | astra-w22 | low | S | Uniform2752NonceOffered.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.4.2 | atRankValue recovers all eight Fill outputs at the rank | 5.4.3.3.4 | 5 | astra-w22 | low | S | Uniform2752NonceRankFill.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.4.3 | MachineAddress.address decodes the eight little-endian words | 5.4.3.3.4 | 5 | astra-w22 | low | S | Uniform2752NonceMachineAddress.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.5 | Supply ReplayLive, LiveVisits and Examined without imposing equality off path | 5.4.3.3 | 1 | astra-w22 | med | M | Uniform2752NonceLiveReplay.lean, Uniform2752NonceExaminedSource.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.4.3.3.6 | grantTrace.hidden compares grantHide across two owners via memberHide | 5.4.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceGrantSource.lean, Uniform2752NonceGrantHide.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.7 | Select a successful witness by its present ranks and eligibility before installation | 5.4.3.3 | 3 | astra-w22 | med | M | ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.4.3.3.7.1 | Construct the presecret non-menu predicate on paid records | 5.4.3.3.7 | 1 | astra-w22 | high | L | ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.4.3.3.7.2 | Compare two successful runs only on common demands | 5.4.3.3.7 | 1 | astra-w22 | high | L | ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.4.3.3.7.3 | Inactive target agrees everywhere so the source witness remains admissible | 5.4.3.3.7 | 3 | astra-w22 | med | S | ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.4.3.3.7.4 | Thread the changed success predicate through cache and row construction without changing seeds | 5.4.3.3.7 | 3 | astra-w22 | med | S | ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.4.3.3.7.5 | Keep the proof of eligibility attached to the chosen paid record before projecting the labels | 5.4.3.3.7 | 3 | astra-w22 | low | S | NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f) |
| 5.4.3.3.7.6 | Prove the right success test by reusing the eligible left witness when the right row is inactive | 5.4.3.3.7 | 3 | astra-w22 | low | S | ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.5 | Inject marked places and bound service charges under the installed grid hypotheses | 5 | 5 | astra-w22 | med | S | Uniform2752NonceDrawCharge.lean, Uniform2752NonceTransfer.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1 | distinct gives an injection into Fin (2^40) × Fin 15 assuming RealFacts | 5.5 | 5 | astra-w22 | low | S | Uniform2752NonceTransfer.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.1 | trace identifies deleted reads before payment as external queries | 5.5.1 | 5 | astra-w22 | low | S | Uniform2752NonceTransfer.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.2 | gateCoverage uses the first unreleased deleted query to force a Q input | 5.5.1 | 5 | astra-w22 | low | S | Uniform2752NonceGate.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.2.1 | QuarterGate.first constructs Physical.FirstAsk when no earlier deletion occurred | 5.5.1.2 | 5 | astra-w22 | low | S | Uniform2752NonceGate.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.3 | grantLocality excludes earlier release before this launch | 5.5.1 | 5 | astra-w22 | low | S | Uniform2752NonceTransfer.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.4 | clear excludes inputs before the chosen stop | 5.5.1 | 5 | astra-w22 | low | S | Uniform2752NonceTransfer.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.5 | init equates the witness and common real initial states | 5.5.1 | 5 | astra-w22 | low | S | Uniform2752NonceTransfer.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.6 | step transports equal states across undeleted reads | 5.5.1 | 5 | astra-w22 | low | S | Uniform2752NonceTransfer.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.7 | publicLaunch.payment recovers the same place at the witness ordinal | 5.5.1 | 5 | astra-w22 | low | S | Uniform2752NonceLaunch.lean, Uniform2752NoncePayments.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.7.1 | Compare the two completions through skips and earlier failed visits | 5.5.1.7 | 5 | astra-w22 | low | S | Uniform2752NonceLaunch.lean, Uniform2752NoncePayments.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.7.2 | Preserve the first payment index even if success at that place differs | 5.5.1.7 | 5 | astra-w22 | low | S | Uniform2752NonceLaunch.lean, Uniform2752NoncePayments.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.7.3 | Derive the 15 bound only for the capped subrun | 5.5.1.7 | 5 | astra-w22 | low | S | Uniform2752NonceLaunch.lean, Uniform2752NoncePayments.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.7.4 | signRoom bounds call index by the residual issue budget of 2^40 | 5.5.1.7 | 5 | astra-w22 | low | S | Uniform2752NonceOrdinal.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2 | paidInputs and ServiceInputs.service instantiate ServiceFacts at each chosen sign | 5.5 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceInputs.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.1 | init gives agreement at zero | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceInputs.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.2 | localRecordRecovery decodes a deleted fresh input at the same place | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceObservation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.2.1 | ServiceInputs.clear excludes before via oldEvent and the no-generation guard | 5.5.2.2 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceObservation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.2.2 | ServiceInputs.classify gives a middle hit or the after test via observe | 5.5.2.2 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceObservation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.2.3 | Compare before and after with the observation on the erased snapshot | 5.5.2.2 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceObservation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.3 | writer transports an earlier sign using lastWriter | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceClassify.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.3.1 | PriorData.room places stop before the horizon | 5.5.2.3 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceClassify.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.3.2 | PriorData.first provides a later or equal first payment | 5.5.2.3 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceClassify.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.3.3 | PriorData.kept transfers earlier retained places | 5.5.2.3 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceClassify.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.3.4 | priorActive combines reachedSign, transferred prefix and agreement | 5.5.2.3 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceClassify.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.3.5 | Apply PriorData.write at the active earlier sign | 5.5.2.3 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceClassify.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.4 | coupled transports fresh reads without input | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NonceTrialStep.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.4.1 | Obtain Coupled from OnDraw for this usable trial | 5.5.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceTrialStep.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.4.2 | trialFresh uses the coupling at a fresh query | 5.5.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceTrialStep.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.5 | other transports remaining instructions | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NonceTrialStep.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.6 | apart excludes sign and star at one index | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NonceTrialPaid.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.7 | ordinal identifies call numbers from equal sign times | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NonceTrialService.lean, Uniform2752NonceReached.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.7.1 | reachedNumber transports the real ordinal to the trial time | 5.5.2.7 | 5 | astra-w22 | low | S | Uniform2752NonceTrialService.lean, Uniform2752NonceReached.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.7.2 | Compare two places reaching the same sign time | 5.5.2.7 | 5 | astra-w22 | low | S | Uniform2752NonceTrialService.lean, Uniform2752NonceReached.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.8 | padding exhibits a paid window for each uninterrupted sign | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NonceTrialPaid.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.9 | middle yields mid and a unique decoder on the first divergent hit | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NonceTrialService.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.3 | NonceSlots charges middle hits or disjoint padded sign intervals | 5.5 | 5 | astra-w22 | low | S | Uniform2752NonceSlots.lean, Uniform2752NonceDrawCharge.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.3.1 | Check 15 ≤ 26 for weakening the capped payment allowance | 5.5.3 | 2 | astra-w22 | low | S | Uniform2752NonceSlots.lean, Uniform2752NonceDrawCharge.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.3.2 | Transport the sign windows to the physical 3115008 padding charge | 5.5.3 | 5 | astra-w22 | low | S | Uniform2752NonceSlots.lean, Uniform2752NonceDrawCharge.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6 | Select the prior signing record before revealing the secret | 5 | 1 | astra-w22 | high | L | Uniform2752NonceReturnPrior.lean, Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1 | returnPrior produces the selector from ReturnAgreement and domain coverage | 5.6 | 5 | astra-w22 | low | S | Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.1 | Prove inside for trialSites a Q | 5.6.1 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.2 | Prove messages for every salt and message | 5.6.1 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.3 | ReturnChoice.record and necessary force all compatible actual returns | 5.6.1 | 5 | astra-w22 | low | S | Uniform2752NonceReturnChoice.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.4 | returnsOfShots gives Salts and BytesAgree from ShotTransfer and HeadAgreement | 5.6.1 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.4.1 | ReturnPicks and ReturnWinner expose a successful chosen visit | 5.6.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceReturnPicks.lean, Uniform2752NonceReturnWinner.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.4.2 | ReturnBlocked records the failure stage for an earlier paid pick | 5.6.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceReturnBlocked.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.4.3 | ReturnSingle.notBlocked excludes success at that same stage | 5.6.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSingle.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.4.4 | transfersOfShots transports the earlier success to contradict the block | 5.6.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceReturnTransfer.lean, Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.4.5 | Instantiate ShotTransfer for both compatible histories using 5.7.1 | 5.6.1.4 | 1 | astra-w22 | high | L | Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.6.1.4.6 | Instantiate HeadAgreement for both receipts using 5.7.4 | 5.6.1.4 | 1 | astra-w22 | high | L | Uniform2752NonceReturnBytes.lean, Uniform2752NonceReturnFields.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2 | Source.fitted supplies Fits for actual retained trials under runMatch | 5.6 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.1 | runMatch attaches the common menu and identifies active | 5.6.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.2 | Match installed seeds to the source via the attached row | 5.6.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.3 | activeTop identifies the successful root pair | 5.6.2 | 5 | astra-w22 | low | S | ReaderInstalledRunGrid2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.4 | saltMem and msgMem cover salt and message coordinates | 5.6.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.5 | drawKeeps supplies Keeps for D | 5.6.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.6 | installedCoeff supplies CoeffAt on the physical raw table | 5.6.2 | 5 | astra-w22 | low | S | Uniform2752NonceTopInstalled.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.7 | Identify point with point2752 | 5.6.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.8 | Transport SaltAt along equality of the signing salt function | 5.6.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.3 | Pack the issued key at a retained head | 5.6 | 5 | astra-w22 | med | S | Uniform2752NonceReturnPack.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.3.1 | paidPack uses the terminal head | 5.6.3 | 5 | astra-w22 | low | S | Uniform2752NonceReturnPack.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.3.2 | bankPack uses from_result | 5.6.3 | 5 | astra-w22 | low | S | Uniform2752NonceReturnPack.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.3.3 | Link the packed record to the prior service reply under ReturnAgreement | 5.6.3 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, ReaderInstalledRunGrid2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7 | Compare two physically compatible trials | 5 | 1 | astra-w22 | high | L | Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.1 | Transport a normalized shot across secrets | 5.7 | 1 | astra-w22 | high | L | Uniform2752NonceReturnShot.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.1.1 | normalizedShot converts an arbitrary salt success to a firstPaid shot | 5.7.1 | 5 | astra-w22 | low | S | Uniform2752NonceReturnShot.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.1.1.1 | retainedIndexed selects the retained singleton | 5.7.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceReturnShot.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.1.1.2 | off_agree identifies the normalized result | 5.7.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceReturnShot.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.1.2 | Transport successful owner replay across secrets via 2.4 and 5.7.2 | 5.7.1 | 1 | astra-w22 | high | L | ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.1.3 | Compare carry values in two runs before invoking owner replay | 5.7.1 | 1 | astra-w22 | med | M | ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.1.4 | Transport the winning shot back to the other actual payment | 5.7.1 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.1.5 | Specialize ShotTransfer to two retained outputs at the same message | 5.7.1 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.1.5.1 | receiptOf gives l.At for the source trial at its issuedKey | 5.7.1.5 | 5 | astra-w22 | low | S | Uniform2752NonceReturnReceipt.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.1.5.2 | makeShot produces the source FirstTrial at the accepted digest and place | 5.7.1.5 | 5 | astra-w22 | low | S | Uniform2752NonceReturnShot.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.1.5.3 | makeShot produces the target FirstTrial at the source digest and place | 5.7.1.5 | 5 | astra-w22 | low | S | Uniform2752NonceReturnShot.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.1.5.4 | Produce a target Reading and Shot for each source Reading with Shot | 5.7.1.5 | 1 | astra-w22 | high | L | ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.2 | Establish the upper gate across distinct secret keys | 5.7 | 1 | astra-w22 | high | L | ReaderPhysicalPlaces2752.md, Uniform2752NonceUpperOrigin.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.1 | Compare raw coefficients from both compatible sources | 5.7.2 | 1 | astra-w22 | med | M | Uniform2752NonceTopCoeff.lean, LowerLeafCall.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.2 | Compare prescribed chain packets for two different keys | 5.7.2 | 1 | astra-w22 | high | L | ReaderPhysicalPlaces2752.md (bramcohen/astra-w22-nonce 16bdc0301), ReaderChainU2752.lean (bramcohen/opus-h1-readerkf 39a223647) |
| 5.7.2.3 | Compare Builder source words across keys at a common layer and tree | 5.7.2 | 1 | astra-w22 | high | L | SignLogRetainedBatch2752.lean, SignLogA5Triples2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.3.1 | Prove equal tree register for the matched pair of builder calls | 5.7.2.3 | 1 | astra-w22 | med | M | ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.2.3.2 | Extract both Leaf.Built witnesses from Builder.cut at that tree | 5.7.2.3 | 5 | astra-w22 | low | S | SignLogRetainedBatch2752.lean, SignLogA5Triples2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.3.3 | Compute the common group f/12, in-group index f%12 and offset 8k | 5.7.2.3 | 2 | astra-w22 | low | S | SignLogRetainedBatch2752.lean, SignLogA5Triples2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.3.4 | Identify the group seed with the initial seedWords separately in each run | 5.7.2.3 | 5 | astra-w22 | low | S | SignLogRetainedBatch2752.lean, SignLogA5Triples2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.3.5 | Use Builder.result separately on each side to reduce to the two selected ResultLeaf traces | 5.7.2.3 | 5 | astra-w22 | low | S | SignLogRetainedBatch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.3.5.1 | selectBatch splits a trace at the requested leaf index | 5.7.2.3.5 | 5 | astra-w22 | low | S | SignLogRetainedBatch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.3.5.2 | Apply Batch.frame separately to preserve the selected triple | 5.7.2.3.5 | 5 | astra-w22 | low | S | SignLogRetainedBatch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.3.5.3 | Recur past an earlier index in each selection independently | 5.7.2.3.5 | 5 | astra-w22 | low | S | SignLogRetainedBatch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.3.5.4 | Compare the two selected ResultLeaf outputs using different seeds and hashes | 5.7.2.3.5 | 1 | astra-w22 | high | L | Uniform2752JoinLeafDetLeaf.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.3.5.4.1 | Relate the initial polynomial words by shared coefficients despite distinct seeds | 5.7.2.3.5.4 | 1 | astra-w22 | high | L | Uniform2752NonceTopCoeff.lean, LowerLeafConversion.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.3.5.4.2 | Compare leaf, offset and index at chain entry | 5.7.2.3.5.4 | 1 | astra-w22 | med | M | Uniform2752JoinLeafDetLeaf.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.3.5.4.3 | Transport CAgree across both Via traces using only matched prescribed packets | 5.7.2.3.5.4 | 1 | astra-w22 | high | L | Uniform2752JoinLeafDetChain.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderChainU2752.lean (bramcohen/opus-h1-readerkf 39a223647) |
| 5.7.2.3.5.4.4 | Read the equal endpoint via source_off and the two output dispatches | 5.7.2.3.5.4 | 1 | astra-w22 | med | M | Uniform2752JoinLeafDetLeaf.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.3.6 | Transport both stored triples back to the logical source address | 5.7.2.3 | 5 | astra-w22 | low | S | SignLogRetainedBatch2752.lean, SignLogA5Triples2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.4 | Compare both cuts and reconstructed upper reads | 5.7.2 | 1 | astra-w22 | med | M | SignLogRetainedBatch2752.lean, Uniform2752NonceUpperTrace.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.5 | Compare common owner control demands at distinct digests for 2.1 only, outside same-digest ShotTransfer | 5.7.2 | 1 | astra-w22 | high | L | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.2.5.1 | Both normalized FirstTrial witnesses in ShotTransfer use the source digest and place | 5.7.2.5 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.5.2 | Pair the common owner demands when distinct accepted digests reach the same place | 5.7.2.5 | 1 | astra-w22 | high | L | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.3 | Transport offer tag 4 replies across the cut | 5.7 | 1 | astra-w22 | med | M | Uniform2752NonceDirectGate.lean, NonceCount2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.3.1 | DirectGate.read handles recorded tag 4 and fixed nonchain tag 0 | 5.7.3 | 5 | astra-w22 | low | S | Uniform2752NonceDirectGate.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.3.1.1 | Physical.word_zero and shape_disj exclude the low-byte gate | 5.7.3.1 | 5 | astra-w22 | low | S | Uniform2752NonceDirectGate.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.3.1.2 | Packets.offer_class classifies the offer | 5.7.3.1 | 5 | astra-w22 | low | S | Uniform2752NonceDirectGate.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.3.2 | Extend recorded and fixed in directInput and prove Fits | 5.7.3 | 3 | astra-w22 | med | M | Uniform2752NonceDirectGate.lean, NonceCount2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.3.3 | Compare the original and normalized firstHash on tag 4 | 5.7.3 | 1 | astra-w22 | med | M | ReaderPhysicalSuccess2752.lean, Uniform2752NonceDirectGate.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.3.4 | Compare the two offer traces at 2.5 | 5.7.3 | 1 | astra-w21 | med | M | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.4 | Prove byte equality for a common ticket in two trials | 5.7 | 1 | astra-w22 | high | L | Uniform2752NonceReturnFields.lean, Uniform2752NonceReturnBytes.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.1 | Receipt.At.shared identifies salt, word, roots, accepted digest, place, profile and across | 5.7.4 | 5 | astra-w22 | low | S | Uniform2752NonceReturnFields.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.2 | Receipt.Shared.sameBytes reduces equality to Fields and readout | 5.7.4 | 5 | astra-w22 | low | S | Uniform2752NonceReturnFields.lean, Uniform2752NonceReturnReceipt.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.2.1 | Identify the left payload as some z from its receipt | 5.7.4.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnFields.lean, Uniform2752NonceReturnReceipt.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.2.2 | Identify the right payload as some y from its receipt | 5.7.4.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnFields.lean, Uniform2752NonceReturnReceipt.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.2.3 | Receipt.Shared.reads combines both sets of recorded fields | 5.7.4.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnFields.lean, Uniform2752NonceReturnReceipt.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.3 | Compare saved slots in the two heaps | 5.7.4 | 1 | astra-w22 | high | L | ReaderFieldsJoint2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.3.1 | Front.callbackTrail gives the two actual head trails | 5.7.4.3 | 5 | astra-w22 | low | S | ReaderFieldsJoint2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.3.2 | Establish callbackPairAt for each common completion using selectedWords | 5.7.4.3 | 1 | astra-w22 | high | L | ReaderFieldsJoint2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.3.3 | Supply a single model entry for two different keys in LowRun | 5.7.4.3 | 1 | astra-w22 | high | L | ReaderFieldsJoint2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.3.4 | Prove equal answers on the intersection of post-startup query lists | 5.7.4.3 | 1 | astra-w22 | high | L | ReaderFieldsJoint2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.3.5 | saved_pair yields the selected triple equalities under these hypotheses | 5.7.4.3 | 5 | astra-w22 | low | S | ReaderFieldsJoint2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.4 | Compare left outputs | 5.7.4 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.4.1 | Match the opposite half link from x17 at the two tips | 5.7.4.4 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.4.2 | Compare the half record's last writes at 24, 32 and 40 | 5.7.4.4 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.5 | Compare right outputs | 5.7.4 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.5.1 | Match the chosen half and then the opposite quarter link | 5.7.4.5 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.5.2 | Compare the opposite quarter record's last writes at 24, 32 and 40 | 5.7.4.5 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.6 | Compare every bank word | 5.7.4 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.6.1 | Match the callback query operands and apply the tag 4 rule to both answers | 5.7.4.6 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.6.2 | Compute the common winningMark displacement from the decoded answer at j | 5.7.4.6 | 3 | astra-w22 | low | S | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.6.3 | Compare each selected triple at displacements 0, 8 and 16 | 5.7.4.6 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.7 | Compare every nonce word | 5.7.4 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.7.1 | Pair depth-zero chosen nonce sources at ht0, ht1 and ht2 | 5.7.4.7 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.7.2 | Match the two HT3 nonce values at the common top index | 5.7.4.7 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.8 | Compare ring readouts | 5.7.4 | 1 | astra-w22 | high | L | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.8.1 | Follow both selected links in each actual tip | 5.7.4.8 | 1 | astra-w22 | high | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.8.2 | Identify the writer of the 32-bit word at selected quarter + 48 | 5.7.4.8 | 1 | astra-w22 | high | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.9 | Compare every leaf word | 5.7.4 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.9.1 | Compare the three opposite lower labels and the top label | 5.7.4.9 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.9.2 | Apply the same newCT divisor at each wire index | 5.7.4.9 | 3 | astra-w22 | low | S | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.10 | Compare selected sibling values, or compare encoded path coordinates under packedAt | 5.7.4 | 1 | astra-w22 | high | L | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.10.1 | packedAt substitutes equality of encoded path vectors for equality of raw opponents | 5.7.4.10 | 3 | astra-w22 | low | S | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.10.2 | Each actual source_at gives the corresponding opponent value via Retained.source | 5.7.4.10 | 5 | astra-w22 | low | S | SignLogActualSiblings2752.lean, SignLogRetained2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.10.3 | cursors computes the common segment boundaries for all four profiles | 5.7.4.10 | 5 | astra-w22 | low | S | ReaderFieldsRender2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.10.4 | Match the top segment's physical sources across the two runs | 5.7.4.10 | 1 | astra-w22 | high | L | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.10.5 | Match the lower segments' physical sources across the two runs | 5.7.4.10 | 1 | astra-w22 | high | L | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.10.6 | Match the owner segment's physical sources across the two runs | 5.7.4.10 | 1 | astra-w22 | high | L | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.11 | Reduce distinct messages on one issued ticket to shared post-startup observations | 5.7.4 | 3 | astra-w22 | med | S | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.11.1 | Shared.word and Shared.place identify Paid.rowIndex by substitution | 5.7.4.11 | 3 | astra-w22 | low | S | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.11.2 | Separate different message and seed startups from the shared-entry comparison | 5.7.4.11 | 1 | astra-w22 | high | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.5 | saltsOfExclusion deduces equal salt for a fixed message given cross-trial exclusion | 5.7 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSalts.lean, Uniform2752NonceReturnPicks.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.5.1 | Order the two selected payments on the common schedule | 5.7.5 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSalts.lean, Uniform2752NonceReturnPicks.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.5.2 | Apply the cross-trial exclusion of 5.6 to the strict case | 5.7.5 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSalts.lean, Uniform2752NonceReturnTransfer.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8 | Instantiate R9 release, StepsOff and signal on the actual verifier | 5 | 1 | astra-w22 | high | L | ReaderVerifierRelease2752.lean, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1 | won_priced recovers the winning verifier trace under the price hypotheses | 5.8 | 5 | astra-w22 | low | S | ReaderWinningWalk2752.lean, ReaderWinningMachine2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.1 | ReaderWinningLog, Machine, Walk and Pad expose the winning execution | 5.8.1 | 5 | astra-w22 | low | S | ReaderWinningLog2752.lean, ReaderWinningPad2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2 | Specialize execution to the switched program inputs and final memory | 5.8.1 | 1 | astra-w22 | med | M | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.1 | Prove same for the switched verifier | 5.8.1.2 | 1 | astra-w22 | med | S | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.2 | Supply kg at the installed public key | 5.8.1.2 | 1 | astra-w22 | med | M | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.3 | Deduce floor ≥ 3 from 380724 calls | 5.8.1.2 | 2 | astra-w22 | low | S | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.4 | Supply low for every signing call | 5.8.1.2 | 1 | astra-w22 | med | M | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.5 | Extract win at budget Q from Keep | 5.8.1.2 | 5 | astra-w22 | low | S | ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.6 | Supply PaidIssues for the compiled capped tree and padding 3115008 | 5.8.1.2 | 1 | astra-w22 | med | M | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.7 | Prove room from 380724 + (Q−6) ≥ 4 + Q | 5.8.1.2 | 2 | astra-w22 | low | S | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.8 | Specialize agree at time N and identify the padded history | 5.8.1.2 | 1 | astra-w22 | med | S | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.3 | Use the corrected physical cursor from logical field 180 down to 144 | 5.8.1 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.3.1 | Compute 0x70000 + 144 × 24 = 0x70d80 | 5.8.1.3 | 2 | astra-w22 | low | S | ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2 | machine_of_replay obtains Machine under the verifier equality and log hypotheses | 5.8 | 5 | astra-w22 | low | S | ReaderPassingMachine2752.lean, ReaderPassingQueries2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.1 | ReaderPassingMachine, Queries and Start recover initial queries | 5.8.2 | 5 | astra-w22 | low | S | ReaderPassingStart2752.lean, ReaderPassingQueries2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.2 | PassingPairs and Plain recover pair and plain reads | 5.8.2 | 5 | astra-w22 | low | S | ReaderPassingPairs2752.lean, ReaderPassingPlain2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.3 | PassingLower, Load and Owner recover lower operands | 5.8.2 | 5 | astra-w22 | low | S | ReaderPassingLower2752.lean, ReaderPassingOwner2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.4 | PassingUnary and Layer recover unary chains | 5.8.2 | 5 | astra-w22 | low | S | ReaderPassingUnary2752.lean, ReaderPassingLayer2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.5 | PassingRing, Sibling and Path expose the final path | 5.8.2 | 5 | astra-w22 | low | S | ReaderPassingRing2752.lean, ReaderPassingSibling2752.lean, ReaderPassingPath2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.6 | Identify these queries with the physical tape and verifier observation order | 5.8.2 | 1 | astra-w22 | med | M | ReaderWinningWalk2752.lean, ReaderPassingMachine2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.6.1 | Extract ok and novel from the actual winning finish | 5.8.2.6 | 5 | astra-w22 | low | S | ReaderWinningMachine2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.6.2 | Obtain issues from the issue log invariant | 5.8.2.6 | 5 | astra-w22 | low | S | ReaderWinningLog2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.6.3 | Obtain answers from the sign log invariant | 5.8.2.6 | 5 | astra-w22 | low | S | ReaderWinningLog2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.6.4 | Recover message and calls via passing_list | 5.8.2.6 | 5 | astra-w22 | low | S | ReaderPassingMachine2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.6.5 | Transfer the verifier reads through padding | 5.8.2.6 | 5 | astra-w22 | low | S | ReaderWinningPad2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3 | Connect retained issues to valid release history | 5.8 | 1 | astra-w22 | high | L | ReaderInstalledHistory2752.lean, ReaderReleaseTrace2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.1 | CreationTable.joined and selected link retained columns and cuts | 5.8.3 | 5 | astra-w22 | low | S | SignLogRetainedJoin2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.2 | Front.selectedOfRecords obtains the chosen records | 5.8.3 | 5 | astra-w22 | low | S | SignLogRetainedJoin2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.3 | ReaderReleaseTrace.valid preserves validity of historyCore | 5.8.3 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.4 | ReaderReleaseTrace.later gives growth under one history update | 5.8.3 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.5 | Bind signed to the actual paid ticket and returned bytes | 5.8.3 | 1 | astra-w22 | high | L | ReaderActiveWriter2752.lean, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.5.1 | ReaderReleaseTrace.signed extracts the issue and its chosen salt | 5.8.3.5 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.5.2 | Identify chosen with the actual retained choice at the issue | 5.8.3.5 | 1 | astra-w22 | high | L | R9aWriter2752.md, ReaderActiveWriter2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.5.3 | Compare two outputs at a shared salt and message using physical operand equality | 5.8.3.5 | 1 | astra-w22 | high | L | ReaderVerifierRelease2752.lean, ReaderR9Proof2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.6 | ReaderReleaseTrace.seen gives an observed or signed frame given read and present | 5.8.3 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.7 | no_issue excludes a matching issued frame given SameOpening and Ends | 5.8.3 | 5 | astra-w22 | low | S | ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4 | Descend backwards from the top output to an unsigned core or a charged event | 5.8 | 4 | astra-w22 | med | M | ReaderR9Recheck2752.md, ReaderR9Proof2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4.1 | Rule out a free unmarked top output absent the corresponding hit | 5.8.4 | 4 | astra-w22 | low | S | ReaderUpperRecovery2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4.2 | Follow prescribed-to-prescribed transitions through repeat or merge | 5.8.4 | 4 | astra-w22 | low | S | ReaderUpperRecovery2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4.3 | Account for the mixed free-to-prescribed transition | 5.8.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderR9Proof2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4.4 | Split all-free paths into ordered first reads and the inversions in 5.9 | 5.8.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderR9Proof2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4.5 | Descend the 46 lower rows through pair and unary first reads | 5.8.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderR9Proof2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4.6 | Exclude Id and Mem contradictions at actual first reads | 5.8.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderR9Proof2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4.7 | Invoke InC.mate, leaf and join grant closure on the actual history | 5.8.4 | 3 | astra-w22 | med | M | ReaderGrantClosure2752.lean, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5 | release_pair supplies so from off and supply | 5.8 | 5 | astra-w22 | low | S | ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.1 | ReaderReleaseRows.PacketRows.steps yields the descent steps from rows | 5.8.5 | 5 | astra-w22 | low | S | ReaderReleaseRows2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.2 | Instantiate P, xsA and yA from the heard core | 5.8.5 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3 | Prove all packet-row premises off I, L and η | 5.8.5 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3.1 | Define A, B and Id from the issued and passing operands | 5.8.5.3 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3.2 | Prove lastB by identifying B 45 with 13 plus the terminal cut | 5.8.5.3 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3.3 | Prove start at both row-zero sites and degree zero | 5.8.5.3 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3.4 | Supply unary for the sibling below cutDeg | 5.8.5.3 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3.5 | Supply unary for the active site below B j | 5.8.5.3 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3.6 | Supply pair for j below 45 and both successor bits | 5.8.5.3 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3.7 | Prove actual by realizing each needed read in the winning trace | 5.8.5.3 | 5 | astra-w22 | low | S | ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6 | release_pair supplies signal under the same off and supply | 5.8 | 5 | astra-w22 | low | S | ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.1 | localRun turns the scan event into the alarm given Machine and Installed | 5.8.6 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.1.1 | ReaderReleaseTrace.signal reduces the assertion to read, present, covered and noIssue | 5.8.6.1 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.1.2 | Prove read for the actual framed message query in es | 5.8.6.1 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.1.3 | Prove present for the same salt and message in T | 5.8.6.1 | 3 | astra-w22 | med | M | ReaderUpperRecovery2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.1.4 | Derive covered from the gathered event on the actual branch | 5.8.6.1 | 1 | astra-w22 | high | L | ReaderLaunchWitness2752.md, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.1.5 | Derive noIssue from 5.8.3.7 for every prior issue | 5.8.6.1 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.2 | On I or L choose xsA empty, making the event premise impossible | 5.8.6 | 5 | astra-w22 | low | S | ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.2.1 | Uniform2752PlayerPathKeepG.event_nil excludes the scan event for any point and answer | 5.8.6.2 | 6 | astra-w22 | low | S | Uniform2752PlayerPathKeepG.lean (main 9b5586cc3) |
| 5.8.6.2.2 | Unfold StepsOff to use the actual list only off I and L | 5.8.6.2 | 5 | astra-w22 | low | S | ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.3 | Instantiate Installed on this one winning history off I, L and η | 5.8.6 | 1 | astra-w22 | high | L | ReaderLaunchWitness2752.md, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.3.1 | list_eq uses the reverse ordered first-issue answers | 5.8.6.3 | 3 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.3.2 | answer_eq chooses the actual final message digest | 5.8.6.3 | 3 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.3.3 | Match alarm to the physical Stopped.signal event | 5.8.6.3 | 1 | astra-w22 | high | M | ReaderLaunchWitness2752.md, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.3.4 | Supply writer from the physical issued path and recovered operands | 5.8.6.3 | 1 | astra-w22 | high | L | ReaderActiveWriter2752.lean, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9 | Supply hL_pop on the pre-exchange tape population | 5 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.1 | hL_pop_of_preExchange combines hcov, hnt and hpair | 5.9 | 6 | astra-w22 | low | S | ReaderPopSuppliers2752.lean (main 9b5586cc3) |
| 5.9.1.1 | Build equiv from E₀ × Tp N to Ω₀ and redo exchange for each suffix | 5.9.1 | 4 | astra-w22 | low | S | ReaderR9Proof2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.1.2 | Check hN by comparing the physical horizon with 2^127 | 5.9.1 | 2 | astra-w22 | low | S | ReaderWriterLaunch2752.lean, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.1.3 | Show hUs projects to UsE | 5.9.1 | 4 | astra-w22 | low | S | ReaderR9Proof2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.1.4 | Define L false off Us for hL_off | 5.9.1 | 3 | astra-w22 | low | S | ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.2 | hcov covers the nonterminal match or a time inversion | 5.9 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.2.1 | Identify the free first-read indices a,b,c | 5.9.2 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.2.2 | Split unequal times into the four inversion cases or ordered reads | 5.9.2 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.3 | hnt prices a nonterminal match by floorQ² | 5.9 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.3.1 | Prove the test predictable before word i | 5.9.3 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.3.2 | Count the possible word completions fixing the intermediate | 5.9.3 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.4 | hpair costs floorQ² (h2_2752 + 3 h3_2752) | 5.9 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.4.1 | Double b<a pays terminal at b and link at a | 5.9.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.4.2 | Triple c<b pays terminal at c and link at b | 5.9.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.4.3 | Triple b<a<c pays link at a then the successor of b after a | 5.9.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.4.4 | Triple b<c<a pays the successor of b before a then link at a | 5.9.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.4.5 | Show the predictable first-successor indicators sum to at most one | 5.9.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.4.6 | Recover the full earlier intermediate from the fixed packet for the link count | 5.9.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.10 | Account for section 5 in the 32 MiB source closure | 5 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.1 | Enumerate reachable nonce and reader modules from the switched root | 5.10 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.1.1 | Count 211 nonce files and 418 reader, retained or R9a files by disjoint name filters | 5.10.1 | 2 | astra-w22 | low | S | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.1.2 | Intersect the final queue manifests with the section entry closures at identical revisions | 5.10.1 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.2 | Count their incremental source bytes after deduplication with other sections | 5.10 | 1 | astra-w22 | low | S | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.2.1 | Compute 770413 + 1752102 = 2522515 source bytes before reachability filtering | 5.10.2 | 2 | astra-w22 | low | S | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.2.2 | Assign each shared path to its least section index to make the contributions disjoint | 5.10.2 | 3 | astra-w22 | low | S | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.3 | Reconcile byte totals with the global closure | 5.10 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.3.1 | Check revised archive bytes and actual entry count after consolidation | 5.10.3 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.11 | Account for section 5 in the 10 h verification gate | 5 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.11.1 | Obtain queue measurements for all reachable section modules | 5.11 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.11.1.1 | Count zero matching module names in the historical timing CSV | 5.11.1 | 2 | astra-w22 | low | S | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.11.1.2 | Match clean queue timings to source and dependency revisions | 5.11.1 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.11.2 | Reconcile the measured contribution with the root verification schedule | 5.11 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.11.2.1 | Compute 57 < 36000/629 < 58 seconds per file for the hypothetical serial inventory | 5.11.2 | 2 | astra-w22 | low | S | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.11.2.2 | Measure scheduled root elapsed time including initialization and final checks | 5.11.2 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.12 | Check the 24 GiB per-module limit | 5 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.12.1 | Collect peak memory for each reachable section module via the queue | 5.12 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.12.1.1 | Match queue peaks to all reachable entries after any splits | 5.12.1 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.12.2 | Verify the maximum and remeasure any split modules | 5.12 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.12.2.1 | Convert 24 GiB to 24576 MiB | 5.12.2 | 2 | astra-w22 | low | S | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.12.2.2 | Check no swap and concurrent whole-run memory in the final schedule | 5.12.2 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
