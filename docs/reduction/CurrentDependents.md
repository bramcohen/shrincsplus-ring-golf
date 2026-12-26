# Statements on main that assume `Current`

`Temperature.Current` (the argument-free warm hypothesis, [Uniform2754ChainRimWarmIdle.lean](../../src/Uniform2754ChainRimWarmIdle.lean):24) is false on main: a reader found an explicit counterexample in the old `pairRate`. Every statement below takes `now : Current`, so each is vacuous as it stands. The warm route repairs this by changing `pairRate` (only the release density moves, 4/2048 in place of 8/2048 for release dates ≥ 26) so that `Current` holds; until that lands and main is rebuilt on it, none of these counts as proved.

Found by a source scan on 26 December (main `b987fa94`, nothing built). Short names: JointShift = Uniform2754ChainRadiusProofJointShift, ChainWarmProof = Uniform2754ChainWarmProof, ChainRimWarm = Uniform2754ChainRimWarm, Light = Uniform2754Light. Importers counts direct import lines on main.

| module | statements (line) | binder | importers |
|---|---|---|---|
| Uniform2752ChainWarmFour | four_at_natural 48, four_total_at 63, direct_le_grouped 72, four_total_of_delta_at 99 | now | 0 |
| Uniform2752LightRetainedBudget | retained_of_ceilings_at 66 | now | 1 |
| Uniform2752LightSmallLoads | retained_of_ceilings_from_two_at 65 | now | 1 |
| Uniform2752LightTicketBudget | retained_at 28 | now | 0 |
| JointShiftCompressed | compressedBudget 87 | now | 1 |
| JointShiftEventScope | totalStage 59 | now | 1 |
| JointShiftForecast | fiveBudget 56 | now | 1 |
| JointShiftInvoice | surveyCombined 52 | now | 1 |
| JointShiftJoined | warmTotal 52, checkedDelta 59 | now | 1 |
| JointShiftLightJoined | joinedTotal 119, joinedPaid 125 | now | 4 |
| JointShiftReplayTotal | replayBudget 65 | now | 6 |
| JointShiftSlicedTotal | slicedBudget 96 | now | 1 |
| JointShiftWarm | combinedBooks 27, combinedDelta 35 | now | 1 |
| JointShiftWhole | hybridTotal 101 | now | 2 |
| ChainRimWarmIdle | activated 27 | now | 2 |
| ChainRimWarmLibrary | jointValid 52 | now | 2 |
| ChainRimWarmShared | sharedFormula 34, sharedInvoice 40 | now | 10 |
| ChainRimWarmTotal | formula 34, invoice 40 | now | 1 |
| ChainWarmProofCarry | Funded 28 | now | 1 |
| ChainWarmProofInvoice | invoice 60 | now | 1 |
| ChainWarmProofQ3 | afterThree 43 | now | 2 |
| ChainWarmProofRows | signedInvoice 55 | now | 5 |
| ChainWarmProofTraceEndTotal | charged 49 | now | 4 |
| ChainWarmProofTraceFinal | invoice 59 | now | 2 |
| ChainWarmProofTraceLimited | invoice 147, charged 177, withFinal 185 | now | 2 |
| ChainWarmProofTraceTotal | invoice 41, capped 58 | now | 1 |
| LightBankFinal | BankPlan 25 (field) | now | 0 |
| LightCachedInvoice | retained_cached 80 | now | 5 |
| LightGridPlan | PackedPlan.ofGrid 34 | now | 1 |
| LightMixedLoads | retained_of_bank_caps 97 | now | 5 |
| LightPackedAssembly | PackedPlan 121 (field), PackedPlan.ofUpper 143 | now | 2 |
| LightPackedBudget | packed_retained 61, packed_retained_of_rows 91 | now | 1 |
| LightPackedRoute | packed_route_retained 29, packed_route_retained_of_upper 73 | now | 1 |
| LightPaidFromCaps | joinedPaid_of_caps 73 | now | 1 |
| LightPlanBills | PackedPlan.ofBills 26 | now | 1 |
| LightPlanMirrors | PackedPlan.ofMirrors 28 | now | 0 |
| LightPlanRows | PackedPlan.ofRows 29 | now | 3 |
| LightPlanSix | PackedPlan.ofSix 29 | now | 1 |
| LightRetainedBudget | retained_of_ceilings 62 | now | 2 |
| LightSmallLoads | retained_of_ceilings_from_two 72 | now | 2 |
| LightTicketBudget | retained 54 | now | 4 |
| LightUnpackedRetained | retained_unpacked 44 | now | 2 |

Also carrying it, outside the scan's pattern:

- Two structures hold `now : Current` as a field: `BankPlan` (Uniform2754LightBankFinal:25) and `PackedPlan` (Uniform2754LightPackedAssembly:121). Every statement taking one of them assumes it indirectly, for example `packed_route_physicalLow` (LightPackedAssembly 176-182) and **`security_of_five` ([Uniform2754LedgerFive.lean](../../src/Uniform2754LedgerFive.lean):26-31)**. These were not enumerated.
- Uniform2754LightWarmPlan:17-19 has a macro `warmCurrent%` that inserts `Temperature.current` at type `Current`.
- `Uniform2752ChainRimWarmCurrent`:24 concludes `Current` from a hypothesis; it does not assume it.

Not checked: statements that reach `Current` only through a section variable, an arrow type or a binder split across lines; transitive importers; whether each statement's proof uses `now`.
