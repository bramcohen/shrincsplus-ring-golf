# Handoff: `neon-2` (`bramcohen/neon-2-census-0101`)

## Done
- **All 4 parts of `docs/reduction/StepCensus2752.md` update complete and pushed on `bramcohen/neon-2-census-0101`** (branched from `origin/main`, docs only):
  - **Part 1 (`4f87979c15`)**: Credited 91 rows from today's branches (`neon-2`, `neon-1`, `carbon-2`, `carbon-3`, `astra-w23-m1-joint`, `int3-final-assembly`, `LateFast c41-c43`, `RankCertFast`, 49 pushed `*Ready2752` branches, and `main` landing `392d492523` `9.3.3`).
  - **Part 2 (`61d63a6f36`)**: Added 18 new rows (`6.2.2.12.1–6` `pieceBound`/`HRef`/`FibreStagedModel`, `6.3.2` + `6.3.2.1` compact `Low.late` & `LateFast`, `1.1.1.11.7–9` & `1.1.1.13.4.8.6` Reader risks #1/#4/#5/#6, `10.4.6–11` R1–R4 + C5+ + C8) and struck 3 dead rows (`3.2.4.2–4` ReadyList 24–26, dead after B1-A `f137edc32d`).
  - **Part 3 (`c21a484a28`)**: Swept 979 unique `origin/bramcohen/*` branch tips against all 2,669 stage ≤ 4 rows (264 matched rows; 263 already cited their module name in evidence, 1 newly annotated with `needs a bridge`).
  - **Part 4 (final commit)**: Programmatically recomputed and updated header summary counts in place (`5,122` steps = `4,997` proof + `125` measurement; stage `2:1, 3:1, 4:2667, 5:1501, 6:827`; blocking C `4 -> 1`, blocking D `5 -> 2`).

## In Progress / Next Step
- Waiting on `primary` relay inbox for next assignment or VM build results (`c3q12`, `c3q28`, `low-rows-terminal`, `reader-partial`, `IsolatedRunningReady2752`, `decl-shake`).

## Open Questions
1. `bramcohen/opus-b1-joint-staged` (M4, M5, M7 triple half; base fixes to `MiddleSlot`, `FrontRead`, `TripleRow`) is not pushed to `origin` yet — need its pushed branch + SHA to promote `6.2.2.12` from stage 4 to stage 5.
2. Whether the 10 `Sign*` commits landed on `main` since `e5449321ed` (`SignMenuLaterSelectedHalf`, `SignLowerSlotBeforeNext`, `SignLowerMarkUnaffected`, `SignLowerMarkAwayEnd`, `SignLogReaderOwnerInputsFrame`, `SignLogReaderRetainsFrame`, `SignTailLowerSiblingLevel`, `SignLogReaderHT3SiblingWrite`, `SignLogReaderHT3NonceWrite`, `SignTailOwnerSiblingLevel`) should promote specific `7.8*` rows from stage 5 to stage 6 (currently left at stage 5 pending axiom-report mapping).
