# Handoff: `neon-2` (`bramcohen/neon-2-census-0101`)

## Done
- **Part 1 (Credit today's branch work in `docs/reduction/StepCensus2752.md`)**:
  - Updated 91 rows in place with exact `branch + sha + module/theorem` evidence:
    - `4 -> 6`: 1 row (`9.3.3` `RelatedObservedReady2752` landed on `main` @ `392d492523`).
    - `4 -> 5`: 80 rows (48 pushed `*Ready2752` branches, `neon-2-reader-cheap-inputs` `b6e722164f`, `neon-2-reader-partial` `cdb84ff76b`, `neon-2-low-rows-terminal` `4a495fcaa1`, `neon-1-heavy-finaldate` `cf3a52a468` closing `3.4.4*`, `carbon-3-int3-signer` `1e14956398` closing `7.9*`, `int3-final-assembly` `8b0dacbaa7`).
    - `2 -> 5`: 3 rows (`6.2.2.10` & `6.2.2.11` via `neon-1-joint-prefix` `d40fad05ed`; `6.2.2.13` via `astra-w23-m1-joint` `40a0e93077`).
    - `2 -> 4`: 1 row (`6.2.2.12` via `carbon-2-joint-four` `77820e03d8`; `opus-b1-joint-staged` not yet pushed to `origin`).
    - Annotated `1.6.1` (`RankCertFast` C8), `3.2` (`neon-1-heavy-s1b` `26134b76b9`), `6.2` (`astra-w23-m1-joint`), `6.3` (`neon-2-late-swap` `c86d81a51b` + `LateFast c41/c42/c43`).

## In Progress / Next Step
- **Part 2**: Add today's new math-finding rows and strike dead rows (`pieceBound`, `HRef` soundness for M6, `FibreStagedModel` fields, compact `Low.late` route, Reader risks #1–#6, size cuts R1–R4, C5+/C8 layouts, ReadyList 24–26 dead after B1-A). Push after Part 2.
- **Part 3**: Leftovers sweep across public `bramcohen/*` branches for stage ≤ 4 rows, recording exact gap (`identical` / `needs a bridge` / `different statement`). Push after Part 3.
- **Part 4**: Recompute all header summary counts programmatically, push final commit, and send burn-down report + 22-input map + questions list to `primary`.

## Open Questions
- `bramcohen/opus-b1-joint-staged` (M4, M5, M7 triple half; base fixes to `MiddleSlot`, `FrontRead`, `TripleRow`) is not on `origin` yet; need its exact pushed branch/SHA to move `6.2.2.12` from stage 4 to stage 5.
