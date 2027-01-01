# Handoff: `neon-2` (`bramcohen/neon-2-census-0101`)

## Done
- **All 4 parts + Passes 2–3 + peer fold-ins of `docs/reduction/StepCensus2752.md` pushed on `bramcohen/neon-2-census-0101`** (branched from `origin/main`, docs only):
  - **Parts 1–4**: Credited today's branches, added 18 new rows + struck 3 dead rows, swept 979 `origin/bramcohen/*` branch tips, and recomputed header counts.
  - **Pass 2 & Pass 3**: Classified `superseded` (`497`) and `off-route` (`221`) rows, added top-level section breakdown, folded `carbon-1` (Reader Risk #1 + compact `Low.late`), `carbon-2` (R1/R2), `neon-3` (R3 Base-85 codec/packer `57a483773a`), and `carbon-3` Reader Risks #2/#3 Stages (1)–(3) (`2ff2eaa052` + `5305702e786c`, M1–M5 module plan).
  - Current verified counts: `5,134` steps (`5,009` proof + `125` meas); statuses: `st2=1, st3=5, st4=2,323, st5=1,358, st6=604, superseded=497, off-route=221`.

## In Progress / Next Step
- Waiting on `primary` relay inbox for next assignment, peer census updates, or VM build results (`c3q12`, `c3q28`, `low-rows-terminal`, `reader-partial`, `IsolatedRunningReady2752`, `decl-shake`).

## Open Questions
1. `bramcohen/opus-b1-joint-staged` (M4, M5, M7 triple half; base fixes to `MiddleSlot`, `FrontRead`, `TripleRow`) is not pushed to `origin` yet — need its pushed branch + SHA to promote `6.2.2.12` from stage 4 to stage 5.
2. Whether the 10 `Sign*` commits landed on `main` since `e5449321ed` should promote specific `7.8*` rows from stage 5 to stage 6 (currently left at stage 5 pending axiom-report mapping).
