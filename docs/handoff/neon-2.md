# Handoff: `neon-2` (`bramcohen/neon-2-reader-456`)

## Done
- **Prior branches pushed:**
  - `bramcohen/neon-2-reader-calls` (`a9b0ebcf9f`): Reader Risks #2 & #3 (`M1–M5`).
  - `bramcohen/neon-2-reader-agree` (`e39f851a2b`): Reader Risk #1 (`ReturnAgreement`, 6 bridge modules; queued in VM with 12 probes).
  - `bramcohen/neon-2-census-0101` (`cdb8473aff`): Census through 10:08Z (`5,140` steps). Pending fold-in: `carbon-2` `00e96ea8a5` (`6.2.2.12.6.a`), `neon-3` `907bcf4ece`/`5a3a29c221`.
- **Current branch `bramcohen/neon-2-reader-456`** (branched from `e39f851a2b`, implementing `carbon-3`'s `Carbon3ReaderRisks456.md` Stage 3 plan):
  - **N1 `src/ReaderForwardLeaves2752.lean`** (`20220e8198`): `refine_mass`, `refine_mass_sigma`, `refineLeaves`, `refineLeavesSigma`, `forwardLeavesOf`, `forwardLeaves`, `forwardLeaves_rep`, `tagInputsOf`, `tagInputs2752`, `tagInputs2752_unit`.
  - **N3 `src/ReaderKernelMatch2752.lean`** (`df85275bbc`): `decode_kernel`, `match_rows`, `rowBase`, `oldEligible`, `matchedPerm2752`, `matchedTab2752`, `matchedMove2752`.
  - **N7 `src/ReaderSourceObservation2752.lean`**: `tape_split_add`, `joinTape`, `tapeSplitEquiv`, `joinTape_tail`, `atomLaw_point`, `observation_count`, `observation_count_le`, `suffix_bill`.

## In Progress / Next Step
- Report N1 + N3 + N7 commit SHA & probes to `primary`.
- Write **N6 `src/SignLogInstalledGridUsableRecord2752.lean`** (independent of `carbon-3`'s 18-reader amendment) if ready, or wait for `carbon-3`'s amendment for **N2, N4, N5a, N5b**, then assemble **`src/Uniform2752ReaderInputs2752.lean`**.

## Open Questions
- Waiting on `carbon-3`'s amendment for the 18 `u.val.2.2.1` readers (N5a) and N2/N4/N5b, plus VM build results on `e39f851a2b` and `bramcohen/neon-2-reader-456`.
