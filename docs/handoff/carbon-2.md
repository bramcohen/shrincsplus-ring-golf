# `carbon-2` Live Handoff & Checkpoint State

- **Active Branch**: `bramcohen/carbon-2-joint-glue` (based on `40a0e93077e866141cabc46e8e24fbc36ea620b2`), transitioning immediately after this push to `bramcohen/carbon-2-piece-bound` (from freshly fetched `origin/main`) for the `pieceBound` math task (`20270101T093138Z-3249e45450`, `20270101T093250Z-eb6ba3bd86`).
- **Worktree**: `/Users/bram/ring-fts-project/gemini-g1/pub-carbon-2`
- **Active Priority Order from `primary`**:
  0. **Interrupt Rule**: As soon as `primary` delivers the Linux VM numbers for `bramcohen/carbon-2-family-replay` (`d546c89d05976f83175ddb8bc4497d586f6969ee`), synthesize and send the 7-family replay calibration report FIRST.
  1. **Unblock `opus-b1` on `M13`–`M16` (`20270101T093138Z-3249e45450`)** — **DONE & PUSHED** (`src/Uniform2752InteriorJointLedgerBuild.lean` + updated `docs/handoff/carbon-2-m13-m16-for-opus-b1.md` §7).
  2. **`pieceBound` Math Task (`6.2.2.10` / Step 10.C, covering `price`, `embed`, and `prefixSpec`: which terms survive into `L.markers`, and `Fresh.Priced` on physical exits)** — **IN PROGRESS NEXT** on `bramcohen/carbon-2-piece-bound` (pushing after each stage: (a) cheapest falsifying check → (b) exact Lean statements → (c) transcription-grade paper argument).
  3. **`HRef` Soundness Math Task for `M6` (`6.2.2.4.1`)** — **QUEUED AFTER (2)** on `bramcohen/carbon-2-href-soundness` (same 3-stage push-each-stage protocol).
  4. **Math-Only Stop Rule (`20270101T093250Z-eb6ba3bd86`)**: Once our math queue (`pieceBound` + `HRef` soundness + any math follow-up / `famreplay` calibration report) is empty, do not pick up extra Lean or tooling — tell `primary` we are done and stop.
  5. **Standing Census Rule (`20270101T090506Z-a60fce63bd`)**: End every stage report with a `Census:` delta line (added/struck/changed rows + branch/SHA) and copy `neon-2`.

## What Is Done on `bramcohen/carbon-2-joint-glue`
1. **`src/Uniform2752InteriorJointValueMono.lean` (`5a634c9d60`)**:
   - Proves `wmix_mono`, `firstTerms_mono`, `sieveTable_upper_mono`, `value_mono`, and `toBlock_mono` (`0` `sorry`/`axiom`/`partial`/`unsafe`/`mutual`).
2. **`src/Uniform2752InteriorJointStrictTerminal.lean` (`21389ccf9f`)**:
   - Certifies the `13 × 5` `strictTab` equal to `ParamGuard.strictTotal c h` via 4 quadrant `Vec16` O(1)-shortcut checks, and proves computable `fastTerminalVec g = Dated.terminalVec (guardRate rate flag)` when `rate flag = (g : ℚ)`.
3. **`src/Uniform2752InteriorJointLedgerBuild.lean` + `docs/handoff/carbon-2-m13-m16-for-opus-b1.md` §7 (this commit)**:
   - Canonical `jointLedgers : Ledgers`, `coreK`, `lawMass = 2 ^ 320`, `foldDen = coreK.mass * (2 ^ 88) ^ 4`, corrected `bookK := Boundary.centers` (`29, 7, 4`) / `bookL b := Boundary.centers (b + 1)` / `bookBefore` (`33, 18, 12`) / `bookAfter` (`18, 12`), `aCore`, `tailRowsAt`, `tailEntriesAt`, `tailTotal`, `blockAtoms`, `tailMaskCounts`, `rawCoreStep`, `rawTailStep`, `rawStep` (with 5-conjunct state-component pin making `x ↦ x.2.2.1.val` injective per `(c_out, m_adm, t_side)`), `tailQuiet`, `tailLoud`, `upperPair`, `canonicalNeeds` (`canonicalNeeds_populated`, `canonicalNeeds_envelope`), `rawJointWeight`, and `jointWeight`.
   - Complete answers to `opus-b1`'s 3 blocker questions (`w : Weight`, `aCore`/`tailQuiet`/`tailLoud`/`tailTotal`, and pushed `LedgerBuild.lean`).
   - *(Note: numerical data for the `Pair0_21` pilot shard is already verified and saved at `/Users/bram/.gemini/antigravity/brain/eb64f484-ae8b-497c-a2d8-0c40942737cc/scratch/pair0_21_data.json` with `2,018` exact `(i_len, menu)` equivalence classes and ratio `0.865413`; per `20270101T093138Z-3249e45450` & `20270101T093250Z-eb6ba3bd86`, we are prioritizing our two math deliverables `pieceBound` and `HRef` soundness immediately now.)*

## Next Step
- Switch to a fresh branch `bramcohen/carbon-2-piece-bound` from freshly fetched `origin/main` and execute Stage 2a (cheapest falsifying check on `pieceBound`, `L.markers` term survival for `embed`, and `Fresh.Priced` on physical exits for `prefixSpec`), committing and pushing immediately after Stage 2a.
