# `carbon-2` Live Handoff & Checkpoint State

- **Active Branch**: `bramcohen/carbon-2-piece-bound` (complete & pushed), transitioning immediately after this push to `bramcohen/carbon-2-href-soundness` (from freshly fetched `origin/main`) for Priority (3) (`HRef` soundness for `M6`).
- **Previous Branches Pushed**:
  - `bramcohen/carbon-2-joint-glue` @ `f5232030e822ecd8d03de38e2a4a3cf8b76ff8a7` (`ValueMono.lean`, `StrictTerminal.lean`, `LedgerBuild.lean`, and `M13`–`M16` handoff unblocking `opus-b1`).
  - `bramcohen/carbon-2-family-replay` @ `d546c89d05976f83175ddb8bc4497d586f6969ee` (awaiting Linux VM replay timings from `primary`).
- **Worktree**: `/Users/bram/ring-fts-project/gemini-g1/pub-carbon-2`

## Completed Deliverables
1. **Unblocked `opus-b1` on `M13`–`M16` (`f5232030e822ecd8d03de38e2a4a3cf8b76ff8a7` on `bramcohen/carbon-2-joint-glue`)**:
   - Authored and pushed `src/Uniform2752InteriorJointLedgerBuild.lean` (`410` lines, `0` `sorry`/`axiom`/`partial`/`unsafe`/`mutual`) and answered all 3 of `opus-b1`'s questions (`w : Weight`, `aCore`/`tailQuiet`/`tailLoud`/`tailTotal`, and `bookK := Boundary.centers` correction).
2. **`pieceBound` + `L.markers` Survival (`embed`) + `Fresh.Priced` (`prefixSpec`) (`bramcohen/carbon-2-piece-bound`)** — **ALL 3 STAGES DONE & PUSHED**:
   - **Stage 2a (`7477e96c04`)**: `docs/reduction/scripts/JointPieceBoundCheck2752.py` (`520,577` checks PASS) + `.sha256`; caught & fixed (i) `OuterKey` vs `OccurrenceFiber` boundary in `d40fad05ed` `RecordEncoder` and (ii) rank-tagged `LargeIdx := VArc × Fin 28` + `SmallIdx` in `88288617d9` `ConcreteLayout` for nontriple global `rank : Idx G → ℕ`.
   - **Stage 2b (`ee0e1d675f`)**: Exact Lean structure & theorem statements (`docs/reduction/JointPieceBound2752.md` §2).
   - **Stage 2c (this commit)**: Complete transcription-grade paper proofs & 4-module Lean plan (`docs/reduction/JointPieceBound2752.md` §§3–4; including global injective `siteTie < 318 < 2049`, `ties_on_fiber`, `fibreIntervals` disjointness, `putCols` bit-44 invariance, `freshPriced_on_fiber` 5-case predecessor discharge, and prefix-computable `Eblk` & `l₀`).

## Next Step (Final Item in `carbon-2` Math Queue!)
- Switch to fresh branch `bramcohen/carbon-2-href-soundness` from freshly fetched `origin/main` and execute the 3-stage push-each-stage protocol for **`HRef` soundness (`M6`, `6.2.2.4.1` / `6.2.2.12`)**:
  - **Stage 3a**: Cheapest falsifying Python check first → commit & push;
  - **Stage 3b**: Exact Lean theorem statement → commit & push;
  - **Stage 3c**: Transcription-grade paper proof → commit & push;
- Once `HRef` soundness is pushed and reported (and if `famreplay` VM numbers have not yet arrived), report math queue empty and stop per `20270101T093250Z-eb6ba3bd86`.
