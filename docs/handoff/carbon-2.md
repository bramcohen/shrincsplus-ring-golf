# `carbon-2` Live Handoff & Checkpoint State

- **Active Branch**: `bramcohen/carbon-2-piece-bound` (created from `origin/main` at `392d492523`); `bramcohen/carbon-2-joint-glue` pushed at `f5232030e822ecd8d03de38e2a4a3cf8b76ff8a7` (`ValueMono`, `StrictTerminal`, `LedgerBuild`, and `M13`–`M16` handoff unblocking `opus-b1`).
- **Worktree**: `/Users/bram/ring-fts-project/gemini-g1/pub-carbon-2`
- **Active Priority Order from `primary`**:
  0. **Interrupt Rule**: As soon as `primary` delivers the Linux VM numbers for `bramcohen/carbon-2-family-replay` (`d546c89d05976f83175ddb8bc4497d586f6969ee`), synthesize and send the 7-family replay calibration report FIRST.
  1. **Unblock `opus-b1` on `M13`–`M16`** — **DONE & PUSHED** (`f5232030e822ecd8d03de38e2a4a3cf8b76ff8a7` on `bramcohen/carbon-2-joint-glue`).
  2. **`pieceBound` Math Task (`6.2.2.10`–`6.2.2.12`: `price`, `embed` / `L.markers`, `prefixSpec` / `Fresh.Priced`)** on `bramcohen/carbon-2-piece-bound`:
     - **Stage 2a (Cheapest Falsifying Check)** — **DONE & PUSHED** (`docs/reduction/scripts/JointPieceBoundCheck2752.py` + `.sha256` + `docs/reduction/JointPieceBound2752.md` §1; `520,577` checks PASS, catching and fixing (i) the `OuterKey` vs `OccurrenceFiber` boundary in `d40fad05ed` `RecordEncoder` and (ii) rank-tagged `LargeIdx := VArc × Fin 28` + `SmallIdx` in `88288617d9` `ConcreteLayout` for nontriple global `rank : Idx G → ℕ`).
     - **Stage 2b (Exact Lean Statements)** — **NEXT** (pushing immediately upon completion).
     - **Stage 2c (Transcription-Grade Paper Argument)** — **QUEUED AFTER 2b** (pushing section-by-section).
  3. **`HRef` Soundness Math Task for `M6` (`6.2.2.4.1`)** — **QUEUED AFTER (2)** on `bramcohen/carbon-2-href-soundness`.
  4. **Math-Only Stop Rule (`20270101T093250Z-eb6ba3bd86`)**: Once our math queue is empty, do not pick up extra Lean or tooling — tell `primary` we are done and stop.
  5. **Standing Census Rule (`20270101T090506Z-a60fce63bd`)**: End every stage report with a `Census:` delta line and copy `neon-2`.
