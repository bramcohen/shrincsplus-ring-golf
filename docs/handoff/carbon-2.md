# `carbon-2` Live Handoff & Checkpoint State

- **Active Branch**: `bramcohen/carbon-2-href-soundness` (created from `origin/main` at `392d492523`).
- **Completed Branches Pushed**:
  - `bramcohen/carbon-2-joint-glue` @ `f5232030e822ecd8d03de38e2a4a3cf8b76ff8a7` (`ValueMono.lean`, `StrictTerminal.lean`, `LedgerBuild.lean`, and `M13`–`M16` handoff unblocking `opus-b1`).
  - `bramcohen/carbon-2-piece-bound` @ `151b181580178e37e8d0bd21c99f3d9bde2bbbff` (all 3 stages of `pieceBound` + `L.markers` survival `embed` + `Fresh.Priced` `prefixSpec`, `520,577` checks PASS).
  - `bramcohen/carbon-2-family-replay` @ `d546c89d05976f83175ddb8bc4497d586f6969ee` (awaiting Linux VM replay timings from `primary`).
- **Worktree**: `/Users/bram/ring-fts-project/gemini-g1/pub-carbon-2`

## In Progress — Final Math Task: `HRef` Soundness (`M6`, `6.2.2.4.1` / `6.2.2.12`)
- **Stage 3a (Cheapest Falsifying Check)** — **DONE & PUSHED** (`00e96ea8a5f98336bc4204ca2bebbe3810396f97`; `75,798` checks PASS).
- **Stage 3b (Exact Lean Statements)** — **DONE & PUSHED** (`docs/reduction/JointHRefSoundness2752.md` §2: `small_toNat_eq`, `small_spec`, `levels_bound`, `hrefPrices`, `hrefPrices_pay`, `hrefPrices_bill_le`, `firstClass_col_mem`, `classPrices`, and `firstNontriple`).
- **Stage 3c (Transcription-Grade Paper Proof)** — **IN PROGRESS NEXT** (`docs/reduction/JointHRefSoundness2752.md` §§3–4, pushing immediately upon completion, then reporting math queue empty per `20270101T093250Z-eb6ba3bd86`).
