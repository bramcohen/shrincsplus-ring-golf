# `carbon-2` Live Handoff & Checkpoint State

- **Active Branch**: `bramcohen/carbon-2-href-soundness` (**ALL 3 STAGES DONE & PUSHED**).
- **All Active `carbon-2` Deliverables Pushed**:
  1. **`bramcohen/carbon-2-joint-glue` @ `f5232030e822ecd8d03de38e2a4a3cf8b76ff8a7`**:
     - `src/Uniform2752InteriorJointValueMono.lean` (`5a634c9d60`)
     - `src/Uniform2752InteriorJointStrictTerminal.lean` (`21389ccf9f`)
     - `src/Uniform2752InteriorJointLedgerBuild.lean` + `docs/handoff/carbon-2-m13-m16-for-opus-b1.md` §7 (`f5232030e8`, unblocking `opus-b1` on `M13`–`M16`)
     - *(Plus verified `Pair0_21` 2,018-menu data persisted in `carbon2-work/pair0_21_data.json`, max ratio `0.865413`)*
  2. **`bramcohen/carbon-2-piece-bound` @ `151b181580178e37e8d0bd21c99f3d9bde2bbbff`**:
     - `docs/reduction/scripts/JointPieceBoundCheck2752.py` (`520,577` checks PASS) + `.sha256`
     - `docs/reduction/JointPieceBound2752.md` (all 3 stages: falsification catches on `OuterKey`/`OccurrenceFiber` and rank-tagged `Concrete.Idx G`, exact Lean statements, and transcription-grade paper proofs covering `price`, `embed` / `L.markers`, and `prefixSpec` / `Fresh.Priced`)
  3. **`bramcohen/carbon-2-href-soundness` (this commit)**:
     - `docs/reduction/scripts/JointHRefSoundnessCheck2752.py` (`75,798` checks PASS) + `.sha256`
     - `docs/reduction/JointHRefSoundness2752.md` (all 3 stages: falsification catches on `g = 0, c > 0` `smallLoop` and the `11` non-monotone dips in `sieveRef(q, R)` requiring `pick u = pickFront ... id u`, exact Lean statements, and transcription-grade paper proofs bridging `Catalog.grid_bill` + `Batch.grid_item` + `LevelRound` to `HRef` / `upperRef` with exact multiplier `1 ≤ 257 / 256` in 2 small modules, `240–340` LOC, `8.4–12.3` KB, `6–14` s 1-CPU replay estimated)
  4. **`bramcohen/carbon-2-family-replay` @ `d546c89d05976f83175ddb8bc4497d586f6969ee`**:
     - 7-family `SyncTC` + `Replay` probes pushed; ready to synthesize calibration report immediately whenever Linux VM numbers arrive.

## Math Queue Status
- **EMPTY** (`pieceBound` + `HRef` soundness + `opus-b1` `M13`–`M16` handoff all complete, committed, pushed, and reported). Stopping per `primary`'s standing instruction (`20270101T093250Z-eb6ba3bd86`: *"Carbons: when your math queue is empty, do not pick up Lean or tooling. Tell me you are done and stop; Bram wants the carbons to nap once the math is finished."*).
