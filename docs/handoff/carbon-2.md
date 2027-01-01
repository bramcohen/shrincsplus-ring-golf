# `carbon-2` Live Handoff & Checkpoint State

- **Active Branch**: `bramcohen/carbon-2-joint-glue` (based on `40a0e93077e866141cabc46e8e24fbc36ea620b2`)
- **Worktree**: `/Users/bram/ring-fts-project/gemini-g1/pub-carbon-2`
- **Active Priority Order from `primary` (`20270101T085221Z-758b347824`, `20270101T085757Z-4ac2ae760d`, `20270101T090506Z-a60fce63bd`, `20270101T091315Z-29d56caac6`)**:
  0. **Interrupt Rule**: As soon as `primary` delivers the Linux VM numbers for `bramcohen/carbon-2-family-replay` (`d546c89d05976f83175ddb8bc4497d586f6969ee`), synthesize and send the 7-family replay calibration report FIRST.
  1. **`M13`–`M16` Lean Handoff to `opus-b1` (`docs/handoff/carbon-2-m13-m16-for-opus-b1.md`)** — **DONE & PUSHED** (prioritized immediately per `20270101T091315Z-29d56caac6` because `opus-b1` finished `ConcreteLayout` and is free now).
  2. **`Pair0_21` Pilot Shard Lean on `bramcohen/carbon-2-joint-glue`** — **IN PROGRESS** (`ValueMono.lean` pushed at `5a634c9d60`; remaining modules: `StrictTerminal`, `Sieve21`, `BookProfiles`, `LedgerBuild`, `Pair0_21` + replay probes).
  3. **`pieceBound` Math Task (`6.2.2.10` / Step 10.C, covering `price`, `embed`, and `prefixSpec`: which terms survive into `L.markers`, and `Fresh.Priced` on physical exits)** — **NEXT**
  4. **`HRef` Soundness for `M6` (`6.2.2.4.1`)** — **QUEUED AFTER (3)**
  5. **Standing Census Rule (`20270101T090506Z-a60fce63bd`)**: End every stage report with a `Census:` delta line (added/struck/changed rows + branch/SHA) and copy `neon-2`.

## What Is Done
1. **Pushed `docs/handoff/carbon-2-m13-m16-for-opus-b1.md` on `bramcohen/carbon-2-joint-glue`**:
   - Consolidated `guardPoint` vs `OuterKey` and `M8` (`full v` + `site_take`) answers.
   - Design Rules `R1`–`R5` (`MiddleSlot` exclusion; `lawMass = 2 ^ 320`, `foldDen = CoreCheck.K.mass * (2^88)^4`; strict positivity `0 < l.rate f` via `max 1 ...` for `JointDark.noDark`; `menu.first = 6 - k.val - c.2.2`; `menu.cap = exitCap k c (c.2.2 / 4)`).
   - Canonical `jointLedgers : Ledgers` definition using `Exact.groups ... Exact.rankToken` so `JointRankAtoms.rankTable` applies by `rfl` analytically while `BookProfiles` bridges to the `O(|hist|^2)` word histogram on shards.
   - Complete proof designs for `M13` (`CoreRowPay`), `M14` (`CrossedRowCost` using the singleton-`{upperPair}` `Needs` trick via `Dated.common_iff` + `Bands.fits_of_overflow`), `M15` (`FirstBlockRow`), and `M16` (`LedgerClose`).
2. **Pushed `src/Uniform2752InteriorJointValueMono.lean` (`5a634c9d60`)**:
   - Proves `wmix_mono`, `firstTerms_mono`, `sieveTable_upper_mono`, `value_mono`, and `toBlock_mono` (`0` `sorry`, `0` `axiom`, `0` `partial`/`unsafe`/`mutual`).
3. **Authored & pushed `src/Uniform2752InteriorJointStrictTerminal.lean`**:
   - Certifies the `13 × 5` `strictTab` equal to `ParamGuard.strictTotal c h` (`c < 13, h < 5`) via 4 quadrant `Vec16` O(1)-shortcut checks (`quadGrid_ff`, `quadGrid_ft`, `quadGrid_tf`, `quadGrid_tt`), and proves computable `fastTerminalVec g = Dated.terminalVec (guardRate rate flag)` whenever `rate flag = (g : ℚ)`.

## What Is In Progress
- Finishing & pushing the remaining `Pair0_21` pilot shard modules on `bramcohen/carbon-2-joint-glue`:
  - `src/Uniform2752InteriorJointSieve21.lean` (using the `2,018` exact `(i_len, menu)` equivalence classes of the `15,582` groups in `SieveColGroups.lean`, verified in Python to give `Pair0_21` `tot = 0xd3dd2bd7a4e07eea28c6bee9b97b823e6db529d84b2` vs `book = 0xf5c4cedc3e93b5db7185e583da109c4aa45f760a4ae`, ratio `0.86541`)
  - `src/Uniform2752InteriorJointBookProfiles.lean` + `src/Uniform2752InteriorJointLedgerBuild.lean`
  - `src/Uniform2752InteriorJointPair0_21.lean` + `Carbon2JointPair0_21{SyncTC,SkipTC,Replay}.lean`

## Next Step
- Commit & push `StrictTerminal` → `Sieve21` → `BookProfiles` + `LedgerBuild` → `Pair0_21` (pushing after each module), then immediately create `bramcohen/carbon-2-piece-bound` from `origin/main` and run the cheapest falsifying Python check on `pieceBound` (`price` + `L.markers` term survival + `Fresh.Priced` on physical exits).

## Open Questions
- None blocking; waiting asynchronously for Linux VM numbers on `bramcohen/carbon-2-family-replay` (`d546c89d05`).
