# `carbon-2` Live Handoff & Checkpoint State

- **Branch**: `bramcohen/carbon-2-joint-glue` (based on `40a0e93077e866141cabc46e8e24fbc36ea620b2`)
- **Worktree**: `/Users/bram/ring-fts-project/gemini-g1/pub-carbon-2`
- **Active Priority Order from `primary` (`20270101T085221Z-758b347824` + `20270101T085757Z-4ac2ae760d`)**:
  0. **Interrupt Rule**: As soon as `primary` delivers the Linux VM numbers for `bramcohen/carbon-2-family-replay` (`d546c89d05976f83175ddb8bc4497d586f6969ee`), synthesize and send the 7-family replay calibration report FIRST.
  1. **`Pair0_21` Pilot Shard Lean + `M13`–`M16` Handoff to `opus-b1` (with `M8` & `guardPoint` answers)** — **IN PROGRESS**
  2. **`pieceBound` Math Task (Step 10.C / 6.2.2.10 chronological interval factorisation for `FibreStagedModel.price` / `concreteGroupMean`)** — **NEXT**
  3. **`HRef` Soundness for `M6`** — **QUEUED AFTER (2)**
  *(Note: Reader `#4`–`#6` moved to `carbon-1` per `20270101T085221Z-758b347824`.)*

## What Is Done
1. **Sent `opus-b1` `M8` + `guardPoint` answers on relay (`2027-01-01T09:05Z`)**:
   - `guardPoint`: Guard sites at `(Role.guard, date 44)` **do** carry transport excess at lags `9..19` (slots `25..35`) and require non-zero displacement `d ≠ 0` from `w.pos 44` for `noEarlyGuard` (`Alias29ContactsGuard.lean:105`) at lags `< 9`. Offsets `Offsets := Σ h : Fin 5, Fin h.val → Fin 6` (`Uniform2752InteriorParamGuard.lean:15-24`) belong in `OuterKey` / `OccurrenceFiber`, fixing `guardPoint i := ((w.pos 44).val + (distance6 (o i)).val) % 2049`.
   - `M8`: Use the **full** 36-element `v := ((List.range 44).foldl (step K P I) ⟨[], []⟩).sel` in `p y := (site K I v (date y) (block y) (flag y) (guard y) : ℚ) / K.u` (**no** `.take m_y`), unifying by `rfl` with `Cert.arrival`, `Cert.terminal`, `Cert.front`, and `Cert.firstAge`, with one 6-line `site_take` lemma (`s ≤ t + 9`) bridging `Cert.charge` / `entry K P I (v.take t) t f`.
2. **Verified `Pair0_21` numerically in Python**:
   - All `75` `(k, q)` pairs pass coarse-`extraRef` sieve upper bound (`0` failures; worst ratio `0.99819` at `(16, 28)`).
   - Exact sieve `Pair0_21` (`k = 0, u = 16, q = 21`, `241` bands = `127` nontriple + `114` triple): `tot = 0xd896a53a31f4971e4ad3b3ed1caf9ad188e070a1e8a` vs `pairY bookKernel 0 21 = 0xf5c4cedc3e93b5db7185e583da109c4aa45f760a4ae` (`257 * tot ≤ 256 * book`, ratio `0.88471`).
   - Verified `CoreCheck.K.mass == F.MASS == F.R.MASS * 3963617280`, so `F.DEN == CoreCheck.K.mass * (2^88)^4` (do **not** multiply by `3963617280` a second time).
   - Verified `menu.first = 6 - k.val - c.2.2` (`BasicRate.basic_spec`: first nonzero `basic` slot is `7 - k.val` for all `75` pairs) and `menu.cap = JointCounts.exitCap k c (c.2.2 / 4)`.
3. **Authored `src/Uniform2752InteriorJointValueMono.lean`**:
   - Proves `wmix_mono`, `firstTerms_mono`, `sieveTable_upper_mono`, `value_mono`, and `toBlock_mono` (`0` `sorry`, `0` `axiom`, `0` `partial`/`unsafe`/`mutual`).

## What Is In Progress (Stage 1 Remaining Files on `bramcohen/carbon-2-joint-glue`)
- `src/Uniform2752InteriorJointStrictTerminal.lean` (`13 × 5` `strictTab` == `ParamGuard.strictTotal` + `fastTerminalVec` == `Dated.terminalVec (guardRate ...)`).
- `src/Uniform2752InteriorJointSieve21.lean` (`47 × 3 × 7` `sieve21Tab` certified `≥ upperRef 21 r first false (Wave.Books.capsOf 21)` via `RetainedFrontWalk.partial_field` + `SieveBoundAll.extra0_le..extra20_le` + `mxOf_mono` over `158`-element `allTriples21`).
- `src/Uniform2752InteriorJointBookProfiles.lean` + `src/Uniform2752InteriorJointLedgerBuild.lean` (fast `134/180/375/315` word-histogram bridge for `Core.masks`, canonical `jointLedgers : Ledgers`, `evalBandFast21`, and `M13`–`M16` handoff rules `R1`–`R4`).
- `src/Uniform2752InteriorJointPair0_21.lean` + `Carbon2JointPair0_21{SyncTC,SkipTC,Replay}.lean`.
*(Note: Do NOT import `src/Uniform2752InteriorJointMiddleSlot.lean`, which has a base `entry` ambiguity on `40a0e93077`.)*

## Next Step After Stage 1 Push
- Write `docs/handoff/carbon-2-m13-m16-for-opus-b1.md` on `bramcohen/carbon-2-joint-glue`, push, and send SHA to `primary` for `opus-b1`; then immediately run the cheapest falsifying Python check on `pieceBound` (`concreteGroupMean` / Step 10.C) and draft its exact statement + paper proof on a fresh docs branch from `origin/main`.

## Open Questions
- None blocking; waiting asynchronously for Linux VM numbers on `bramcohen/carbon-2-family-replay` (`d546c89d05`).
