# Handoff — `carbon-1`

## Completed & Pushed Branches
- `bramcohen/carbon-1-time-budget-v3` @ `971b4507e978da417736e19164edcd0e6f25cb4f` (`TimeBudget2752` v3; `replay_notes.py` PASS).
- `bramcohen/carbon-1-late-fast-v2` @ `46ae1b0393e87e35ae9d91dbd512ab2938d4fc0a` (`LateFast2752` v2, `C4 + C4+`; audited & in Lean rollout on `neon-3-latefast-{c41,c42,c43}` + `neon-3-LateFastEndDP`).
- `bramcohen/carbon-1-rankcert-fast` @ `21309ec38e547d28a9c0bb37e672a3cfa85c331c` (`RankCertFast2752`, `C8`; in Lean rollout on `neon-3-rankcert-fast`).
- `bramcohen/carbon-1-heavy-retained-fast` @ `580829477c46d8479e13de14b0c122fc4c3fb66d` (`HeavyRetainedFast2752`, `C5 + C5+`; `replay_notes.py` PASS; in Lean rollout on `neon-1-heavy-s1b` and `neon-1-heavy-finaldate`).

## Task 1 (DONE — Stage 1–3 Complete): `ReturnAgreement` / `Reader.bounds` Risk #1 (`bramcohen/carbon-1-return-agreement`)
- **Stage (1) Exact Formal Statement — DONE** (pushed @ `4cd86bb61404eed96f34fd1e9ed2db2d56d9066c`).
- **Stage (2) Falsifying Truth Checks (RV64 + Formal Interface Audit) — DONE & APPROVED BY `primary`** (`20270101T092704Z-58d54fc7e3`):
  1. **Physical RV64 truth on `src/SignLogCode2752.lean` (`8,006` words, `eb9d8170...`) — HOLDS**:
     - Across distinct 256-bit secret keys `SK1 ≠ SK2` (satisfying `CoeffAt` on all `2,632` tag-1 queries at bits `128..256` and `Attached.seeds` on all `2,049` tag-231 `(j=45, e=35)` seed queries at bits `383..511`), distinct 32-byte messages `MSG1 ≠ MSG2`, 5 tries / 2 paid traversals / non-empty `0x58200` failure log + `logcheck` skip vs 1 try / 1 paid traversal / clean `0x58200 = 0` (plus both `logowner` `2*p+1` and `logbranch` `2*(p>>9)` verified), reaching the same kept ticket `(r_salt, a_digest)` produces **bit-for-bit identical 2,752-byte signatures** (`sig_sha16 = 8a1afe24d9556152`), accepted by `check_verifier_image.Model` in `2,257` queries.
  2. **Three Formal Falsehoods in `90e738c019`'s `ReturnAgreement` / `returnPrior` As Typed — FALSIFIED**:
     - **(F1) Downstream service mismatch (`returnInput` / `selector = some f` vs priced `issue`)**: `L = {(m0, (0, d0), z0)}` satisfies `Salts L ∧ BytesAgree L`, yet outside `L` with `opening = none` and `(h (msg 0 n)).toFin = d0`, `ReturnChoice.salt L n = 0` (`dif_neg`) gives `r.ticket h f n = some z0 ≠ none = r.issue d h n` (incompatible with `panels_service` `selector = none` in `BoundsOpenHypotheses.localPay` + `agreeStep`).
     - **(F2) Missing `DirectGate` / `extraRecorded` in unconstrained `rows`**: without `extraRecorded` (`DirectGate`, census `5.7.3.1–2`), tag-4 offer queries lie in `freeP`; shifting owner tag-4 offer `DRAWS[0] → DRAWS[0] - 1` at the identical `(SK2, MSG2, WIN_SALT, WIN_DIGEST)` yields a distinct valid 2,752-byte signature (`alt_sha16 = a72b514fc538d2e4`), accepted in `2,257` queries.
     - **(F3) Untraced `Receipt` quantifier in `HeadAgreement`**: `Receipt` carries an existential `Prior` untied to `Payment.Search` completions unless restricted to `Receipt.Traced` (`ProducedAgreement` via `tracedOf`, census `5.7.4.7.1.8` & `5.7.4.12`).
- **Stage (3) Paper Note, Module Plan & Deterministic Verifier — DONE**:
  - Added `docs/reduction/ReturnAgreement2752.md`, `docs/reduction/scripts/ReturnAgreement2752.py`, and `[ReturnAgreement2752]` in `docs/reduction/replay.toml`.
  - Retires `11` `Uniform2752NonceReturn*.lean` modules (`-49,098 B` Measured on `90e738c019`) and replaces them with `6` `selector = none` `issue_advance` + `DirectGate` + `ProducedAgreement` modules (`+24,000 to +34,000 B` Estimated; net `-15,000 to -25,100 B` raw, `-5` files, `+25 to +55 wall s` Estimated) feeding both `BoundsOpenHypotheses.agreeStep` (`cdb84ff76b`) and `scannedPopulation` (`hI_pop`, `hKb`).

## Next Active Task: Task 2 — Standalone `Low.late` (`lateSum <= 1144`)
- **Goal**: Design a standalone route to `Low.late` (`lateSum <= 1144` in `FinalAssembly`) bypassing `Uniform2752LatePort`'s `lateSum2752` (`474` private table modules, `~520 MB` raw).
- **Stages**:
  1. Exact formal statement of `Low.late` / `lateSum <= 1144` and current numeric margin (`1144` vs true late sum);
  2. Decompose into direct half (`pooled direct <= 723,609,753`) and incomplete half (`LateFast` already replaces the `59` `LateProduct` tables; check `Uniform2754LateIncompleteBound -> Uniform2753FromInitial`, `Alias29EndFull` `125` `End*` modules, `ChainCompactStoreRoot`, `ChainPrefixProof q=3..6`, `LateExact/Weighted*`), test whether compact DP/closed-form certificates exist for each, push checkpoint + handoff, and **report after Stage (2)** (with `Census:` line to `primary` and `neon-2`);
  3. Full paper design note + replay verifier with estimated bytes and time.

## Queued After `Low.late`
- **Task 3**: Reader risks `#4–#6` on `90e738c019`: `Factory` (`ReaderMeasureFactory2752.Factory` / `ReaderMeasureLaw2752.law`), `LocalRows` (`ReaderMeasureJoint2752.joint`), and `perm pi` (`ReaderMeasureMatch2752.placement`).
- **Paused**: `C6b+` (`RimInteriorFast2752` on `bramcohen/carbon-1-rim-interior-fast`).

## Open Questions for `primary`
- None on `ReturnAgreement2752` (ready for audit / Lean rollout); starting `Low.late` Stage (1)–(2) immediately after pushing `ReturnAgreement2752`.
