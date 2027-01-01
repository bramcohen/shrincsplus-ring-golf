# Vacuity audit 10: failure-log signer closing chain on `SignerLog.image`

Audit against `main` at `62db63a3f67802b7626f137eadbb67c297a927b6`, checking the
new failure-log signer closing chain across six commits:

1. **Submission split (`99793591a0cf8dc713a4a0506d96c20002b0dc53`):**
   `src/Images2752.lean`, `src/SignLogCode2752.lean`, `src/SignLogImage2752.lean`,
   `src/SecurityClose2752.lean`, and `src/Uniform2752ImageLiveInstance.lean`
   (`images2752` rebound to `SignerLog.image`, `SignerLog.sub = images2752`;
   `72,816`-byte `Signer.image` retained as `legacy2752`).
2. **Top-level completeness (`d24c944456b06fe0df10e958bfb5476a197dcb08`):**
   `src/SignLogComplete2752.lean` (`KeygenTie.path_of_tie_log`,
   `images2752_complete_log`, `images2752_complete_tie`).
3. **Target-stage tail (`901abd499c1bd4f19a3da394ced2677989336fac` and its
   extension in `69ccc596d11fdc56c7cf93e525b58efb78855a8d`):**
   `src/SignLogSegments2752.lean`, `src/SignLogTarget2752.lean`,
   `src/SignLogTargetMatch2752.lean`, `src/SignLogTargetTail2752.lean`,
   `src/SignLogMarkGate2752.lean`, `src/SignLogKeyLost2752.lean`,
   `src/SignLogKeyTail2752.lean`, and `src/SignLogMarkTail2752.lean`.
4. **Actual-run cover & fuel (`69ccc596d11fdc56c7cf93e525b58efb78855a8d`):**
   `src/SignLogExitLink2752.lean`, `src/SignLogStoppedLink2752.lean`,
   `src/SignLogScanLink2752.lean`, `src/SignLogIssueFuel2752.lean`,
   `src/SignLogHT2Progress2752.lean`, `src/SignLogSplitProgress2752.lean`,
   `src/SignLogSavedProgress2752.lean`, and `src/SignLogActualCover2752.lean`.
5. **Order / boot / issue producer modules (`51a1e1f5ba4067d75890f32b6e66163418358a5e`
   / tip of the order-and-boot branch at `51a1e1f5ba`):**
   `src/SignLogMarkedRows2752.lean`, `src/SignLogMarkedOrders2752.lean`,
   `src/SignLogOrders2752.lean`, `src/SignLogOrderReached2752.lean`,
   `src/SignLogOrderLoss2752.lean`, `src/SignLogOrderExtra2752.lean`,
   `src/SignLogBoot2752.lean`, and `src/SignLogIssue2752.lean`.
6. **Retry resumption producer module (`f0b1e8a4dab95638f2f507148078126ee841e941`):**
   `src/SignLogResumeLink2752.lean` (`Live'.resume_link`).

All hypotheses are audited against the actual `72,984`-byte failure-log signer
`SignerLog.image` (`8,006` code words in `src/SignLogCode2752.lean` + `40,960`
data bytes in `src/SignImage2752.lean`).

---

## Summary verdict

All audited Lean modules contain **zero** banned tokens (`sorry`, `admit`,
`axiom`, `native_decide`, `bv_decide`, `implemented_by`, `extern`, `unsafe`,
`#eval`).

**What is fixed relative to Audit 9:**
1. **14-refusal early abort fixed on `SignerLog.image`:** Direct execution of
   `SignerLog.image` confirms that `14` target-matching screening refusals no
   longer jump to `0x136c` (`reject`, `.exit = .failure`), as `legacy2752` did;
   instead the callback returns `0` (`x10 = 0`), jumps to the stage retry
   handler (`0x142c`, `0x143c`, `0x8cd8`, `0x8ce8 → 0x1450`), updates the bitmap
   or `0x58200` failure log, and retries cleanly on the next nonce.
2. **Template quantifier and off-selection `own` bugs fixed:**
   `SignLogTarget2752.segment` binds `launch sk m := restrict common (startup sk m)`
   inside each stage and wraps `(program v)` in `restrict (permitted u)`, so
   `S sk m` has no free `MachineState` parameter before `h`, and `guarded`,
   `zones`, `tableReach`, `visitReads`, `logLocations`, `logFlags`, and
   `logReplay` are all discharged unconditionally.
3. **Top-level `tail` signature match:** `SignLogMarkTail2752.tail` (`69ccc596d1`)
   matches the `tail` premise of `SignLogComplete2752.images2752_complete_log`
   (`d24c944456`) by `rfl` (`SignerLog.sub = images2752`,
   `CostBound.joint = withKeyEvent`).

**Blocking falsification and binder mismatches uncovered by this audit:**
1. **BLOCKING FALSIFICATION — Single-visit step/cycle count (`> 5.12 × 10⁹`
   steps, `> 6.12 × 10⁹` cycles) falsifies `Room a b`, `actualCover`'s `paths`,
   `ActualCover`, and universal `Submission.Termination` on `SignerLog.image`:**
   `SignLogActualCover2752.Room a b` requires
   `a + (396 * 2^25 + (6222 + b) * 26) ≤ CYCLE_LIMIT = 2^36 = 68,719,476,736`,
   capping a single paid visit at `b ≤ 2,131,990,762` instructions (`example_room`
   uses `b = 2,000,000,000 - 6,222`). Running `SignerLog.image` on the public
   fixture shows that **one single 4-stage paid visit (`0x1b48 → 0x1450`)
   executes `5,122,869,026` instructions and `6,123,338,150` cycles** even below
   full upper offer caps (`~6.08 × 10⁹` instructions / `~7.16 × 10⁹` cycles at
   full `[1328199, 1090041, 1100000, 1150000]` caps). Over `14 ≤ 26` paid visits,
   total instructions reach `> 71.7 × 10⁹ > 2^36`: `sub.run .sign` cuts off with
   `exit = .unfinished` (`output = none`), while `RetryPrefix.gaveUp` at `26`
   slots is **`false`** (because each stage `selfRunUntil` in
   `SignLogSegments2752` receives a fresh `2^36` step limit and wins on visit
   `14`). This falsifies both `paths` in `actualCover` and `ActualCover` itself
   (which quantify universally over `∀ h` with `root scanFull sk = some p`), and
   also falsifies universal `Submission.Termination` (`∀ hash, cycles < 2^36` in
   `ShrincsGolf/Statements.lean:62–64`) by visit `12`.
2. **IMAGE MISMATCH ON `issue` (`Issued.Signing images2752`):**
   `SignLogComplete2752.images2752_complete_log` requires
   `Issued.Signing images2752`, which after `99793591a0` concerns
   **`SignerLog.image`**. Every existing `Issued.Signing` / `SignPaidVerifier2752`
   module on `main` (`src/SignIssuePaths2752.lean`, `src/SignPaidVerifier2752.lean`,
   `src/SignWinningVerify2752.lean`) proves paths on **`Signer.image`
   (`legacy2752`)** (`ToFull` hardcoded to `3 * 9667`, without `0x58200` log
   checks or `0x8cd8`/`0x8ce8`). Moreover, `Issue.from_ht2` (`51a1e1f5ba`) only
   proves `Succeeds` (`.exit = .success`), not `Issued.Signing` (verifier
   acceptance of the emitted bytes).
3. **INVARIANT BINDER MISMATCH (`savedHistory` vs `savedInv`) ON `retry`:**
   `SignLogSavedProgress2752` (`69ccc596d1`) instantiates `LowerPaths` at
   `savedInv := withMemory entry h (SavedPath.projection tree)` to preserve the
   822 HT3 records at `0x50040..0x56700`, whereas `Live'.resume_link`
   (`f0b1e8a4da:src/SignLogResumeLink2752.lean:28`) hardcodes
   `savedHistory entry h` (which drops `SavedPath.projection tree`) and starts
   at `0x1450` rather than `0x1b48`.
4. **STARTUP BINDER MISMATCH (`0x11cc` existential vs `0x1238` `Started`) ON `Front`:**
   `SignLogActualCover2752.Front` (`69ccc596d1`) requires `Started sk m h v`
   (`commonCalls` + `v = evalWithAnswerFn h (startup sk m)` at `s.pc = 0x1238`)
   and `Live' … v` at the **same** `v`, whereas `SignLogBoot2752.boot_link`
   (`51a1e1f5ba`) stops `bootRun` at `0x11cc`, steps `28` instructions to
   `firstScan`, hides `v` in `∃ v, ExitLink … ∧ Live' … v`, and omits `Started`.

### Master audit table of undischarged hypotheses

| # | Undischarged hypothesis & location | Satisfiable on actual `SignerLog.image`? | Exact binder match with producer? | Quiet circularity? | Producer status |
|---|---|---|---|---|---|
| 1 | `fits`, `T : ∀ sk, KeygenTie.Tie sk`, `hm`, `hb` → `path` (`SignLogComplete2752:35, 51, 80`) | **YES** — keygen-only (`Keygen.Image2752.image` unchanged; `< 10⁸ ≪ 2³⁶` cycles). | **YES (`rfl`)** — `initialState … .keygen` is independent of `.sign`, so `Tie.leaves` on `main` unifies with `path_of_tie_log` by `rfl`. | **NO** | `path_of_tie_log` proved in `d24c944456`; the 4 `Tie` fields (`leaves`, `first`, `picked`, `retry`) remain keygen-side obligations. |
| 2 | `wire`, `query`, `accepts`, `verify : ∀ h m pk, Issued.Verify images2752 …` (`SignLogComplete2752:53–59`) | **YES** — `Verifier.image` and `2,752`-byte wire unchanged. | **YES (`rfl`)** — matches `Signer.IssueWire.verify` (`src/SignIssueWire2752.lean:26`). | **DEFERRED TO `issue`** — `IssueWire.accepts` *defines* validity as a verifying `Issued.Path` on `Verifier.image`, placing all byte-correctness content on `issue`. | **DISCHARGED ON `main`** (`Signer.IssueWire.verify`). |
| 3 | `issue : ∀ h sk m pk, … → Issued.Signing images2752 wire h sk m …` (`SignLogComplete2752:56–58`) | **YES** — `Issued.Signing` uses unbounded-fuel `Issued.Path` (no `CYCLE_LIMIT` cap), and `SignerLog.image` emits the exact same wire format on `x5=1, x10=0` `HALT`. | **NO — WRONG SIGNER IMAGE** — `src/SignIssuePaths2752.lean:167` and `src/SignPaidVerifier2752.lean` prove paths on `Signer.image` (`legacy2752`, `3*9667`), not `SignerLog.image`; `SignLogIssue2752` only proves `Succeeds`. | **NO** (must prove `SignerLog.image`'s emitted buffer at offset `80` drives `Verifier.image` to `HALT` under `pk`). | **NO PRODUCER ON `SignerLog.image` YET** (moreover `99793591a0` breaks `SignIssuePaths2752` & ~25 `Signer.*` files on `main` that still write `images2752` for `Signer.image`). |
| 4 | `D`, `covers`, `x`, `onMiss` for `KeygenTie.plan.lost_bound` (`SignLogComplete2752:60–64`) | **YES** — keygen-tree failure event `717/2¹⁴² ≤ 2047/2¹³⁹`, independent of `.sign`. | **YES** — identical binders to `Plan.lost_bound` / `Uniform2752KeyFailure.evidence_direct` on `main`. | **NO** | Keygen-side `EmptyRoot` / `Draw` inputs (no producer in the `SignLog*` branches). |
| 5 | `tail` (`SignLogComplete2752:65–67`) ← `SignLogMarkTail2752.tail` (`69ccc596d1`) | **CONCLUSION SATISFIABLE** (`≤ 1/2³⁹⁵` over random oracle), **BUT `work : ActualCover` PREMISE IS FALSE** (see #7). | **YES (`rfl`)** between `SignLogMarkTail2752.tail` (`69ccc596d1`) and `images2752_complete_log` (`d24c944456`; note `d24c944456` merged earlier `901abd499c` prior to `SignLogMarkTail2752`). | **NO** | Reduced in `69ccc596d1` to #6 (`rows`) and #7 (`work`). |
| 6 | `rows : ∀ sk m μ, HasRows sk m μ` ← `MarkedOrders` / `LocalOrder` (`69ccc596d1:SignLogMarkTail2752:51`, `51a1e1f5ba:SignLogMarkedOrders2752:40`, `SignLogOrderReached2752:28`) | **YES** — 14-refusal now exits to `missPC`, alternating `disc` preserves the `[722181, 898520]` priced prefix (`Root.priced`, `failed_take`), and encoding lower-level repeats `R z` via `root z = ⟨[],[],_⟩` rules out pass-0 twin vetoes off `¬ Good i`. | **YES (`rfl`)** — `markedRows_of_orders` (`51a1e1f5ba`) discharges `HasRows` (`69ccc596d1`) directly. | **NO** — `LocalOrder` requires deriving `lost (strictHit carry) (matchOffer carry) … 14 = true` from actual RV64 `localFailure`. | Probability bounds `owner_small`, `upper_small`, `owner_extra`, `ht0_extra` proved in `51a1e1f5ba`; RV64-to-`Root` extraction (`MarkedOrders`) has **no producer yet**. |
| 7 | `work : ∀ sk m, ActualCover sk m` ← `actualCover` (`Front`, `LowerPaths`, `Room a b`) (`69ccc596d1:SignLogMarkTail2752:19`, `SignLogActualCover2752:36–61`) | **NO — FALSIFIED ON `SignerLog.image`:** 1 full paid visit takes `5,122,869,026` steps (`6,123,338,150` cycles), violating `Room a b` (`b ≤ 2,131,990,762`) and cutting off `sub.run .sign` at `2³⁶` steps on visit `14 ≤ 26` while `RetryPrefix.gaveUp = false`. | **NO** — see mismatches #8 (`Front`), #10 (`issue` + `Room`), and #11 (`retry` `inv`). | **NO** | Bridge `Front.gaveUp` / `issue_fuel` proved in `69ccc596d1`, **but universal `∀ h` `ActualCover` and `Room a b` must be replaced** (see §3). |
| 8 | `Front` (`Started sk m h v`, `frontSteps ≤ a`, `Records inv`, `Live' … v`) (`69ccc596d1:SignLogActualCover2752:40–45` vs `51a1e1f5ba:SignLogBoot2752:51–84`) | **YES** — on `SignerLog.image`, `0x11cc` hits at `45,286,991` steps, `0x1238` is never hit earlier, `firstScan` reaches `0x1238` in `28` hash-free steps (`45,287,019`), and all `395,521` startup queries satisfy `common`. | **NO** — `boot_link` (`51a1e1f5ba`) stops at `0x11cc`, hides `v` in `∃ v`, and omits `Started sk m h v` (`commonCalls` and `startup = v` at `0x1238`). (`BootFrame` is polymorphic in `inv`, so `savedInv` fits.) | **NO** | `boot_steps`, `BootFrame.live`, `boot_link` proved in `51a1e1f5ba`; `BootFrame`, `TopTokens.Stored`, `commonCalls`, and `bootRun + 28 = startup` have **no producer yet**. |
| 9 | `clean : AtEntry … Reached h ((program v).S …) p` (`69ccc596d1:SignLogSplitProgress2752:33–34`) | **YES** — verified across `11,463,641` stage packets on the fixture (`unpackWord q.2 0 ≠ 3`, `row2752` matches `addr j p`, `selectPhys` enforces `a &&& 511 = p.1.val`). | **YES** inside `69ccc596d1` (`saved_entry` supplies `SavedPath.Data tree w` and `HT2Entry`). | **NO** | **No producer yet** for `Reached` (`Clean` on `ht2`, `ht1`, `ht0`, `owner` of `program v`). |
| 10 | `issue : AtEntry … (paidResult = .inr () → Succeeds image h w b)` ← `Issue.from_ht2` & `Issue.Agreement` (`69ccc596d1:SignLogSplitProgress2752:35–36` vs `51a1e1f5ba:SignLogIssue2752:87–98`) | **`SameHalt` YES; `(chain h w).2 + 1 ≤ b` NO under `Room a b`** (`5.12 × 10⁹ > 2.13 × 10⁹`). | **MINOR MISMATCH** — `Issue.from_ht2` takes `evalWithAnswerFn h (visit sk m …) = .inr ()` + `Started` + `Reached`, whereas `splitPaths` already reduced to `paidResult = .inr ()` on `(program v).visit`. | **NO** (`SameHalt` only transfers `fetch`, `x5=1`, `x10=0` after `owner` returns `some ()`). | `Issue.from_ht2` proved in `51a1e1f5ba`; `Issue.Agreement` (`SameHalt` + step bound) has **no producer yet**. |
| 11 | `retry : AtEntry … (paidResult = .inl stage → …)` ← `Live'.resume_link` (`69ccc596d1:SignLogSplitProgress2752:37–40`, `SignLogSavedProgress2752:28` vs `f0b1e8a4da:SignLogResumeLink2752:28`) | **YES** for `ExitLink` + `Live' … savedInv` at a realistic per-visit `b ≥ 6.1 × 10⁹` (**NO** under `Room a b`). | **NO — INVARIANT & ENTRY MISMATCH:** `saved_entry` uses `savedInv = withMemory entry h (SavedPath.projection tree)` from `w` (`0x1b48`), whereas `Live'.resume_link` (`f0b1e8a4da`) hardcodes `savedHistory entry h` and starts at `t` (`0x1450`). | **NO** | `Live'.resume_link` (`0x1450 → 0x1238` in `32` steps for `savedHistory`) proved in `f0b1e8a4da`; generalization to `withMemory` (`SignMemoryRetry`) and stage-failure path `0x1b48 → 0x1450` have **no producer yet**. |

---

## 1. Empirical falsification & verification checks on `SignerLog.image`

All checks were compiled and executed against the literal code words of
`SignerLog.image` (`99793591a0:src/SignLogCode2752.lean`, `32,024` bytes) and
`legacy2752` (`src/SignImage2752.lean`, `31,856` code bytes + `40,960` data
bytes) using `tools/rv-run.cpp`.

### 1.1 Check A — 14th screening refusal now retries on `SignerLog.image` (vs `0x136c` abort on `legacy2752`)

Feeding `14` target-matching unscreened rank-`0` replies (`ZERO_RANK = newNX 3 * 49781`)
to HT2 (`header = 0x304`) on paid nonce `0` (`d = 0`), followed by a normal
nonce `1` (`d = 1`):

* **`legacy2752` (`Signer.image`, `72,816` bytes):**
  ```text
  first_11cc steps=45286991 log=0 paid=0 idx=0
  first_1238 steps=45287019 delta=28 seen_11cc=1 log=0
  message 0 -> paid nonce 0 d 0
  0x1c88 x10=4 refused=14 offers=14
  0x136c x10=4 refused=14 offers=14
  0x1374 x10=1 refused=14 offers=14 -> reason="halt-nonzero"
  ```
* **`images2752` (`SignerLog.image`, `72,984` bytes):**
  ```text
  first_11cc steps=45286991 log=0 paid=0 idx=0
  first_1238 steps=45287019 delta=28 seen_11cc=1 log=0
  message 0 -> paid nonce 0 d 0
  0x1c88 x10=0 refused=14 offers=14
  0x142c x10=0 refused=14 offers=14
  0x1450 x10=0 refused=14 offers=14
  message 1 -> paid nonce 1 d 1
  0x1c88 x10=1 refused=0 offers=14 -> 0x1e00 (enters HT1)
  ```

### 1.2 Check B — Startup PC order, 4-stage packet replay, and `0x58200` failure log

Running the 4-stage replay and failure-log check across 5 paid visits (forcing
HT2, HT1, HT0, and Owner retries on visits `1..4` and issuing on visit `5`):

* Startup reaches `0x11cc` first at step `45,286,991` (`0x1238` is never visited
  before `0x11cc`) and reaches `0x1238` `28` ordinary instructions later at step
  `45,287,019` with `mem[0x58200] = 0`, `mem[0x18d8] = 0`, `mem[0x18d0] = 0`.
* All `395,521` startup hash calls satisfy `common`
  (`unpackWord q.2 0 ≠ 3 ∧ row2752 q = none`).
* Across all `14` stage executions (`11,463,641` total 64-byte packets), zero
  packets fall outside `permitted (addr j p)`, zero-leaf `fromLeaf` runs and
  selected-leaf replays match byte-for-byte in query transcript and `0x18f0`
  target, the `0x58200` failure-log counter advances `[0, 0, 1, 2]` with exact
  even (`2 * (p >> 9)`) and odd (`2 * p + 1`) keys at `0x58208..`, and visit `5`
  halts with `reason = "success"` (`2,752`-byte signature).
* *(Script note: `docs/reduction/scripts/SignLogRefusalFixture2752.py` and
  `SignLogTargetFixture2752.py` on `69ccc596d1` read `def code` from
  `src/SignLogImage2752.lean`; after `99793591a0` splits the literal into
  `src/SignLogCode2752.lean`, those two scripts need a 1-line path update to
  `src/SignLogCode2752.lean`.)*

### 1.3 Check C (Falsifying) — Single-visit instruction and cycle count vs `CYCLE_LIMIT = 2^36`

Measuring one single paid visit (`v1`, from `0x1b48` to `0x1450`) on the public
fixture when each stage runs near its offer cap (`1,092,830 / 1,328,199` HT2
offers, `623,383 / 1,090,041` HT1 offers, `1,005,405 / 1,100,000` HT0 offers,
and `1,150,000 / 1,150,000` Owner offers):

```text
at_1b48  steps=49,669,735     cycles=118,836,022    blocks=453,183
at_1450  steps=5,172,538,761  cycles=6,242,174,172  blocks=7,454,566
delta_v1 steps=5,122,869,026  cycles=6,123,338,150  blocks=7,001,383
  ht2: 1,236,733,452 steps (1,092,830 offers, ~1,132 steps/offer)
  ht1:   732,264,306 steps (  623,383 offers, ~1,175 steps/offer)
  ht0: 1,476,370,851 steps (1,005,405 offers, ~1,468 steps/offer)
  own: 1,677,500,405 steps (1,150,000 offers, ~1,459 steps/offer)
```

Extrapolating to the full `[1328199, 1090041, 1100000, 1150000]` offer limits
gives **`~6.08 × 10⁹` instructions** and **`~7.16 × 10⁹` cycles** for a single
worst-case paid visit (`26` paid visits ≈ `1.58 × 10¹¹` instructions and
`1.86 × 10¹¹` cycles, vs `CYCLE_LIMIT = 2^36 = 68,719,476,736` in
`ShrincsGolf/Parameters.lean:49`).

---

## 2. Top-level completeness (`SignLogComplete2752`, `d24c944456`) and split (`99793591a0`)

1. **Keygen premises (`fits`, `T`, `hm`, `hb`, and `D`, `covers`, `x`, `onMiss`):**
   `KeygenTie.path_of_tie_log` (`d24c944456:src/SignLogComplete2752.lean:35`)
   cleanly transports `KeygenTie.Tie sk` from `Top2752KeygenTie.lean` to
   `images2752` without rewriting `Tie.leaves`, because `initialState s .keygen sk`
   depends only on `s.image .keygen`, `s.sizes`, and `s.layout`. None of these
   premises depends on `SignerLog.image` or contains circularity.
2. **Verification & issued-signature agreement (`wire`, `query`, `accepts`, `verify`, `issue`):**
   * `Signer.IssueWire.verify` (`src/SignIssueWire2752.lean:26`) already
     discharges `verify` on `images2752`. However, `IssueWire.accepts` defines
     validity of `(b, digest)` *as* the existence of a verifying `Issued.Path`
     on `Verifier.image` (`src/SignIssueWire2752.lean:20–24`). That makes
     `verify` immediate by unpacking the salt, and places the entire soundness
     obligation — proving that a halting run of **`SignerLog.image`** writes a
     buffer at `[80..2832)` that `Verifier.image` accepts under `pk` — inside
     `issue : … → Issued.Signing images2752 …`.
   * **Missing `SignerLog.image` producer for `issue`:** All existing
     `Issued.Signing` and winning-callback verification proofs on `main`
     (`src/SignIssuePaths2752.lean`, `src/SignPaidVerifier2752.lean`,
     `src/SignWinningVerify2752.lean`) step **`Alias29.U2752.Signer.image`
     (`legacy2752`)**, with `ToFull` (`src/SignPaidVerifier2752.lean:24`)
     hardcoded to `3 * 9667` rather than `12250` and without the `0x58200`
     failure-log scan or `0x8cd8`/`0x8ce8` exits. Meanwhile,
     `SignLogIssue2752.Issue.from_ht2` (`51a1e1f5ba`) only proves
     `Succeeds SignerLog.image h s b` (`.exit = .success`), which proves that
     `sub.run .sign` outputs *some* 2,752-byte buffer, not that `Verifier.image`
     accepts it. Because `Issued.Signing` uses unbounded-length `Issued.Path`
     (`src/IssuedSignatures.lean:87–91`, independent of `CYCLE_LIMIT`), `issue`
     **is satisfiable** on `SignerLog.image`, but needs a `SignerLog` port.
   * **Build-breakage note on `99793591a0`:** Rebinding `images2752` to
     `SignerLog.image` while updating only `Uniform2752ImageLiveInstance.lean`
     leaves ~25 `Signer.*` files on `main` (`src/SignEntry2752.lean`,
     `src/SignFirstScan.lean`, `src/SignIssuePaths2752.lean`,
     `src/SignPaidVerifier2752.lean`, etc.) referencing `images2752` where
     `images2752.image .sign = Signer.image` was previously defeq; those
     old-signer modules must be pointed to `legacy2752`.

---

## 3. Detailed audit of `ActualCover`, `LowerPaths`, `Room`, and `Termination`

### 3.1 Why `Room a b`, `actualCover`'s `paths`, and `ActualCover` are false on `SignerLog.image`

In `69ccc596d1`:
* `SignLogMarkTail2752.ActualCover sk m` (`lines 19–23`) states:
  ```lean
  ∀ h p, evalWithAnswerFn h (root scanFull sk) = some p →
    (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none →
    RetryPrefix.gaveUp (jobPhys (Signer.TopTokens.mark p) (visit sk m)) m
      (tailEntry sk m) (2^25) 26 h = true
  ```
* `SignLogActualCover2752.actualCover` (`lines 55–61`) reduces `ActualCover` to
  producing, for every `(h, p)` with `root scanFull sk = some p`, witnesses
  `(inv, v, a, b)` satisfying `Front`, `LowerPaths … b`, and
  `Room a b : a + (396 * 2^25 + (6222 + b) * 26) ≤ CYCLE_LIMIT`.

**Counterexample oracle `h` falsifying both `paths` and `ActualCover`:**
1. Keep the public fixture's `KeyWord` answers so
   `evalWithAnswerFn h (root scanFull sk) = some p` holds (`frontSteps = 45,287,019`).
2. Select `14` distinct places `p₀, …, p₁₃` on nonces `0..13` (on pairwise-disjoint
   `LogRows.R` row domains). On each of `p₀, …, p₁₂` (`13` visits), set the
   offer packets as in Check C (§1.3) so HT2, HT1, HT0 succeed near their offer
   limits and Owner exhausts all `1,150,000` offers (`5,122,869,026` steps per
   visit). On `p₁₃` (the `14`th visit, with `k = 13 > 0` paid slots remaining),
   let HT2, HT1, HT0 succeed at the same depths and let Owner **accept** a
   screened rank on offer `1,150,000` (`~5.12 × 10⁹` steps).
3. **Physical machine (`sub.run .sign (sk, m)`):** Total instructions before the
   `14`th visit reaches its winning `ECALL` exceed
   `45,287,019 + 14 × 5,122,869,014 = 71,765,453,215 > 68,719,476,736 = 2^36 = CYCLE_LIMIT`.
   By `ShrincsGolf/Riscv.lean:199` and `ShrincsGolf/Programs.lean:76–80`,
   `Riscv.execute image CYCLE_LIMIT` stops at `0` remaining fuel with
   `exit = .unfinished`, so `(evalWithAnswerFn h (sub.run .sign (sk, m))).output = none`.
4. **Stage model (`RetryPrefix.gaveUp … 26 h`):** In
   `SignLogSegments2752.lean:81, 108`, each stage (`run` and `owner`) executes
   `selfRunUntil image … CYCLE_LIMIT` with its **own fresh `2^36` step limit**
   (each stage uses `< 1.7 × 10⁹ ≪ 2^36` steps). Thus `visit sk m` returns
   `.inl .owner` on visits `0..12` (`13` retries) and `.inr ()` (`Decision.issue`)
   on visit `13` (`14`th slot of `26`), so `RetryPrefix.gaveUp … 26 h = false` —
   contradicting `ActualCover sk m`!
5. A fortiori, `LowerPaths … b ∧ Room a b` has no solution `(a, b)` on this `h`
   (`5,122,869,014 ≤ b ≤ 2,131,990,762`).

### 3.2 Impact on `Completeness` (`tail ≤ 1 / 2^395`) vs `Submission.Termination`

These two contest obligations behave very differently with respect to the
`2^36` limit:

* **`Completeness` (`SignLogComplete2752`, probabilistic over random `h`):**
  The conclusion `tail ≤ 1 / 2^395` **remains true** on `SignerLog.image`,
  because under a random oracle an accepted upper stage averages `~55,000`
  offers (`< 10⁸` steps) rather than `10⁶` offers, so even `26` Owner-exhaustion
  visits average `~5.3 × 10¹⁰ < 2^36` steps, and the probability that `≤ 26`
  paid visits exceed `2^36` instructions before `RetryPrefix.gaveUp` is
  `≪ 2⁻⁵⁰⁰ ≪ 2⁻³⁹⁵`. To discharge `tail` on `SignerLog.image` as built, replace
  universal `ActualCover` (`∀ h`) by `CoversFailure` outside an explicit
  low-probability step-budget event (or bound per-visit steps conditionally on
  a per-stage offer-depth cap whose union cost over `26` slots fits inside the
  `1 / 2^395` margin, since `(1 / 120000)^26 ≈ 2⁻⁴³⁸·⁹ ≪ 2⁻³⁹⁵`).
* **`Certificate` / `Submission.Termination` (`ShrincsGolf/Statements.lean:62–64`,
  universal `∀ hash : Hash`):**
  `Submission.Termination` requires
  `∀ (hash : Hash) input, (evalWithAnswerFn hash (submission.run .sign input)).cycles < 2^36`
  for **every** oracle `hash`, with no probabilistic exception (and note
  `SignLoopTermination.reference_limits` at `src/SignLoopTermination.lean:206`
  assumed `Cycles.attemptAux ≈ 9.96 × 10⁸` ordinary cycles per paid visit, ~`5×`
  below the actual RV64 Wagner-tree instruction count). Because `12` worst-case
  paid visits on `SignerLog.image` already spend `12 × 6.12 × 10⁹ ≈ 7.35 × 10¹⁰ > 2^36`
  cycles (and even on `legacy2752` `14` worst-case visits exceed `2^36` cycles),
  **satisfying universal `Submission.Termination` requires an image-level cap**
  (for instance, an in-signer cycle/offer budget counter or reduced worst-case
  per-run work below `2^36` cycles across all reachable paid visits).

### 3.3 Binder mismatches inside the `ActualCover` / `LowerPaths` subtree

Once `Room a b` is replaced by a valid budget guard, three local binder gaps
between `69ccc596d1`, `51a1e1f5ba`, and `f0b1e8a4da` must align:

1. **`Front` (`69ccc596d1:SignLogActualCover2752:40`) vs `boot_link` (`51a1e1f5ba:SignLogBoot2752:72`):**
   `boot_link` packages `firstScan (bootRun sk m h).1` inside `∃ v, ExitLink … ∧ Live' … v`
   from `0x11cc`, omitting `Started sk m h v` (`commonCalls` and
   `evalWithAnswerFn h (startup sk m) = v` at `0x1238`). Because Check B (§1.2)
   confirms `0x1238` is never hit before `0x11cc` and `boot_steps` runs `28`
   hash-free instructions from `0x11cc` to `0x1238`, proving
   `evalWithAnswerFn h (startup sk m) = firstScan (bootRun sk m h).1` and
   exposing `v := firstScan (bootRun sk m h).1` directly (at
   `inv := withMemory (tailEntry sk m) h (SavedPath.projection tree)`) resolves
   the mismatch.
2. **`retry` (`69ccc596d1:SignLogSavedProgress2752:28`) vs `Live'.resume_link` (`f0b1e8a4da:SignLogResumeLink2752:28`):**
   `saved_tables` and `saved_entry` fix
   `inv := withMemory entry h (SavedPath.projection tree)`, whereas
   `Live'.resume_link` hardcodes `savedHistory entry h`. Generalizing
   `Live'.resume_link` to `withMemory entry h P` under `Stable P A` (mirroring
   `Live.failed_memory` in `src/SignMemoryRetry.lean:55`) and supplying the four
   failure-exit traces from `0x1b48` to `0x1450` (`0x142c`, `0x143c`, `0x8cd8`,
   `0x8ce8`) bridges `retry`.
3. **`issue` (`69ccc596d1:SignLogSplitProgress2752:35`) vs `Issue.from_ht2` (`51a1e1f5ba:SignLogIssue2752:94`):**
   `splitPaths` passes `paidResult entry h v n p = .inr ()` (already rewritten
   to `(program v).visit`), whereas `Issue.from_ht2` expects
   `evalWithAnswerFn h (visit sk m r a p) = .inr ()` + `Started` + `Reached`.
   Dropping `front.visit_eq clean` from `from_ht2` (3 lines) aligns the wrapper,
   leaving `Issue.Agreement` (`SameHalt` + step bound).

---

## 4. Detailed audit of `HasRows` → `MarkedOrders` / `LocalOrder` (`51a1e1f5ba`)

* **Exact binder match:** `SignLogMarkedOrders2752.markedRows_of_orders`
  (`51a1e1f5ba`) discharges `SignLogKeyTail2752.HasRows sk m mark`
  (`69ccc596d1`) with zero adapter needed.
* **Non-circularity and satisfiability of `LocalOrder` (`SignLogOrderReached2752:28`):**
  1. `LocalOrder` asks for `carry : Fin (newCT i.val)` and
     `root : ((drawSplit h.draw).N → Ans) → Orders.Root` with
     `pr (fun z => ¬ (root z).Good i) ≤ Rates.loss i.val` and
     `localFailure → lost (strictHit carry) (matchOffer carry) … ((root …).order i) 14 = true`.
  2. By `Root.priced` (`SignLogOrders2752:59`) and `failed_take`
     (`SignLogRowLimits2752:45`), `LocalOrder.toPriced` truncates the enlarged
     alternating discovery stream `((root z).order i)` (`1,150,000` / `1,100,000`
     offers) back to the priced prefix `(data i.val).offers` (`722,181` /
     `898,520`), avoiding any need to fit the `1 / 8192` enlarged shortage event
     into `Rates.loss i.val` (which is used for the signing compression moment,
     not `Completeness`).
  3. **Pass-0 twin-veto check (`src/SignOwnerOffer.lean:28`):** On Owner pass `0`,
     an offer satisfying `strictHit carry` can be declined only if
     `(saved s).twins ≠ 0` (a duplicate label in the internal child lists).
     Because `root` is existentially chosen on the nondraw table `z`, defining
     `root z := ⟨[], [], fun _ _ => false⟩` whenever *any* internal-list repeat
     `R z` occurs makes `(root z).Good 0 = False` on `R z`, preserves
     `¬ (root z).Good 0 → E z ∨ R z` (`owner_small` in
     `SignLogOrderLoss2752:75`, `pr R ≤ 1 / 2^89`), and guarantees `twins = 0`
     on `(root z).Good 0` so `simulation` holds strictly on `SignerLog.image`.
