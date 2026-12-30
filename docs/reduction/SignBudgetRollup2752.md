# 2,752 Per-Sign Block and Cycle Budget Roll-Up and Seam Audit

This note rolls up the proved per-sign compression-block and RISC-V cycle bounds on `main` (`b138cadb54`) across every segment of the 2,752-byte signer — from loader entry and the HT3 root build/walk through the salt scan, HT3 zero-HASH opening, lower hypertrees (`HT2`, `HT1`, `HT0`), FTS ring rows, owner menus and owner tree search, signature emission (`pack_sig`), and failure/refusal retry joins — against:

1. **The strict 2,752 exponential compression-block budget sheets** (`BUDGET_SIGN = 3,744,996`, base $R = 2^{16 / 3,744,996}$, moment gate $\mathbb{E}[R^{B_{\text{sign}}}] < 2^{16} = 65,536$), comparing `Uniform2752StrictSheet.strict2752`, `Uniform2752PhysRedesign.physRedesign`, and the coarser product-sample `OwnerIssuePrice.StrictRoom` route; and
2. **The deterministic RISC-V cycle plans** against `CYCLE_LIMIT = 2^36 = 68,719,476,736` (`ORACLE_QUERY_RISCV_CYCLES = 130` cycles per compression block), comparing the 15-payment moving-limit `LogCap.plan` (`67,017,582,400 < 2^36`) and the uncapped 26-slot reference `Signer.Plan.plan` / `SignHistoryTrace.withHistory`.

All arithmetic in every table and seam below is checked by `docs/reduction/scripts/SignBudgetRollup2752.py`.

---

## 1. Accounting Conventions, Signer Images, and Top-Level Budgets

### 1.1 Cycle and Block Accounting Predicates on `main`

Each oracle `ECALL` (`a7 = 1`) charges `1` compression block and `ORACLE_QUERY_RISCV_CYCLES = 130` interpreter cycles. Three different machine-execution predicates appear across the signer modules on `main`, and mixing them without converting `130 * b` is a main seam source (§4):

| Predicate | Signature / Meaning | Cycle Convention |
| --- | --- | --- |
| `Counted.Runs` / `LowerLeaf.Exact` / `HT3.Launch` | `(s, 0, 0) -> ... -> (t, c, b)` (`src/HT3Launch2752.lean`, `src/SignFirstScan.lean`, `src/LowerLeafBridge.lean`, `src/SignRoutePairCost.lean`) | **Total cycles** $c = o + 130 b$ (includes `130` per block). |
| `FixedSegment` / `SignLoop.Plan` / `LogCap.plan` | `FixedSegment im h post s b o` (`src/SignLoopTermination.lean`, `src/SignLogCapTermination2752.lean`) | **Separated `(blocks b, ordinary cycles o)`**; top-level total is `o + 130 * b`. |
| `RingRows.Run` / `MenuMiss.Path` | `Run h s t b` (`src/SignStoreRingRows.lean`, `src/SignMenuMiss2752.lean`, `src/SignOwnerSeek.lean`, `src/SignRouteOfferLoop.lean`) | **Blocks `b` only**; step count and ordinary cycles are existentially erased. |

Throughout §2–§3 below, every segment is listed with **Blocks `b`**, **Ordinary cycles `o`**, and **Total cycles `c = o + 130b`** side-by-side so running totals can be read directly against both `FixedSegment`/`LogCap.plan` and `Exact`/`Counted`.

### 1.2 Three Signer Image Targets

Modules on `main` target three distinct signer binaries:

1. **`Signer.image`** (`images2752.image .sign`, `src/SignImage2752.lean`): `7,964` code words (`31,856` B code + `40,960` B `.rodata` = `72,816` B). Uses `2^25` scan limit, `26` bitmap payment slots at `0x1454`, HT0 offer cap `898,520` (child `10,611`), Owner offer cap `722,181` (child `9,667`), and HALTs with status `4` on a 14th refusal (`SignRefusalExit.lean`).
2. **`SignerLog.image`** (`SignerLog.sub.image .sign`, `src/SignLogImage2752.lean`, `src/SignLogAdmission2752.lean`): `8,006` code words (`32,024` B code + `40,960` B `.rodata` = `72,984` B). Patches `54` words of `Signer.image` and appends `42` words (`0x8c70..0x8d18`) for the exact failure log at `0x58200`; enlarges HT0 offers to `1,100,000` (child `11,800`) and Owner offers to `1,150,000` (child `12,250`), and routes a 14th refusal to the local miss exit -> retry (`SignLogRefusal2752.Row.refused`). Still has `2^25` scan limit and `26` slots at `0x1454`.
3. **80-word capped log variant (`LogCap.Windows im`)** (`docs/reduction/Uniform2754WorkerThreeLogCap2752.md`, `src/SignLogCapTermination2752.lean`): patches `80` words of `SignerLog.image` — `0x11d8` -> `jal x3, 0x3bd4` (moving limit $n_j = 2^{25} - 2^{21} j$), `0x1454` -> `15` payment cap (`00f00393`), `54`-word helper `[0x3bd4, 0x3cac)` for moving limit + 128-bucket root-child hash chains (`[LIMIT, LIMIT + 512)` head arrays in each root child's unused second list and `entry + 28` link slots), and `24` call/full words (`4` per tree across `HT0`, `HT1`, `HT2`, `Owner 16`, `Owner 32`, `Owner 64`, leaving `HT3` untouched). **No concrete `Image` carrying these 80 words is defined on `main`** (Seam S1).

### 1.3 Strict 2,752 Compression-Block Budget Sheets (`BUDGET_SIGN = 3,744,996`)

For `BUDGET_SIGN = 3,744,996` and $R = 2^{16 / 3,744,996}$, the competition gate requires $\mathbb{E}[R^{B_{\text{sign}}}] < 2^{16} = 65,536$ (with optional Markov cutoff `HonestSignCutoff.cutoff = 94,561,149` blocks giving $R^{\text{cutoff}} = 2^{404}$ and tail $2^{-388}$ in `src/HonestSignCutoff2752.lean`). Three block-budget formulations exist on `main`:

| Sheet / Module | Proved Gate Theorem | Moment / Allowance | Role & Status on `main` |
| --- | --- | --- | --- |
| **`Uniform2752StrictSheet.strict2752`** (`src/Uniform2752StrictSheet.lean`, `src/Uniform2752Envelope.lean`) | `strict2752_check` (`decide +kernel`), `first_row` | **$65,470.1428 < 65,536$** (`+65.8572` spare) | 16-weight sheet `ws[0..15]`: deducts `ws[0] = 395,198` (`380,723` HT3 leaves + `14,475` proved HT3 top-tree moment fee `Uniform2752TopTablesRoot`) and `1` seed block (`R * run <= R^3,349,798`). Models `Signer.image` caps (`HT0 = 1,655,648`, `Owner = 804,416` above ring). |
| **`Uniform2752PhysRedesign.physRedesign`** (`src/Uniform2752PhysRedesign.lean`, `src/Uniform2752PhysStages.lean`) | `physRedesign_check` (`decide +kernel`), `redesign_run` | **$\le 65,505.502 < 65,536$** (exact $65,505.4986$, `+30.498` spare) | Physical execution order (`HT2 -> HT1 -> HT0 -> Owner`) with enlarged failure caps for `SignerLog` / `LogCap`: `ht0 = 1,870,411` (`+7,648` spare over two-list `1,862,763`; `+3,552` over single-list `1,866,859`) and `own = 1,250,000` above `ws[1..3]` (`ownerCap w = 2,061,372 / 2,078,683 / 2,102,862`). |
| **`OwnerIssuePrice.StrictRoom`** (`src/PaidRetry2752.lean`, `src/RetryAllowance2752.lean`, `src/OwnerIssuePrice.lean`) | `strict_iff`, `first_iff`, `later_iff` | Setup `532,332` leaves `3,212,664`; non-offer issue cap `n <= 2,949,350` (`3,021,005` / `3,013,949`) | **Does not close full sign on its own (Seam S7):** lower + owner menu/tree exponents consume `2,302,252 + b = 2,358,086 / 2,361,174 / 2,373,590`, leaving residual `k <= 591,264 / 588,176 / 575,760` (`strict_iff`), which falls **`188,880..231,534` blocks short** of `1 + RingRows.price` (`780,144..807,294`). |

#### Exact `strict2752` and `physRedesign` Row Weights (`ws[0..15]`)

| Weight | Blocks | Decomposition in `strict2752` / `physRedesign` |
| --- | ---: | --- |
| `ws[0]` | `395,198` | `380,723` HT3 leaf hashes + `14,475` proved HT3 top-tree moment fee (`Uniform2752TopTablesRoot`); leaves `3,744,996 - 395,198 = 3,349,798` (`R * run <= R^3,349,798` with leading `R` for the `1` seed hash). |
| `ws[1..3]` | `811,372` / `828,683` / `852,862` | Widths `16 / 32 / 64`: `RingRows.price` (`780,143 / 793,974 / 807,293`) + `FSReserve` (`96`) + `1` (salt) + owner table fees (`31,132 / 34,612 / 45,472`). |
| `ws[4..6]` | `616,738` / `970,458` / `617,736` | `HT0 / HT1 / HT2` success envelopes: leaf builds (`570,411 / 917,683 / 570,411`) + lower table fees (`46,327 / 52,775 / 47,325`). |
| `ws[8..11]` | `804,416` / `1,655,648` / `2,210,765` / `2,100,739` | Hard failure caps in `strict2752`: Owner `82,234 + 722,181 + 1`, HT0 `570,411 + 186,716 + 898,520 + 1`, HT1 `917,683 + 203,040 + 1,090,041 + 1`, HT2 `570,411 + 202,128 + 1,328,199 + 1`. (`physRedesign` raises HT0 to `1,870,411` and Owner extra cap to `1,250,000` above `ws[1..3]`.) |
| `ws[7], ws[12..15]` | `154`; `1,128 / 939 / 1,128`; `889,624` | Base extra factor `154`; `sibC` sibling-collision charges; owner full-menu fallback `807,293 + 97 + 82,234 = 889,624`. |

### 1.4 Deterministic RISC-V Cycle Plans (`CYCLE_LIMIT = 2^36 = 68,719,476,736`)

| Plan (`src/...`) | Envelope `(entry, scan, attempt, finish)` | Active Multipliers | Whole-Run Blocks | Whole-Run Ordinary Cycles | Whole-Run Total Cycles (`<= 2^36`) |
| --- | --- | --- | ---: | ---: | ---: |
| **`LogCap.plan`** (`src/SignLogCapTermination2752.lean`, `totals`, `plan_cycles_fit`) | Blocks: `(650,000, 1, 9,000,000, 0)`<br>Ord: `(4,415,500,000, 470, 2,830,000,000, 1,000,000)`<br>Total: `(4,500,000,000, 600, 4,000,000,000, 1,000,000)` | $n_j = 2^{25} - 2^{21} j$, $K = 15$:<br>**`2^22 = 4,194,304` net scans** ($2^{25}$ if $j=0$, shrinking by $2^{21}$ per retry; worst-case cycle corner $j = 14$ gives $2^{25} - 14 \cdot 2^{21} = 2^{22}$ scans + `15` attempts) | `139,844,304` | `48,837,822,880` | **`67,017,582,400`**<br>(`+1,701,894,336` spare) |
| **`Signer.Plan.plan` / `withHistory`** (`src/SignImagePlan2752.lean`, `src/SignHistoryTrace.lean`, `src/Alias29Cycles.lean`) | Blocks: `(491,160, 1, 7,431,667, 0)`<br>Ord: `(104,772,528, 120` or `250, 991,986,495, 20)` | `2^25 = 33,554,432` scans,<br>`26` attempts | `227,268,934` | `29,922,953,238` (`120`/scan)<br>`34,285,029,398` (`250`/scan) | `59,467,914,658` (`120`)<br>`63,829,990,818` (`250`)<br>**Mismatch vs 2,752 code (Seam S4)** |

> **Critical note on `Signer.Plan.plan`:** `Alias29Cycles.lean` computes cycle numbers for a 2,755 `ms_search` merge-sort signer (even using 2,755's HT1 offer cap `1,064,219` instead of 2,752's `1,090,041`). In actual 2,752 machine code, the quadratic frame-heap HT3 walk takes up to `~4.198B–4.409B` ordinary cycles (`40x` larger than `onceAux = 104,772,528`) and one paid attempt takes up to `8,924,590` blocks and `2,773,897,842` ordinary cycles (`2.8x` larger than `attemptAux = 991,986,495`). Thus **`LogCap.plan` is the only cycle plan on `main` whose numbers fit the 2,752 frame-heap signer**.

---

## 2. Startup and HT3 Root Roll-Up (`0x1000` -> First Salt Scan at `0x1238`)

This phase executes once per `sign` invocation before the salt loop starts. Running totals are tracked against `LogCap.plan.entry` (**`650,000` blocks / `4,415,500,000` ordinary cycles / `4,500,000,000` total cycles**) and `strict2752.ws[0] + 1` (**`395,198` moment-equivalent HT3 blocks + `1` seed block**).

| # | Segment & PC Range | Image & Proved Lemma on `main` (or `MISSING`) | Seg Blocks `b` | Seg Ordinary `o` | Seg Total `c = o + 130b` | Running Blocks (vs `650,000`) | Running Ordinary (vs `4,415,500,000`) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| **0.1** | Loader entry `0x1000 -> 0x5808` (`initialState` -> `HT3.start`) | `Signer.image`: `SignEntry2752.start` (`src/SignEntry2752.lean`) | `0` | `4` | `4` | `0` | `4` |
| **0.2** | HT3 leaf build (`34*12 + 4 = 412` leaves = `380,723` blk) + frame install (`<= 60,915` ord) + 1st tip (`1` blk) `0x5808 -> 0x5a3c` (`HT3.Launch.First`) | `Signer.image`: `HT3LaunchVisits2752.invocation_retained` (`src/HT3LaunchVisits2752.lean`); also `HT3LaunchOfficial2752.signer_from_ports` (`380,726` blk / `89,048,402` tot) | `380,724` | `39,553,757` | `89,047,877` | `380,724` | `39,553,761` *(true)*<br>`89,047,881` *(weakened)* |
| **0.3** | HT3 lazy/batch walk + frame-5 handoff to return `0x5a3c -> 0x1010` (`x10 = root` or `0`) | **`MISSING` on `main`** (Seam S2).<br>*Staged off `main`:* `HT3Return.Low.join` (`SignLogHT3LowJoin2752.lean`) + `launch_bind` (`SignLogHT3LaunchFixed2752.lean`) prove `0x5808 -> 0x1010` on `SignerLog.image` at `609,051` blk / `4,408,522,852` ord (weakening Seg 0.2 ord to `89,047,877` + walk `4,318,522,852`). *(Paper tight bound `SignLogHT3WalkReturn2752.md`: `+119,140` blk = `499,864` blk, `+4,107,830,338` ord; expected moment charged in `ws[0] = 395,198`.)* | `<= 228,327`<br>*(staged)*<br>`<= 119,140`<br>*(paper)* | `<= 4,318,522,852`<br>*(+`952,123` slack in `4,408,522,852`)* | `<= 4,348,205,362` | `609,051` | `4,408,522,856` |
| **0.4a** | *(Reject branch at `0x1010` if `x10 = 0`: `0x1010 -> 0x136c -> HALT`)* | `Signer.image`: `SignEntry2752.reject` (`src/SignEntry2752.lean`) | *(`0`)* | *(`5`)* | *(`5`)* | *(halted)* | *(halted)* |
| **0.4b** | Root-found dispatch `0x1010 -> 0x1018` (`x10 != 0`) | `Signer.image`: `SignEntry2752.selected` (`src/SignEntry2752.lean`) | `0` | `1` | `1` | `609,051` | `4,408,522,857` |
| **0.5** | `save_top` (copy 822 top records to `0x50040..0x56700`) `0x1018 -> 0x107c` | `Signer.image`: `SignSaveTop.run` (`src/SignSaveTop.lean`) | `0` | `14,382` | `14,382` | `609,051` | `4,408,537,239` |
| **0.6** | Two 128-bit divisions by `5 * 75,723` for top tokens/quotients `0x107c -> 0x10ec` | `Signer.image`: `SignTopTokens.run` (`src/SignTopTokens.lean`) | `0` | `<= 1,342` | `<= 1,342` | `609,051` | `4,408,538,581` |
| **0.7** | Build two WOTS DP count tables (`0x10000`, `0x28000`) `0x10ec -> 0x1114` | `Signer.image`: `SignCounts2752.run` (`src/SignCounts2752.lean`); combined `0x1018 -> 0x1114` = `SignHT3SavedStart.counts` (`<= 51,878` ord) | `0` | `<= 36,154` | `<= 36,154` | `609,051` | `4,408,574,735` |
| **0.8** | Narrow HT3 width-42 first-digit row `0x1114 -> 0x1154` | `Signer.image`: `SignNarrow2752.run` (`src/SignNarrow2752.lean`) | `0` | `3,589` | `3,589` | `609,051` | `4,408,578,324` |
| **0.9** | Seed oracle query & store (`0x18e0, 0x18e8`) `0x1154 -> 0x11cc` | `Signer.image`: `SignSeed2752.fixed` (`src/SignSeed2752.lean`) | `1` | `29` | `159` | `609,052` | `4,408,578,353` |
| **0.10** | First resume & limit install `0x11cc -> 0x1238` (`Scan 0`) | `Signer.image`: `SignFirstScan.FirstResume.run` (`28` ord; combined `0x1018 -> 0x1238` `Roots.start_rows`: `1` blk, `55,524` ord / `55,654` tot).<br>`LogCap.Windows`: `SignLogCapResume2752.resume_steps` (`33` ord via `0x3bd4`, Seam S3). | `0` | `28` (`Signer`)<br>`33` (`LogCap`) | `28` (`Signer`)<br>`33` (`LogCap`) | **`609,052`**<br>**(`+40,948` spare)** | **`4,408,578,386`**<br>**(`+6,921,614` spare)** |

> **HT3 Root Saved-Bridge Note (`src/SignHT3SavedRoot.lean`):** `Roots.from_root_preserved` on `main` proves only the final root-combine step from `HT3.Root.Ready` (assuming `TopBatch.prepared`) to `0x1010` in `successCost n i j` ordinary cycles (`0` blocks), feeding directly into `Roots.start_rows` (`0x1018 -> 0x1238`). It does not cover the interior HT3 tree walk `0x5a3c -> HT3.Root.Ready`.

---

## 3. Per-Scan Salt Gate and One Selected Sign Attempt Roll-Up

### 3.1 Per-Scan Salt Step (`0x1238` -> Next Scan `0x1238` / Reject `0x136c` / `Paying` `0x13c0`)

Each iteration `i` of the salt scan queries `1` block (`SaltWire.index`: prefix ++ message ++ salt counter `i`) and checks the digest gate, the 32-word history bitmap, and (on `SignerLog` / `LogCap`) the failure log at `0x58200` (up to `25` entries on `SignerLog`, `14` on `LogCap`):

| Image Target | Proved Lemma (`src/...`) | Blocks `b` | Ordinary Cycles `o` | Total Cycles `c` | Budget Comparison |
| --- | --- | ---: | ---: | ---: | --- |
| `Signer.image` (bare gate miss / bitmap check) | `SignSaltScanStep` (`<= 107` ord bare miss); `SignHistoryTrace.Live.tscan` (`src/SignHistoryTrace.lean`) | `1` | `101 + ticks a + 145 <= 248` | `<= 378` | Exceeds `SignImagePlan2752`'s `120` ord on bitmap skips (`<= 248 <= 250` in `withHistory`; Seam S4). |
| `SignerLog.image` / `LogCap.Windows` (incl. failure log) | `SignLogSaltHistory2752.history_comparison` (`src/SignLogSaltHistory2752.lean`); `SignLogCapGuard2752.guard_step` | `1` | `101 + ticks a + 322 <= 425` | `<= 555` | Fits `LogCap.plan.scan = (1, 470)` with **`+45` ordinary cycles spare** per scan. |

*(In the block-moment sheets `strict2752` / `physRedesign`, the `1` salt block of each selected attempt is paid inside `ws[1..3]` (`RingRows.price + 96 + 1 + ownerTable`), while unselected skips cost `1` block per failed digest/history draw inside the geometric scan envelope.)*

### 3.2 One Selected Sign Attempt (`0x13c0` `Paying` -> Winning `HALT` or Retry `0x1450`)

Once a scan passes the digest, bitmap, and failure-log gates, it enters `Paying` at `0x13c0`, increments `PAID`, and executes `HT3 opening -> HT2 -> HT1 -> HT0 -> FTS Ring -> Owner Menus & Tree -> pack_sig` (or aborts early on any layer exhaustion / 14th refusal to `0x1450 -> 0x11cc -> 0x1238`).

#### A. Known Milestone Checkpoints on `main` (Cross-Checked in `SignBudgetRollup2752.py`)

- **`LowerLeaf.All.prices` (`src/LowerLeafBridge.lean`, `Signer.image`) & `SignerLog.Leaf.build` (`src/SignLogLeafBuild2752.lean`):**
  - `HT2`: **`570,411` blocks**, `50,701,339` ordinary cycles (`+4 = 50,701,343` with prologue in `LogCap.built`), **`124,854,769` total cycles**.
  - `HT1`: **`917,683` blocks**, `91,808,835` ordinary cycles (`+4 = 91,808,839`), **`211,107,625` total cycles**.
  - `HT0`: **`570,411` blocks**, `50,701,296` ordinary cycles (`+4 = 50,701,300`), **`124,854,726` total cycles**.
- **`SignRoutePairCost.pair_prices` (`src/SignRoutePairCost.lean`, `Signer.image`, prologue + leaves + frame table + descent + first 2 tips):**
  - `HT2`: **`570,415` blocks**, `50,777,499` ordinary cycles, **`124,931,449` total cycles** (at `0x50f8`).
  - `HT1`: **`917,687` blocks**, `91,956,053` ordinary cycles, **`211,255,363` total cycles** (at `0x45f4`).
  - `HT0`: **`570,413` blocks**, `50,777,426` ordinary cycles, **`124,931,116` total cycles** (at `0x3ae0`).
- **First HT2 Request Including Salt (PR 451, `SignVisitHT2Pair.to_ht2_pair_exact`, `src/SignVisitHT2Pair.lean`):**
  - **`570,416` blocks** (`1` salt + `0` opening + `570,415` HT2 pair) and **`<= 124,937,885` total cycles** (`378 + 6,058 + 124,931,449`, i.e. `50,783,805` ordinary cycles) from `0x1238` to `m.pc = 0x50f8` (`slots m = 1,328,199`).
  - **`SignVisitHT2Parent.to_ht2_parent` (`src/SignVisitHT2Parent.lean`):** `+1` parent hash (`+85` ordinary, `+215` total) -> **`570,417` blocks** and **`<= 124,938,100` total cycles** to `f.pc = 0x4f2c`.
- **Three-Layer Lower-Tree Block Totals (`src/SignLoadedVisits.lean`, PR 457 `src/SignRouteTipParent.lean`, PR 489 `src/SignRouteTipAfterFresh.lean`):**
  - `SignLoadedVisits.lowerPrice(0)` = `2,058,505` (leaves) + `3,316,760` (`Signer.image` offers) + `5` (first tips `2+2+1`) = **`5,375,270 + seeks`**.
  - **PR 457 `SignRouteTipParent.parent_price`** (+2nd tips `2+2+1` + 1st parents `1+1+1` = `+8`) = **`5,375,278 + seek .ht2 + seek .ht1 + seek .ht0`**.
  - **PR 489 `SignRouteTipAfterFresh.three_tip_price`** (+3rd tips `2+2+1` = `+5`) = **`5,375,283 + seek .ht2 + seek .ht1 + seek .ht0`**.

#### B. Chronological Segment Table for One Paid Sign Attempt

Running totals track the worst-case deterministic envelope of one paid attempt against **`LogCap.plan.attempt` (`9,000,000` blocks / `2,830,000,000` ordinary cycles / `4,000,000,000` total cycles)**, with the corresponding **`physRedesign` / `strict2752` moment-sheet charges** noted alongside each layer. *(Per-layer `LogCap.rowCost` packs `4` prologue cycles + `leaf_ord` + `search_ord` (which includes `14 * 65,536 = 917,504` hit-decode cycles) + `3,082,492` handoff/opening/exit reserve = `leaf_ord + base_search_ord + 4,000,000`.)*

| # | Segment & PC Range | Proved Lemma on `main` (`src/...`) or `MISSING` | Seg Blocks `b` | Seg Ordinary `o` | Seg Total `c = o + 130b` | `LogCap` Running Blocks (vs `9,000,000`) | `LogCap` Running Ordinary (vs `2,830,000,000`) | Strict Sheet Charge (`physRedesign` / `strict2752`) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| **1.1** | Digest field decode (`0x13c0 -> 0x1b48`, `424` ord) + zero-HASH HT3 opening (`0x1b48 -> treePC .ht2`, `<= 5,634` ord) | `Signer.image`: `SignMenuRoutePath.begin_requests_framed` (`src/SignMenuRoutePath.lean`).<br>`SignerLog.image`: `SignLogToHT22752.Live'.to_ht2` (`src/SignLogToHT22752.lean`). | `0` | `<= 6,058` | `<= 6,058` | `0` | *(inside `3,082,492` HT2 reserve: `6,058` used)* | `0` blocks (HT3 already charged in `ws[0] = 395,198`) |
| **2.1** | **HT2** prologue (`4` ord) + leaf build (`570,411` blk, `50,701,339` ord) + frame install & first 2 tips (`+4` blk, `+76,156` ord) + 1st parent (`+1` blk, `+85` ord) -> `0x4f2c` | `LowerLeaf.All.prices`, `SignerLog.Leaf.build`, `LogCap.built`, `SignRoutePairCost.pair_prices` (`570,415` blk / `124,931,449` tot), PR 451 `to_ht2_pair_exact` (`570,416` blk w/ salt), `to_ht2_parent` (`570,417` blk w/ salt) | `570,416`<br>*(excl. salt)* | `50,777,584` | `124,931,664` | `570,416` | `50,777,584` | Covered inside `ws[6] = 617,736` (success) or `ws[11] = 2,100,739` (fail) |
| **2.2** | **HT2** 3rd tip (`+2` blk) + remaining tree traversal (`C = 101,064`, `2C = 202,128` total tree blk) + root offers (`M = 1,328,199` blk) -> `resultPC .ht2` (`0x1ee8`) | **Tree traversal `MISSING` on `main`** (`LogCap.SearchRun` open; `SignRouteBatchLoop.run` covers 2nd-pass combine only, cycles erased; Seam S5).<br>*Per-offer callback proved (`Signer.image`):* `SignRouteOfferStep.act` + `SignUpperCallback.after_hash` (`1` blk, `<= 137` ord miss, `<= 12,243` ord hit). | `<= 1,530,322`<br>*(total search `2C + M = 1,530,327` incl. `5` from 2.1)* | `<= 664,469,125`<br>*(total search `664,545,366` incl. `76,241` from 2.1)* | `<= 863,410,985` | `2,100,738` | `715,246,709` | `ws[6] = 617,736` (`570,411 + 47,325` fee) on pass; `2,100,739` hard cap on fail |
| **2.3** | **HT2 -> HT1** auth-path extraction + WOTS mark reveal + call setup `0x1ee8 -> treePC .ht1` (`0x1ef4`) | `Signer.image`: `SignMenuRoutePath.Report.path` (`src/SignMenuRoutePath.lean`, `src/SignPathHandoff.lean`) | `0` | `<= 6,850`<br>*(inside `3,082,492` HT2 reserve)* | `<= 6,850` | **`2,100,738`**<br>*(HT2 row)* | **`718,329,201`**<br>*(HT2 `rowCost`)* | `0` blocks |
| **3.1** | **HT1** prologue + leaf build (`917,683` blk, `91,808,835` ord) + frame install & first 2 tips (`+4` blk, `+147,218` ord) -> `0x45f4` | `LowerLeaf.All.prices`, `SignerLog.Leaf.build`, `LogCap.built`, `SignRoutePairCost.pair_prices` (`917,687` blk / `211,255,363` tot) | `917,687` | `91,956,053` | `211,255,363` | `3,018,425` | `810,285,254` | Covered inside `ws[5] = 970,458` (success) or `ws[10] = 2,210,765` (fail) |
| **3.2** | **HT1** 1st parent (`+1` blk) + 3rd tip (`+2` blk) + remaining traversal (`C = 101,520`, `2C = 203,040`) + root offers (`M = 1,090,041` blk) -> `resultPC .ht1` (`0x2278`) | 1st parent + 3rd tip in PR 457 `parent_price` / PR 489 `three_tip_price`; per-offer callback in `SignRouteOfferStep.act`. **Remaining traversal `MISSING`** (`LogCap.SearchRun` open; Seam S5). | `<= 1,293,077`<br>*(total search `2C + M = 1,293,081`)* | `<= 600,289,498`<br>*(total search `600,436,712`)* | `<= 768,389,508` | `4,311,502` | `1,410,574,752` | `ws[5] = 970,458` (`917,683 + 52,775` fee) on pass; `2,210,765` hard cap on fail |
| **3.3** | **HT1 -> HT0** auth-path extraction + WOTS mark reveal + call setup `0x2278 -> treePC .ht0` (`0x2284`) | `Signer.image`: `SignMenuRoutePath.Report.path` (`src/SignMenuRoutePath.lean`, `src/SignPathHandoff.lean`) | `0` | `<= 7,388`<br>*(inside `3,082,492` HT1 reserve)* | `<= 7,388` | **`4,311,502`**<br>*(HT2+HT1)* | **`1,413,657,244`**<br>*(HT2+HT1 `rowCost`)* | `0` blocks |
| **4.1** | **HT0** prologue + leaf build (`570,411` blk, `50,701,296` ord) + frame install & first 2 tips (`+2` blk, `+76,130` ord) -> `0x3ae0` | `LowerLeaf.All.prices`, `SignerLog.Leaf.build`, `LogCap.built`, `SignRoutePairCost.pair_prices` (`570,413` blk / `124,931,116` tot) | `570,413` | `50,777,426` | `124,931,116` | `4,881,915` | `1,464,434,670` | Covered inside `ws[4] = 616,738` (success) or `physRedesign.ht0 = 1,870,411` (fail) |
| **4.2** | **HT0** 1st parent (`+1` blk) + 3rd tip (`+1` blk) + remaining traversal (`C = 98,224`, `C` blk = `196,448` in `LogCap`; `192,352` two-list) + root offers (`1,100,000` `SignerLog`/`LogCap`; `898,520` `Signer`) -> `resultPC .ht0` (`0x2620`) | 1st parent + 3rd tip in PR 457 / PR 489; per-offer callback in `SignRouteOfferStep.act` (`898,520` on `Signer.image`). **Remaining traversal `MISSING`** (`LogCap.SearchRun` open; Seam S5). | `<= 1,296,446`<br>*(total search `1,296,448` on `LogCap`; `1,085,234` on `Signer`)* | `<= 618,114,242`<br>*(total search `618,190,368`)* | `<= 786,652,222` | `6,178,361` | `2,082,548,912` | `ws[4] = 616,738` (`570,411 + 46,327` fee) on pass; `1,870,411` (`physRedesign`) / `1,655,648` (`strict2752`) on fail |
| **4.3** | **HT0 -> Ring** auth-path extraction + WOTS mark reveal + ring entry `0x2620 -> 0x69cc` | `Signer.image`: `SignMenuRoutePath.Report.path` (`src/SignMenuRoutePath.lean`, `src/SignPathHandoff.lean`) | `0` | `<= 6,705`<br>*(inside `3,082,492` HT0 reserve)* | `<= 6,705` | **`6,178,361`**<br>*(3 lower rows)* | **`2,085,631,404`**<br>*(3 lower `rowCost`)* | `0` blocks |
| **5.1** | **FTS Ring** prologue (`0x69cc -> 0x6a8c`, `<= 993` ord) + rows `45..2` (`0x6a8c -> 0x6cf8`) + row-2 copy (`0x6cf8 -> 0x6d8c`, `<= 5,577` ord) | **Blocks proved (`Signer.image`):** `SignRingToMenu.to_menu_inputs` (`src/SignRingToMenu.lean`); prologue `SignStoreRingLoop.to_ordinary`, row-2 `SignRingRow2.run`.<br>**Rows 45..2 ordinary cycles `MISSING` in Lean** (Seam S6; paper `LogCap` budgets `45,051,910` ord covering `41,651,073`). | `780,143` (`h=4`)<br>`793,974` (`h=5`)<br>`807,293` (`h=6`) | `MISSING` in Lean;<br>`<= 45,051,910`<br>*(modeled cap)* | `<= 149,999,999` | `6,985,654` | `2,130,683,314` | Charged in `ws[1..3]` (`780,143 / 793,974 / 807,293`, plus `FSReserve = 96` + `1` salt) |
| **6.1** | **Owner Menu Clear** (`0x6d8c -> 0x7164`, `<= 24,580` ord) & **On-Demand Owner Menus** (`0x6da8`, `1 / 25 / 49` blk per tip; `<= 13,504` tips) | Clear: `SignStoreMenu.run` (`src/SignStoreMenu.lean`, `0` blk, `4 + 384*2^h <= 24,580` ord).<br>Single menu blocks: `OwnerMenu2752.priced` (`src/SignMenuPrice2752.lean`); prefixes `menu_price = ring + 49`, `pair_price = ring + 99`, `to_third_salt = ring + 148`.<br>**Menu ordinary cycles & cached-menu cap `82,234` `MISSING` in Lean** (Seam S6; `LogCap` budgets `13,504 * (49, 2630)`). | `<= 661,696`<br>*(cold `13,504 * 49`; `<= 82,234` w/ half-menu cache)* | `MISSING` in Lean;<br>`<= 35,515,520`<br>*(incl. `2,630`/tip)* | `<= 121,536,000` | `7,647,350` | `2,166,198,834` | Expected table fee `31,132 / 34,612 / 45,472` in `ws[1..3]`; cached cap `82,234` inside `ws[8]` / `physRedesign.own` |
| **6.2** | **Owner Tree Search** + **Owner Offer Callbacks** (`C <= 63,620` -> `2C = 127,240` blk in `LogCap`; `M = 1,150,000` `SignerLog`/`LogCap` or `722,181` `Signer`) | *1st-pass blocks proved (`Signer.image`):* `SignOwnerSeekRoute.Search.first_pass_salt` (`521,018 / 470,298 / 704,826` blk incl. cold menus).<br>*2nd-pass suffix blocks (`Signer.image`):* `SignOwnerPrefixOutput.Passage` (`<= 3*9,667 - r + 722,181`), **bridge `FirstPass -> Both` `MISSING`**.<br>*Per-offer callback (`Signer.image`):* `SignOwnerOfferRun.issued_bounded` (`1` blk, `<= 267` ord miss, `<= 12,265` ord hit).<br>**Owner traversal ordinary cycles & `LogCap` search `MISSING`** (Seam S6). | `<= 1,277,240`<br>*(`2C + M` in `LogCap`)* | `MISSING` in Lean;<br>`<= 607,699,008`<br>*(incl. `4,000,000` hit/pack/exit reserve)* | `<= 773,740,208` | **`8,924,590`**<br>**(`+75,410` spare)** | **`2,773,897,842`**<br>**(`+56,102,158` spare)** | Expected inside `ws[1..3]`; failure cap `physRedesign.own = 1,250,000` above `ws[1..3]` (`ws[8] = 804,416` in `strict2752`) |
| **7.1a** | **Winning Exit:** winning owner callback -> owner auth path -> `pack_sig` (`0x74a4 -> HALT`) | `Signer.image`: `SignWinningEmit2752.run_to_output`, `SignEmittedVerifier2752.Emitted.round_trip` (`1` blk, `<= 97,339` tot = `97,209` ord; `pack_sig` alone `SignPackRun.terminal` `0` blk, `<= 80,441` ord); `SignLogPackControl2752` preserves packer inputs across `LogCap` frames. | *(1 offer blk + `0` pack blk)* | `<= 97,209`<br>*(inside Owner `4,000,000` reserve)* | `<= 97,339` | **`8,924,590`** | **`2,773,897,842`**<br>*(Total `c = 3,934,094,542 <= 4,000,000,000`, **`+65,905,458` spare**)* | `0` extra blocks (`pack_sig` is zero-HASH; verifier takes `2,257` blocks) |
| **7.1b** | **Failure / 14th-Refusal Exit & Retry Join:** layer fail or refusal -> log/bitmap record -> `0x1450 -> 0x11cc -> 0x1238` (or `0x136c -> HALT`) | `Signer.image`: `SignHistoryBitmapSteps` (`4–5` ord) + `SignRejectRetry` (`<= 35` ord; 14th refusal HALTs status `4`).<br>`SignerLog.image`: `SignLogRefusal2752.Row.refused` (`9` ord) + `SignLogRun2752` + `SignLogJoin2752.retry_segment'` (`<= 35` ord).<br>`LogCap.Windows`: `SignLogCapExit2752.Back.exit` (`<= 54` ord) + `SignLogCapResume2752.retry_cut` (`<= 37` ord); terminal reject at `0x136c` takes `3` ord (`<= 1,000,000` `finish`). | `0` | `<= 91`<br>*(inside `3,082,492` / `4,000,000` reserve)* | `<= 91` | `<= 8,924,590` | `<= 2,773,897,842` | Charged at failing layer's failure cap in `physRedesign` / `strict2752` |

### 3.3 Exact Row-by-Row Diff: 80-Word Capped Image (`15` Payment Slots) vs 26-Slot Images

1. **Top-level `2^36` whole-run total and per-attempt `LogCap.rowCost` rows — UNCHANGED:**
   - The `67,017,582,400 < 2^36` whole-run ceiling (`139,844,304` blocks, `48,837,822,880` ordinary cycles, `+1,701,894,336` spare) and the four `LogCap` paid-row ceilings (`2,100,738 / 718,329,201` HT2; `2,210,764 / 695,328,043` HT1; `1,866,859 / 671,974,160` HT0; `2,746,229 / 688,266,438` Owner -> `8,924,590` blocks / `2,773,897,842` ordinary / `3,934,094,542` total) **already model the 80-word capped image**.
   - At `0x13c0..0x13dc`, entering `Paying` increments `PAID` (`mem[0x18d8]`) from `j` to `j + 1` before the attempt runs, and `0x1454` loads `x7 = 15` (`00f00393`, `SignLogCapSlots2752.slot_steps`), branching to `0x136c` when `PAID >= 15`. Thus the capped image executes **at most `K = 15` paid attempts** (`0..14` re-entries via `0x11cc`, stopping at `0x136c` on the 15th failed payment) and at `k = 15` runs at most $n_{14} = 2^{25} - 14 \cdot 2^{21} = 2^{22} = 4,194,304$ scans (dominating all $0 \le k \le 14$, since each extra attempt adds `+4,000,000,000` and removes at most $600 \cdot 2^{21} = 1,258,291,200$). Summing the tighter unrounded segment bounds below at `K = 15` gives **`65,550,187,935 < 2^36` (`+3,169,288,801` spare)**. *(By contrast, a hypothetical `K = 16` — 1st attempt + 15 re-entries — would push `LogCap.plan` to `69,759,291,200 > 2^36`, and the 26-slot image exceeds `2^36` at `~125.3B` cycles even with root buckets and `> 600B` cycles without.)*
2. **Sub-row milestones that change when ported from 26-slot `Signer.image` / `SignerLog.image` to the 80-word capped image:**
   - **Row 0.10 (`0x11cc -> 0x1238` first resume):** `28 -> 33` ordinary cycles (`+5` for `0x3bd4` moving-limit helper; already included in §2's `4,408,578,386`).
   - **§3.1 Per-scan (`0x1238`):** `<= 248` ord on `Signer.image` / `<= 425` ord (`555` tot) on 26-slot `SignerLog.image` (`count s <= 25` in `SignLogRun2752.check : k <= 6 * count s + 20`) tightens by **`-66` ordinary cycles** to **`<= 359` ord (`489` tot)** on the capped image (`count s <= 14`), widening per-scan slack vs `470` from `+45` to **`+111` ordinary cycles**.
   - **Rows 2.1, 3.1, 4.1 (`pair_prices`, PR 451 `to_ht2_pair_exact`, `to_ht2_parent`, PR 457 `parent_price`):**
     - `pair_prices` blocks (`570,415 / 917,687 / 570,413`), `to_ht2_pair_exact` blocks (`570,416`), and `to_ht2_parent` blocks (`570,417`) are **unchanged**, while 3-layer `parent_price` / `three_tip_price` increase by `+201,480` blocks (`898,520 -> 1,100,000` HT0 offers) to **`5,576,758 + seeks`** / **`5,576,763 + seeks`**.
     - `pair_prices` ordinary cycles increase by **`+393` ordinary cycles per lower layer** (`+390` at `Init` `0x3be8` clearing the two 512-byte root-child bucket arrays + `+3` at `Scan` `0x3c18` non-root `x4 != x6` pass-through on the 2nd tip; plus `+4` ord at `Append` `0x3c54` on `to_ht2_parent` and `+111` ord vs `Signer.image` on the selecting scan in `to_ht2_pair_exact`, making `to_ht2_pair_exact <= 124,938,389` total cycles on `LogCap` — all already inside `LogCap.rowCost`).
   - **Rows 2.2, 3.2, 4.2, 6.2 (Tree search + root offers):** `Full -> Miss` eliminates second-list hashes; HT0/Owner offers use `1,100,000 / 1,150,000`; 128-bucket root-child chains replace two-list $58 c^2$ quadratic root scans with $2560 \cdot 2c$; and deeper non-root `Scan`/`Append` pass-throughs add `+3` / `+4` ord per call (already inside `LogCap`'s `764 C` linear allowance).
   - **Row 7.1b (`0x1450` retry join):** 14th refusal routes to local miss -> retry instead of `HALT 4`; continuing retry at `0x1450 -> 0x1238` rises by `+2` ord (`35 -> 37` ord), while the 15th failed payment exits to `0x136c` in `3` ord.
   - **All other rows (`0.1–0.9`, `1.1`, `2.3`, `3.3`, `4.3`, `5.1`, `6.1`, `7.1a`, and `physRedesign` moment `<= 65,505.502 < 65,536`):** **0 changes**.

---

## 4. Flagged Seams (Endpoint, Image, State, and Accounting Mismatches)

Auditing the segment endpoints `(im, pc, MachineState, blocks, ordinaryCycles)` across `main` (`b138cadb54`) identifies **seven concrete seams** where adjacent theorems either do not meet or are still missing an interior bridge:

### Seam S1 — Three-Image Split and Uninstalled 80-Word `LogCap` Binary

- **Mismatch:** Almost all concrete execution lemmas (`HT3LaunchVisits2752`, `SignHT3SavedStart`, `LowerLeafBridge`, `SignRoutePairCost`, `SignRingToMenu`, `SignOwnerSeekRoute`, `SignWinningEmit2752`) are proved on `Signer.image` (`7,964` words, `26` slots, HT0 `898,520`, Owner `722,181`). The failure-log and enlarged-offer theorems (`SignLogSaltHistory2752`, `SignLogToHT22752`, `SignLogLeafBuild2752`, `SignLogRefusal2752`, `SignLogJoin2752`) are proved on `SignerLog.image` (`8,006` words, `26` slots, HT0 `1,100,000`, Owner `1,150,000`). Meanwhile, the closing `2^36` cycle theorem (`SignLogCapTermination2752.totals` / `SignLogCapPotential2752.plan_cycles_fit`) requires `LogCap.Windows im` (the 80-word patch with `15` slots at `0x1454`, `jal x3, 0x3bd4` at `0x11d8`, helper `[0x3bd4, 0x3cac)`, and 24 root-bucket call/full words).
- **Direct conflict on `main`:** No concrete `Image` satisfying `LogCap.Windows` exists on `main`. Moreover, `SignLogCapBuilder2752.lean` (`LogCap.built`, `LogCap.report`) and `SignLogCapFailure2752.lean` hardcode `SignerLog.image`, whereas `SignLogCapSlots2752` / `SignLogCapResume2752` / `SignLogCapGuard2752` assume `LogCap.Windows im` — which **fails on `SignerLog.image`** at `0x11d8`, `0x1454`, and `0x3bd4..0x3ca8`.

### Seam S2 — HT3 Walk (`0x5a3c -> 0x1010`) Missing on `main`, `49.49M`-Cycle Weakening, and PC-Only Postcondition in Staged `Low.join`

- **Endpoint gap on `main`:** `HT3LaunchVisits2752.invocation_retained` stops at `HT3.Launch.First` (`0x5a3c`, after 412 leaves + frame install + 1st tip: `380,724` blocks, `89,047,877` total cycles = `39,553,757` ordinary cycles). On the other side, `SignEntry2752.selected` / `SignSaveTop.run` starts at `0x1010` / `0x1018` requiring `SaveTop.Selected` (`Chosen` root record + `BeforeSeed` frame/GP Preservation). No module on `main` bridges `0x5a3c -> 0x1010`.
- **Staged `Low.join` seams to watch when landing:** In the staged `SignLogHT3LowJoin2752.lean` / `SignLogHT3LaunchFixed2752.lean` modules:
  1. `launch_bind` converts `Exact` (`c = 89,047,877` total cycles) into `FixedSegment` by setting `o <= c = 89,047,877` instead of `c - 130 * 380,724 = 39,553,757`, double-charging `49,494,120` hash cycles as ordinary cycles. This still fits `4,408,522,852 <= 4,415,500,000` (`+6,921,614` spare after post-HT3 startup), so it is harmless for `2^36`, but the true ordinary budget used is `49.49M` lower.
  2. `HT3Return.Low.join` ends with `done t := t.pc = 0x1010` (PC equality only). To compose with `SignSaveTop.run` -> `Roots.start_rows` -> `LogCap.Ready 0 0`, the postcondition at `0x1010` must also carry `BeforeSeed` (preserved `x8`, `x2`, `.rodata`), `LogInv []` (`mem[0x58200] = 0`), `PadZero` (zeroed bitmap `[0x1850, 0x18d0)` and `PAID = 0` at `0x18d8`), and, on the `x10 != 0` branch, `SaveTop.Selected` (`Chosen` valid 822-record layout).

### Seam S3 — Post-HT3 Startup (`0x1018 -> 0x1238`) Proved on `Signer.image` Only

- **Mismatch:** `SignHT3SavedStart.Roots.start_rows` (`1` block, `55,524` ordinary cycles) executes `0x1018 -> 0x1238` on `Signer.image`, where `0x11d8` loads `x26 := 2^25` (`lui x26, 0x2000`, `1` cycle). Under `LogCap.Windows im`, `0x11d8` is patched to `jal x3, 0x3bd4`, adding `5` ordinary cycles (`28 -> 33` in `SignLogCapResume2752.resume_steps`). None of `0x1018..0x11cc` is touched by the 80-word patch, so `SaveTop`, `TopTokens`, `Counts`, `Narrow`, and `Seed` port unchanged once abstracted from `Signer.image` to `CodeAt` windows and joined with `resume_steps`.

### Seam S4 — Salt-Loop Ordinary Budget (`120` vs `250` vs `425`), Memory-Backed `PAID`, and 2,755 `Alias29.Cycles`

- **Scan cycle mismatch:** `SignImagePlan2752.scan_fits` proves `<= 120` ordinary cycles per scan on `Signer.image` **only for a bare digest-gate miss** (`<= 107` cycles). A digest hit rejected by the 32-word history bitmap takes up to `248` ordinary cycles (`SignHistoryTrace.Live.tscan`, requiring `withHistory`'s `250` scan budget), and on `SignerLog`/`LogCap` the additional failure-log scan takes up to `425` ordinary cycles (`SignLogSaltHistory2752.history_comparison`, covered by `LogCap.plan`'s `470`).
- **State mismatch (`SignLoop.Registers` vs `Live`):** `SignLoopTermination.lean` models `used` (`PAID`) in a machine register `r.used`, whereas the actual binaries store `PAID` in memory at `0x18d8` and let `mem[0x18d0]` (`SALT_IDX`) lag `x25` across skipped scans until `0x13c4`. `SignLogCapTermination2752.lean` / `SignLogCapPotential2752.lean` fixes this by reading `mem[0x18d8]` directly.
- **`Alias29.Cycles` mismatch:** As noted in §1.4, `Signer.Plan.plan` imports `Alias29Cycles.fixed` (`onceAux = 104,772,528`, `attemptAux = 991,986,495`), which are 2,755 `ms_search` numbers and cannot absorb 2,752's frame-heap HT3 walk or 4-tree paid attempt.

### Seam S5 — Lower-Tree Interior Traversal Gap (`AfterThird -> Stop`), Cycle Erasure in `SignRouteOfferLoop`, and 80-Word Patch Sites

- **Interior gap:** On `main`, forward lower-tree proofs reach the 1st matched pair (`SignRoutePairCost.pair_prices`, PR 451 `to_ht2_pair_exact` at `570,416` blocks / `124,937,885` total cycles), the 1st parent hash (`to_ht2_parent` at `570,417` blocks, PR 457 `parent_price = 5,375,278 + seeks`), and the 3rd tip draw (PR 489 `three_tip_price = 5,375,283 + seeks`). From the other end, `SignRouteBatchLoop.run` starts at the 2nd-pass combine loop (`atPC l 318` assuming `Grid p l d`) and `SignRouteOfferLoop.loop` handles root offer emission. The lazy/indexed search between the 3rd tip and `Stop` (`seek .ht2`, `seek .ht1`, `seek .ht0`, and `LogCap.SearchRun`) is **`MISSING` on `main`**.
- **Cycle erasure:** `SignRouteBatchLoop.run` and `SignRouteOfferLoop.Search` wrap `RingRows.Run` (blocks only), so even where block composition exists on `Signer.image`, ordinary cycles are erased and cannot feed `FixedSegment` (`LogCap.SearchRun`) without a counted `FixedSegment` wrapper.
- **Patch-site invalidation:** Under `LogCap`, 4 words inside each lower tree's search window (`init`, `scan`, `append`, `full`) jump into `[0x3bd4, 0x3cac)`, so `Signer.image` full-routine `CodeAt` lemmas (`storeBlocks` in `SignLoadedLower.lean`) break at those 4 PCs and must be replaced by root-bucket-aware step lemmas (`docs/reduction/LowerTraversalInventory2752.md` §3.3).

### Seam S6 — Owner First-Pass (`Seek.Exit`) to Second-Pass (`Both`) Gap, Missing Ordinary Cycles in Ring / Menu / Owner, and Cached-Menu Cap

- **First-pass to second-pass gap:** `SignOwnerSeekRoute.Search.first_pass_salt` proves the lazy first-pass block bound (`521,018 / 470,298 / 704,826` blocks on `Signer.image`) ending at `Seek.Exit` (any full frame or first-pass hit). On the suffix side, `SignWinningPrefix2752.Both.verified` starts after 3 menus (`to_third_salt = ring + 148`) and takes an **unproved hypothesis `middle : Run q u start work`** to reach the right-child full handler `Both` (`SignOwnerPrefixOutput.Passage`). Furthermore, `SignerLog`/`LogCap` increases Owner offers from `722,181` (child `9,667`) to `1,150,000` (child `12,250`) and replaces the two-list root combine with 128 root-child hash buckets.
- **Missing ordinary-cycle bounds in Lean:** Four owner-phase segments have block proofs on `main` via `RingRows.Run` / `MenuMiss.Path` with **no ordinary-cycle bound in Lean**:
  1. FTS ring rows `45..2` (`0x6a8c -> 0x6cf8`, `SignStoreRingRows.RingRows.run`; `LogCap` budgets `45,051,910` ord covering `41,651,073`).
  2. Owner menu evaluation (`0x6da8`, `OwnerMenu2752.run`; `LogCap` budgets `2,630` ord/tip -> `35,515,520` ord).
  3. Owner tree traversal (`Search.first_pass` + `Passage`; `LogCap` budgets `607,699,008` ord incl. offers and `4,000,000` reserve).
- **Half-menu cache cap vs cold cap:** The block-moment sheets (`strict2752.ws[8]`, `strict2752.ws[15]`, and `physRedesign.own = 1,250,000`) use the half-menu-cached worst-case menu cap **`82,234` blocks** (`<= 13,504` tips with shared left/right 24-block halves cached in `0x6da8`), whereas `SignOwnerSeekBudget.allowance` charges a cold `49` blocks to every tip (`<= 13,504 * 49 = 661,696` blocks, which suffices for deterministic `LogCap` `8,924,590 <= 9,000,000`, while `physRedesign` needs the cached-menu bound `<= 82,234` to stay inside `own = 1,250,000` above `ws[1..3]`).

### Seam S7 — `LogCap` HT2 Entry Offset (`0x13c0` vs `treePC .ht2`) and `StrictRoom` vs `strict2752` / `physRedesign` Block Seam

- **`0x13c0` vs `treePC .ht2` (`0x1b54`):** In `SignLogCapTermination2752`, `Attempt` starts at `Pay` (`0x13c0`), whereas `SignLogCapBuilder2752.report` starts at `treePC .ht2`. `SignLogToHT22752.Live'.to_ht2` already bridges `0x13c0 -> treePC .ht2` in `0` blocks and `<= 6,058` ordinary cycles on `SignerLog.image`, and `SignLogCapBuilder2752.accounting` withholds **`3,082,492` ordinary cycles per lower layer** (`6,058` opening + `<= 6,850..7,388` `Report.path` handoff + `<= 91` failure/retry easily fit with `> 3,068,000` cycles to spare per layer), but `to_ht2`, `Report.path`, and `Back.exit` have not yet been composed with `LogCap.report` in Lean.
- **`StrictRoom` shortfall vs `strict2752` / `physRedesign`:** `OwnerIssuePrice.StrictRoom` (`n <= 2,949,350` in `strict_iff`, or `<= 3,021,005 / 3,013,949` in `first_iff / later_iff`) leaves `k <= 575,760..591,264` (or `647,414..662,918`) after lower + owner tree/menu charges (`2,358,086..2,373,590`), which is **`188,880..231,534` blocks short** (`117,226..166,935` under `first_iff / later_iff`) of `1 + RingRows.price` (`780,144..807,294`). Consequently, the closing 2,752 block-moment proof must route through **`Uniform2752PhysRedesign.physRedesign`** (or `strict2752`), not `OwnerIssuePrice.StrictRoom`. On the machine side of `strict2752` / `physRedesign`, `FSReserve = 96` (`extra <= 96` non-ring FS/control reserve in `ws[1..3]`, with `physRedesign`'s `+30.498` moment margin supporting up to `+435` extra blocks) still needs its machine-to-sheet discharge theorem.

---

## 5. Summary of Remaining `MISSING` Pieces to Close Full Sign on `main`

To connect `initialState` (`0x1000`) to both `CYCLE_LIMIT = 2^36` (`LogCap.plan`) and `BUDGET_SIGN = 3,744,996` (`physRedesign`):

1. **Define the concrete 80-word `LogCap` image** on `main` and instantiate `LogCap.Windows` (closing Seam S1 & Seam S3).
2. **Land HT3 walk -> `0x1010` (`Low.join`)** with full `SaveTop.Selected` + `BeforeSeed` + `LogInv []` + `PadZero` postconditions at `0x1010` (closing Seam S2 within `609,052 <= 650,000` blocks and `4,408,578,386 <= 4,415,500,000` ordinary cycles).
3. **Prove `LogCap.SearchRun` (`FixedSegment`) for `HT2`, `HT1`, `HT0`** across the 128-bucket root-child hash chains and compose with `Live'.to_ht2`, `Report.path`, and `Back.exit` inside the `3,082,492` per-layer ordinary reserve (closing Seam S5 & Seam S7a within `6,178,361` blocks / `2,085,631,404` ordinary cycles across the 3 lower rows).
4. **Add ordinary-cycle accounting (`FixedSegment`) to `RingRows` (`<= 45,051,910` ord), `OwnerMenu2752` (`<= 35,515,520` ord), and 128-bucket `Owner` search (`<= 607,699,008` ord)**, plus the half-menu-cached `<= 82,234` owner-menu block bound for `physRedesign.own` (closing Seam S6 within `8,924,590 <= 9,000,000` blocks and `2,773,897,842 <= 2,830,000,000` ordinary cycles per paid attempt).
5. **Connect machine block traces to `Uniform2752PhysRedesign.physRedesign`** (including `extra <= FSReserve = 96`), rather than `OwnerIssuePrice.StrictRoom` (closing Seam S7b).

---

## 6. Reproduction

```sh
python3 -I -B docs/reduction/scripts/SignBudgetRollup2752.py
```
