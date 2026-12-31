# Vacuity Audit 14 (`2,752` Submission): `SignerLog` Lower-Path Stack and H1 `Donor` Fix

This note audits two targets at the `2,752`-byte parameter point (`K = 5713`,
`T = 75723`):

1. **Part I (`SignerLog` lower-path stack at `fa5ecac48a494f37f3ba281018318365760c6ee3`):**
   `SignLogLowerFrame2752`, `SignLogPathWindow2752`, `SignLogPath2752`,
   `SignLogPathPrefix2752`, `SignLogPathCut2752`, `SignLogPathReport2752`,
   `SignLogUntilPrefix2752`, `SignLogPathCalls2752` (`TracePrefix`),
   `SignLogLeafPrefix2752`, `SignLogLeafOpen2752`, `SignLogLinear2752`,
   `SignLogPorts2752`, `SignLogRevealWindow2752`, `SignLogReveal2752`,
   `SignLogHigh2752`, `SignLogBootHigh2752`, `SignLogRequest2752`, and
   `SignLogPayHigh2752`, checked against `SignerLog.image`
   (`src/SignLogCode2752.lean`).
2. **Part II (H1 `Donor` fix at `d155c77a64269207af371467f5bc796e426e8ba2`):**
   `Uniform2752LargeSweepProcess`, `Uniform2752LargeSweepFrame`,
   `Uniform2752LargeSweepChain`, and `Uniform2752LargeSweepFresh`, checked
   against `docs/reduction/VacuityAudit11_2752.md` §§3.1–3.4.

---

## Executive summary

### Part I (`SignerLog` lower-path stack, `fa5ecac48a494f37f3ba281018318365760c6ee3`)

* **Banned-token check:** Zero banned tokens (`sorry`, `admit`, `axiom`,
  `native_decide`, `bv_decide`, `implemented_by`, `extern`, `unsafe`, `elab`,
  `macro`, `syntax`, `initialize`, `#eval`) across all `118` added or modified
  `src/` modules on `fa5ecac48a494f37f3ba281018318365760c6ee3`; kernel
  checking uses `decide +kernel` only.
* **Concrete lower-path transport (`LowerFrame`, `PathWindow`, `RevealWindow`,
  `UntilPrefix`, `PathCalls`, `Ports`, `PathCut`, `PathReport`) — SOUND:**
  * `LowerFrame` (`src/SignLogLowerFrame2752.lean:13–84`) bundles
    `Attached.Route.Frame SavedPath.region s t` with `Refusal.LogFrame s t`
    (the `27` failure-log words `0x58200 + 8 * i`, `i ≤ 26`, spanning
    `0x58200..0x582d0 ⊂ [0x6210, 0x80000)`), proves equivalence with
    `Attached.Route.Frame retryExtra`, and cleanly composes across leaf
    construction (`leaf`), path extraction/reveal/advance (`handoff`), and
    failure writeback (`retry`, `failure`).
  * `PathWindow.validated` (`src/SignLogPathWindow2752.lean:33`) and
    `reveal_valid` (`src/SignLogReveal2752.lean:17`) verify by `decide +kernel`
    that all `4` path-extraction PC windows
    `[(0x151c,18),(0x1c9c,51),(0x1e24,58),(0x1f88,51)]` and all `9`
    reveal/advance PC windows
    `[(0x1d68,42),(0x1f0c,26),(0x2054,23),(0x3748,4),(0x3e08,33),(0x41ec,4),(0x491c,34),(0x69cc,99),(0x6b6c,39)]`
    contain zero instruction differences between `Signer.image` and
    `SignerLog.image` and are closed under intra-window control flow (tracking
    masked `x1` returns out of the `0x151c` divider). At `resultPC l`,
    `selected_both` (`src/SignLogPath2752.lean:31–44`) checks the `4`-word
    status-`1` dispatch directly on `SignerLog.image`, avoiding the modified HT0
    miss branch at `0x1f84`.
  * `open_ports` (`src/SignLogPorts2752.lean:96–113`) chains
    `LowerFrames.entry` (`4` steps), `Leaf.build_prefix` (`j ≤ leafSteps l`,
    `qs.length = LowerLeaf.All.blocks l`), and `ports_prefix` (`10` steps
    storing `portOffers l ∈ {1328199, 1090041, 1100000}` into the low `32` bits
    of `0xb2010`, including the negative `12`-bit RV64 immediate `0x8e040413`
    `= -1824` at HT0: `0x10d000 - 1824 = 1,100,000`) under both `Issue.Prefix`
    and `Issue.TracePrefix`.
* **Three open gaps / defects in Part I:**
  1. **Missing lower Wagner-tree coroutine producer (`LowerFrames.start l → resultPC l`)
     and normalized `.ht1`/`.ht0` entry adapter (open producer gap, non-vacuous):**
     `open_ports` stops at `u.pc = LowerFrames.start l`, while `report_cut`
     (`src/SignLogPathCut2752.lean:87`) and `LowerFrame.failure`
     (`src/SignLogLowerFrame2752.lean:77`) consume
     `Attached.Route.Report retryExtra p l s t` at `t.pc = resultPC l` together
     with `Issue.Prefix` and `Issue.TracePrefix` across the intervening Wagner
     coroutine run on `SignerLog.image` (where `_offer`'s `x10 = 4` branch now
     returns `0` instead of `4` and HT0 limits are `1,100,000 / 11,800 / 2,540`).
     In addition, `clean_tree` (`src/SignLogPathCalls2752.lean:97`) and
     `pass_of_path` (`src/SignLogPassAgreement2752.lean:45`) require
     `TracePrefix` on the normalized stage runs `run v l target p` starting at
     `start v p target l` (`src/SignLogSegments2752.lean:72–76`), which for
     `.ht1`/`.ht0` enters at `afterReveal` (`5–6` steps before `treePC l`) and
     for `.ht2` enters at `0x1b48` (before `ht3_run`). *(Follow-on commits
     `5991fb8937044ade29c18f8f5a58a9fc4858246e` (`SignLogOfferResult2752`) and
     `6459173d6591904c6c08bd1fede503246f3b3d92` (`SignLogHeadClear2752`) on the
     same branch subsequently proved the `_offer` search loop from
     `LowerFrames.start l` to `resultPC l`, reducing the coroutine producer gap
     to `Seek h p l v` plus the `.ht1`/`.ht0` normalized entry adapter.)*
  2. **`scanMemoryPlus` vs `scanMemory` binder split across retry and
     `PaidChecks` (`src/SignLogHigh2752.lean:12`,
     `src/SignLogPayHigh2752.lean:26–37`,
     `src/SignLogResumePath2752.lean:28`,
     `src/SignLogCountedProgress2752.lean:18`) — SATISFIABLE BINDER GAP
     (subsequently closed in `3b0f48ddc3` / `92d0b9a43d`):**
     `SignLogHigh2752.scanMemoryPlus` adds `Stores.Menu.High`
     (`0xff6000 ≤ x.val.toNat`) so `SignLogRequest2752.request_run` can build
     `Attached.Route.Request`, and `SignLogBootHigh2752.counted_plus` proves
     initial boot into `Live' … (scanMemoryPlus …)`. However:
     * On a failed visit (`paidResult … = Sum.inl stage`) inside
       `SignLogPayHigh2752.RequestPaths`, `progress … (scanMemoryPlus …)`
       requires re-establishing `Live' … (scanMemoryPlus …)` at the resumed scan
       state, whereas `HT2Entry.resume_path` and `Live'.resume_saved` only prove
       `Live'` for `scanMemory` (`withMemory entry h (SavedPath.projection tree)`).
     * `PaidChecks` (`src/SignLogCountedProgress2752.lean:18`) and `AtEntry`
       (`src/SignLogEntryAgreement2752.lean:21`) still use `scanMemory`, so
       `PaidChecks` cannot invoke `SignLogRequest2752.request_run`.
     Both sides are **satisfiable** in ~15 lines via `SignLogHigh2752.add_high`,
     because `RetryWord` (`src/SignHistoryRetry.lean:27`) already includes
     `0xff6000 ≤ a.toNat`, so `RetryFrame`, `Refusal.write`
     (`0x58000..0x61000`), and `resumed_mem` all preserve `0xff6000 ≤ a.toNat`.
     *(Follow-on commits `3b0f48ddc3de7a11bee84e879e59d168c838b9fc`
     (`SignLogResumeHigh2752`) and `92d0b9a43d64fff6cac5dafa57e4a699e7850aaa`
     (`SignLogHighProgress2752`) on the same branch closed this binder split.)*
  3. **Blocking unsatisfiability of `SignLogPayHigh2752.actual_of_requests`
     (`src/SignLogPayHigh2752.lean:51–57`) on `SignerLog.image` — UNSATISFIABLE
     (superseded by the `80`-word ramp remedy in `docs/reduction/VacuityAudit13_2752.md`):**
     `actual_of_requests` takes `(room : Room a b)`
     (`65122575 + a + 2^25 * 419 + 26 * (6222 + b) < 2^36`, forcing
     `b ≤ 2,131,990,762`) jointly with `∀ h p, … RequestPaths … b` and concludes
     `ActualCover sk m`. As measured on `SignerLog.image` in
     `docs/reduction/VacuityAudit10_2752.md` (`9f249f7657`), a single `4`-stage
     paid visit (`0x1b48 → 0x1450`) executes `5,122,869,026` steps and
     `6,123,338,150` cycles (`> 2,131,990,762`), so `room` and `work` are
     **jointly unsatisfiable** and `ActualCover sk m` is **false**. By contrast,
     the lower-path modules themselves (`LowerFrame`, `PathCut`, `PathReport`,
     `Ports`, `PassAgreement.pass_of_path`, `SignLogRequest2752.request_run`)
     have **no** dependency on `26` slots or `Room a b` (`pass_of_path` only
     requires `b ≤ CYCLE_LIMIT = 2^36`, which holds with `> 13×` margin per
     visit and accommodates up to `8` full `4`-stage paid visits within `2^36`
     cycles).

### Part II (H1 `Donor` fix, `d155c77a64269207af371467f5bc796e426e8ba2`)

* **Banned-token & binder check:** Zero banned tokens across all `4` modified
  files (`Uniform2752LargeSweepProcess.lean`, `Uniform2752LargeSweepFrame.lean`,
  `Uniform2752LargeSweepChain.lean`, `Uniform2752LargeSweepFresh.lean`). Note
  one `1`-line missing implicit binder `{n : ℕ}` on `lagProcess` under
  `set_option autoImplicit false` at `d155c77a64`
  (`src/Uniform2752LargeSweepProcess.lean:175`), already fixed in follow-on
  commit `3fc79f9a0257903f160cfa7c4f45dfd89a3e53ca`
  (`17ac37749bd89973302c0baa87274c2c89db04b4`).
* **Audit 11 §§3.1–3.2 blocking defects — BOTH RESOLVED CLEANLY:**
  * **§3.1 (`lagVisit` / `lagProcess`):** `sourceLeg` is deleted; `lagVisit.cost`
    retains `(d x).mass` for every previously visited `x ∈ A ∪ R`
    (`terminal_mass`), eliminating the `cost = 0` revisit collapse after visits
    to `R`. `lagVisit.basic s l := budget l + terminalPay R d (s.val l)` and
    `lagVisit.base := (∑ l, budget l) + ∑ x ∈ R, (d x).delta` (via
    `terminal_total` using `s.property` label distinctness) pay lag-`9..10`
    arrival-exits out of `R` while keeping `b y` independent of `A` (matching
    `event_price`). Exhaustive enumeration across all `2^{11} = 2,048`
    eleven-bit target suffixes modulo `2049` confirms `(d x y).delta = 0` for
    every retained complete-root marker `x ∈ R` (`t ∈ 36..43`, with `t = 43`
    retaining only the far endpoint `1 - b_{43}`) and every noncenter guard
    witness `x ∈ R` at turn `44` toward every retained `y ∈ A ∪ R`.
  * **§3.2 (`SlotKind` / `frame_order`):** `SlotKind` (`early (t : Fin 36) → 2*t + 1`,
    `arrival s → 2*(s - 9)`, `late s → 72 + s`) separates active early sources
    from `.late` guard/complete-root contacts; `lagProcess` restricts `E x y`
    to `(kind x).source ∧ (d x y).reachable`; `frame_order` proves
    `(kind x).source ∧ (d x y).reachable → (kind x).index < (kind y).index`,
    matching `covered_of_order`'s `direction` binder verbatim.
* **Audit 11 §§3.3–3.4 status and one non-blocking producer helper check:**
  * **§3.3 (`Markers` / `outside`):** Unchanged in `d155c77a64` and already
    satisfiable via zero-weight `a x = 0` padding on omitted endpoints, with the
    explicit boundary requirement from §3.1 above that `R` at `t = 43` **must**
    exclude the omitted near endpoint `X(43, 0, b_{43})` (including it in `R`
    would create a lag-`1` edge from `w_{44} ± 513` at turn `44` with
    `(d x y).delta = 1023 / 2048`).
  * **§3.4 (`tapeHorizon`, `witnessed_labels`, `first_witness`):** `witnessed`
    now records `t ≤ D`, `first_witness` threads `ud : u ≤ D`, and
    `witnessed_labels` uses `D := tapeHorizon (tested f l) ∈ {44, 45}` on a
    shared carrier `Y` and measure `μ : L → Y → ℚ`. Both premises are **jointly
    satisfiable** on `Y = Fin width × Bits 45` with
    `μ l y = 1 / ((width - 1) * 2^{45})` after integrating `Column` conditional
    on `(Core_l, Vector11_l)_{l ∈ L}`, **noting** that `tape_initial`
    (`src/Uniform2752LargeSweepTape.lean:119`) requires `unique` on `< D` bits
    (which holds at `D = 45` on `Bits 45` but fails `2`-to-`1` at `D = 44`), so
    supplying `old : TapeCap (p l) (μ l) owner S 44 0 (1 / (width - 1))` to
    `first_witness` at `tested f l = true` needs a `5`-line `2`-element fiber
    companion alongside `tape_initial`.

---

## Part I — `SignerLog` lower-path stack (`fa5ecac48a494f37f3ba281018318365760c6ee3`)

### 1.1 Master hypothesis and interface inventory

| Module (`fa5ecac48`) | Main declaration(s) | Key hypotheses / inputs | Status on `SignerLog.image` |
|---|---|---|---|
| `src/SignLogLowerFrame2752.lean` | `LowerFrame` (`L13`), `leaf` (`L45`), `full` / `of_full` (`L53, L62`), `handoff` (`L71`), `retry` (`L74`), `failure` (`L77`) | `Leaf.Built l h s t`, `Handoff l r k p s t`, or `Prefix image h (stop l) s t j` with `t.pc = missPC l`, `t.getReg .x2 = 0x18d0`, `j + 45 ≤ b` | **Proved & sound.** `[0x58200..0x582d0]` (`27` failure-log words) and `SavedPath.region` lie inside `LowerLeaf.All.Protected` (`[0x6210, 0x80000)`) and outside `Handoff` writes. |
| `src/SignLogPathWindow2752.lean` & `src/SignLogPath2752.lean` | `validated` (`L33`), `transport` (`L88`), `selected_both` (`L40`), `path_run` (`L50`) | `Inputs l r k p s`, `s.pc = resultPC l`, `s.getReg .x10 = 1` | **Proved & sound.** `decide +kernel` checks all `4` path windows (`178` words total) match `Signer.image` and stay closed; `selected_both` checks `4` words at `resultPC l` directly on `SignerLog.image`. |
| `src/SignLogRevealWindow2752.lean` & `src/SignLogReveal2752.lean` | `reveal_valid` (`L17`), `reveal_advance` (`L21`) | `Inputs l r k p s`, `Lower.Output (lower l) r k p s t` | **Proved & sound.** `decide +kernel` checks all `9` reveal/advance windows (`304` words total) match `Signer.image` and stay closed. |
| `src/SignLogUntilPrefix2752.lean` & `src/SignLogPathCalls2752.lean` | `Issue.Prefix` (`L19`), `Issue.TracePrefix` (`L22`), `through_result` (`L90`), `clean_tree` (`L97`) | Step/call prefixes to `stop l`, `n ≤ CYCLE_LIMIT`, query subset `∀ q ∈ qs', q ∈ qs` and `Clean h addr` on `qs` | **Proved & sound.** Note two distinct trace-prefix definitions exist in `src/` (see §1.2 below); `Issue.TracePrefix` matches `clean_tree` and `open_ports`. |
| `src/SignLogLeafPrefix2752.lean`, `src/SignLogLeafOpen2752.lean`, `src/SignLogLinear2752.lean`, `src/SignLogPorts2752.lean` | `Leaf.build_prefix` (`L68`), `ports_prefix` (`L74`), `open_ports` (`L96`) | `req : Attached.Route.Request retryExtra old decoded p n b l s` | **Proved & sound.** Bridges `treePC l → LowerFrames.start l` in `j + 14` steps (`j ≤ leafSteps l`, `qs.length = LowerLeaf.All.blocks l`), producing `Ports l t u` (`portOffers l` in low `32` bits of `0xb2010`) + `LowerFrame s u`. |
| `src/SignLogPathCut2752.lean` & `src/SignLogPathReport2752.lean` | `cut` (`L26`), `suffix` (`L60`), `report_cut` (`L87`), `report` (`L32`) | `req : Request retryExtra … l s`, `back : Report retryExtra p l s t`, `hit : t.getReg .x10 = 1` | **Proved & sound conditional on `back`.** Splits `resultPC l → successPC l` (`TreePath`, `j ≤ 684 * depth + 682`) and `successPC l → nextStop l` (`revealSteps l + advanceCost l`), yielding `Following retryExtra` + `LowerFrame`. **No producer yet for `back` on `SignerLog.image`** (§1.3). |
| `src/SignLogHigh2752.lean` & `src/SignLogBootHigh2752.lean` | `scanMemoryPlus` (`L12`), `loaded_high` (`L18`), `add_high` (`L22`), `counted_plus` (`L25`) | `Counted z mark s`, `BeforeSeed z z`, `s.getMem LOG = 0`, `SavedPath.Data tree s` | **Proved & sound for initial boot.** Adds `0xff6000 ≤ x.val.toNat` preservation (`Stores.Menu.High`) at scan entry (`3,647` steps from `Counted`). **Missing retry producer** (§1.4). |
| `src/SignLogRequest2752.lean` | `initial_request` (`L53`), `request_run` (`L81`) | `Live' entry h mark (scanMemoryPlus entry h tree) (n+1) (k+1) st s`, `init : entry = initialState images2752 .sign input`, `sel`, `Paying` | **Proved & sound.** Transports `310`-step / `424`-cycle decoder (`0x13c0 → 0x1b48`) and `ht3_run` (`≤ 5,523` steps, total `≤ 5,833` steps / `6,058` cycles) to `HT2Entry` + `Request retryExtra … .ht2 w`. |
| `src/SignLogPayHigh2752.lean` | `RequestPaths` (`L26`), `RequestPaths.paid` (`L39`), `actual_of_requests` (`L51`) | `room : Room a b` and `work : ∀ h p, … TopReturn … a ∧ … ∧ RequestPaths … b` | **`RequestPaths.paid` sound (modulo retry gap §1.4); `actual_of_requests` UNSATISFIABLE** on `SignerLog.image` because `Room a b` (`b ≤ 2,131,990,762`) contradicts `5,122,869,026` measured steps per `4`-stage visit (§1.5). |

### 1.2 Two distinct `TracePrefix` definitions (binder compatibility check)

The repository defines two unrelated trace-prefix predicates on `SignerLog.image`:

1. `Alias29.U2752.SignerLog.Scan.TargetStages.Issue.TracePrefix`
   (`src/SignLogPathCalls2752.lean:22–24`):
   ```lean
   def TracePrefix (h : Hash) (cut : MachineState → Prop)
       (s t : MachineState) (n : ℕ) (qs : List Query) : Prop :=
     ∀ k, calls h (selfRunUntil image cut (k + n) s) = qs ++ calls h (selfRunUntil image cut k t)
   ```
   paired with `Issue.Prefix` (`src/SignLogUntilPrefix2752.lean:19–22`).
2. `Alias29.U2752.SignLoop.Counter.TPrefix`
   (`src/Uniform2752TracePrefix.lean:13–24`, imported by
   `src/SignLogLeafBuild2752.lean`): an inductive relation tracking
   `(post, tr, blocks, ordinaryCycles)` for compression-block accounting.

Inside `fa5ecac48`, `SignLogLeafPrefix2752`, `SignLogLeafOpen2752`,
`SignLogLinear2752`, and `SignLogPorts2752` (`open_ports`) convert `Leaf.Built`
into `Issue.Prefix` and `Issue.TracePrefix`, matching the exact binders of
`Issue.through_result` (`src/SignLogPathCalls2752.lean:90`) and
`Issue.clean_tree` (`src/SignLogPathCalls2752.lean:97`). There is no type mismatch
between those modules, provided the upcoming lower-tree coroutine proof also
emits `Issue.Prefix` and `Issue.TracePrefix` (not only `Counter.TPrefix`).

### 1.3 Open producer gap between `open_ports` and `report_cut` / `LowerFrame.failure`

1. **Physical Wagner coroutine body (`LowerFrames.start l → resultPC l`):**
   * `open_ports` (`src/SignLogPorts2752.lean:96`) leaves the machine at
     `u.pc = LowerFrames.start l` with `Ports l t u` (`0xb2010` low `32` bits set
     to `1,328,199` at `.ht2`, `1,090,041` at `.ht1`, `1,100,000` at `.ht0`;
     `x9 = count l`; `x18 = 0x97900`; `x19 = 0x2080`; `x20 = 0`; `x22 = 0x6210`;
     `x23 = 0x2200`) and `LowerFrame s u`.
   * The consumer on hit is `report_cut` / `report`
     (`src/SignLogPathCut2752.lean:87`, `src/SignLogPathReport2752.lean:32`),
     which requires `back : Attached.Route.Report retryExtra p l s v` at
     `v.pc = resultPC l` with `v.getReg .x10 = 1`, plus `Issue.Prefix` and
     `Issue.TracePrefix` from `u` to `v` so `Prefix.trans` joins `open_ports`
     with `(report_cut …).1` (`TreePath h l s w (j_open + j_tree + j_cut)`).
   * The consumer on miss is `LowerFrame.failure`
     (`src/SignLogLowerFrame2752.lean:77`), which requires `Issue.Prefix` from
     `s` to `f` with `f.pc = missPC l` (`0x142c` at `.ht2`, `0x143c` at `.ht1`,
     `0x8cd8` at `.ht0` via the modified branch at `0x1f84`), `f.getReg .x2 = 0x18d0`,
     and `LowerFrame s f`. Note that on `SignerLog.image`, `_offer` no longer
     returns `x10 = 4` (an offer-cap exhaustion returns `x10 = 0` and takes the
     same miss exit `missPC l`), so `Report.tag`'s disjunction
     `x10 = 1 ∨ x10 = 0 ∨ x10 = 4` remains true with only `1` and `0` realized.
2. **Normalized stage entry in `(program v)` (`src/SignLogSegments2752.lean:68–76`):**
   `clean_tree` and `pass_of_path` quantify over `run v l target (f i)` starting
   from `start v p target l`:
   * For `l = .ht1` and `l = .ht0`, `start v p target l` calls
     `install (decode (pay v 0 … p)) target (cursor p l) (afterReveal prev)`,
     which starts at `pc = afterReveal .ht2` (`6` steps before `treePC .ht1`) or
     `pc = afterReveal .ht1` (`5` steps before `treePC .ht0`), **not** at
     `treePC l`. Because `decode (pay v 0 … p)` establishes `x2 = 0x18d0`,
     `4320` (packed `Place` coordinates), `4376` (`(height p).value`),
     `Stores.Menu.Parameters`, and `PathData.Table`, and `install` writes
     `0x18f0 = target`, `0x18f8 = 0`, `0x1908 = HT3.dst (cursor p l)` without
     disturbing those regions, transporting `Attached.advance` across
     `reveal_valid` (`5–6` steps, `0` hash calls) will yield
     `Attached.Route.Request` at `treePC l` so `open_ports` can be reused on
     normalized `.ht1`/`.ht0` runs; that short adapter theorem is not yet present
     on `fa5ecac48`.
   * For `l = .ht2`, `start v p 0 .ht2 = decode (pay v 0 … p)` enters at
     `0x1b48` and executes `ht3_run` (`≤ 5,523` steps, `0` hash calls since the
     HT3 internal nodes are already cached in `v`!) before reaching `treePC .ht2`.

### 1.4 Defect I-A: `scanMemoryPlus` vs `scanMemory` split on retry and `PaidChecks`

`SignLogRequest2752.initial_request` (`src/SignLogRequest2752.lean:53–68`) needs
`Stores.Menu.High (initialState images2752 .sign input) s`
(`∀ x, 0xff6000 ≤ x.toNat → s.getMem x = entry.getMem x`) to discharge
`Stores.Menu.Parameters.of_loaded` and `Stores.Menu.Degrees.from_loaded`. To
supply it, `src/SignLogHigh2752.lean:12–14` defines:
```lean
def scanMemoryPlus (entry : MachineState) (h : Hash) (tree : MachineState) : Invariant :=
  withMemory entry h fun m => SavedPath.projection tree m ∧
    ∀ x : {a : Word // Outside a}, 0xff6000 ≤ x.val.toNat → m x = entry.getMem x.val
```
and `SignLogBootHigh2752.counted_plus` (`src/SignLogBootHigh2752.lean:25–62`)
establishes `Live' z h mark (scanMemoryPlus z h tree) (2^25) 26 initialTape v`
after boot. Two downstream disconnects remain on `fa5ecac48`:

1. **Missing retry preservation for `scanMemoryPlus` inside `RequestPaths`
   (`src/SignLogPayHigh2752.lean:26–37`):**
   When `paidResult entry h v n p = Sum.inl stage` (any HT2, HT1, HT0, or owner
   refusal), `progress entry h mark (scanMemoryPlus entry h tree) n k st.1 p w b (.inl stage)`
   requires an `ExitLink` from `w` to a resumed scan state `r` satisfying
   `Live' entry h mark (scanMemoryPlus entry h tree) n k (st.1.update p stage, …) r`.
   However, `HT2Entry.resume_path` (`src/SignLogResumePath2752.lean:28–39`) and
   `Live'.resume_saved` (`src/SignLogResumeSaved2752.lean:26–43`) are proved only
   for `scanMemory` (`withMemory entry h (SavedPath.projection tree)`), without
   the `0xff6000 ≤ x.val.toNat` conjunct.
2. **Mismatch with `PaidChecks` / `AtEntry`
   (`src/SignLogCountedProgress2752.lean:18–31`,
   `src/SignLogEntryAgreement2752.lean:21`):**
   `PaidChecks` and `AtEntry` still assume
   `Live' entry h mark (scanMemory entry h tree) …`, which is strictly weaker
   than `scanMemoryPlus` and therefore cannot call `SignLogRequest2752.request_run`.

* **Satisfiability & minimal fix:** **100% satisfiable.** `RetryWord`
  (`src/SignHistoryRetry.lean:27–32`) already contains `0xff6000 ≤ a.toNat` as
  its final disjunct. Therefore:
  * `HT2Entry` preserves `0xff6000 ≤ x.toNat` from `s` to `w` (`hit.keep` +
    `retry_top out`),
  * `RetryFrame w f` (`src/SignLogResumeFrame2752.lean:45`) preserves every
    `RetryWord` from `w` to the refusal state `f`,
  * `Refusal.write` (`0x58000..0x61000`, `src/SignLogResumeWrite2752.lean`) and
    `resumed_mem` preserve every word at `0xff6000 ≤ x.toNat`.
  Applying `SignLogHigh2752.add_high` to `HT2Entry.resume_path` (or folding
  `0xff6000 ≤ x.val.toNat` directly into `scanMemory`) closes both the retry
  step of `RequestPaths` and the `PaidChecks` binder in ~15 lines.
* **Note on `images2752` vs `legacy2752` (`src/SignLogRequest2752.lean:55`):**
  `initial_request` takes `init : entry = initialState images2752 .sign input`.
  Because `SignerLog.image` and `Signer.image` have identical
  `dataBase = 0xff6000` and `data = Signer.payload`,
  `initialState sub .sign input = initialState images2752 .sign input` (and,
  under the `legacy2752` split `99793591a0`,
  `initialState images2752 .sign input = initialState legacy2752 .sign input`)
  holds definitionally by `rfl`. Note, however, that when `images2752` is
  rebound to `SignerLog.image`, `src/SignMenuRun2752.lean:403` and
  `src/SignPathTriples.lean:27–29` reference `Signer.layout_ok` /
  `Signer.size_lt_limit` / `Signer.base_eq` against `images2752.image .sign`, so
  either those three loader lines use `SignerLog`'s size/base lemmas or bind to
  `legacy2752` (converting `initialState` by `rfl` in `SignLogRequest2752`).

### 1.5 Defect I-B: Blocking unsatisfiability of `SignLogPayHigh2752.actual_of_requests` (`Room a b`)

In `src/SignLogPayHigh2752.lean:51–57`:
```lean
theorem actual_of_requests (room : Room a b)
    (work : ∀ (h : Hash) (p : Node × Node), evalWithAnswerFn h (root scanFull sk) = some p →
      TopReturn sk m h (Signer.TopTokens.mark p) a ∧
      (∀ q ∈ calls h (startup sk m), common q) ∧
      RequestPaths (tailEntry sk m) h (Signer.TopTokens.mark p) (topRun sk m h).1
        (evalWithAnswerFn h (startup sk m)) b) :
    ActualCover sk m
```
* **Joint unsatisfiability on `SignerLog.image`:**
  `Room a b` (`src/SignLogIssueFuel2752.lean:24`) requires
  `65122575 + a + 2^25 * 419 + 26 * (6222 + b) < CYCLE_LIMIT = 2^36`, so
  `b ≤ 2,131,990,762` steps (`a ≥ 0`). Meanwhile, `work` quantifies over **all**
  oracles `h : Hash` with `root scanFull sk = some p`. On any oracle `h` whose
  first selected digest reaches the owner search and refuses (`14` owner
  sub-attempts on `SignerLog.image`, `docs/reduction/VacuityAudit10_2752.md` §3),
  one `4`-stage paid visit from `0x1b48` back to `0x1450` executes
  **`5,122,869,026` instructions** (`6,123,338,150` cycles), exceeding
  `2,131,990,762` by `2.40×`; and on any oracle `h` with `12..25` such paid
  visits, `SignerLog.image` halts out of cycles at `CYCLE_LIMIT = 2^{36}` with
  `output = none` and `gaveUp = false`, falsifying `ActualCover sk m`. The same
  obstruction applies to `CountChecks` (`src/SignLogCountedProgress2752.lean:33–39`),
  which also bundles `Room a b` to prove `ActualCover sk m`.
* **Reusability of the lower-path stack under visit truncation (`K_trunc ≤ 8`):**
  None of `SignLogLowerFrame2752`, `SignLogPathWindow2752`, `SignLogPath2752`,
  `SignLogPathCut2752`, `SignLogPathReport2752`, `SignLogUntilPrefix2752`,
  `SignLogPathCalls2752`, `SignLogPorts2752`, `SignLogPassAgreement2752`, or
  `SignLogRequest2752` depends on `26` slots or `Room a b`. Specifically,
  `PassAgreement.pass_of_path` (`src/SignLogPassAgreement2752.lean:45`) requires
  only `b ≤ CYCLE_LIMIT = 68,719,476,736`, which holds with `> 13×` margin for a
  single `4`-stage visit (`b ≈ 5.13 × 10^9`), and replacing `26` slots in
  `WillIssue` / `Room` by a truncated budget `K_trunc ≤ 8` paid visits fits
  comfortably inside `2^{36}` cycles
  (`1.42 × 10^8 + 2^{25} · 419 + 8 · 6.13 × 10^9 ≈ 6.32 × 10^{10} < 6.8719 × 10^{10}`).
  In the `80`-word bounded termination remedy audited in
  `docs/reduction/VacuityAudit13_2752.md` (`d96ca94d37d7c05a3872caac4ce6d086580c1d9f`
  / `66fc14811` / `b4bbb8cb3`), rectangular `Room a b` and `ActualCover` are
  replaced by the `15`-visit ramp `x26 = 2^{25} - j · 2^{21}` (`≤ 67,017,582,400 < 2^{36}`
  cycles), leaving all zero-overlap lower-path modules in Part I directly reusable.

---

## Part II — H1 `Donor` fix (`d155c77a64269207af371467f5bc796e426e8ba2`) vs Audit 11 §§3.1–3.4

### 2.1 Master verification table against Audit 11 §§3.1–3.4

| Audit 11 section | Original defect / constraint | Fix in `d155c77a64` | Verification result |
|---|---|---|---|
| **§3.1 Defect 1A** (`Uniform2752LargeSweepProcess.lean`) | `sourceLeg A d y x₀` zeroed `.mass` after any visit to `x₀ ∈ R`, collapsing `labelPrice` to `0` whenever the same helper ticket later hit another contact in `A ∪ R`. | `sourceLeg` deleted; `lagVisit.cost s l := (s.val l).elim (fresh l) (fun x => if x ∈ A ∪ R then (d x).mass else 0)` (`L66`, `terminal_mass` at `L105`). | **FIXED & NON-VACUOUS.** Since `p : Fin n ≃ ↥(A ∪ R)` starts from `History.blank`, every recorded `x` lies in `A ∪ R` and contributes its true transition mass `(d x y).mass`. |
| **§3.1 Defect 1B** (`Uniform2752LargeSweepProcess.lean`) | `lagVisit.basic` was state-independent (`budget l`), unable to cover lag-`10` (or guard lag-`9..10`) arrival-exits from `R` without inflating every label's budget. | `terminalPay R d (s.val l)` (`L35`), `terminal_total` (`L38`), `basic s l := budget l + terminalPay R d (s.val l)` (`L67`), `base := (∑ l, budget l) + ∑ x ∈ R, (d x).delta` (`L68`). | **FIXED & NON-VACUOUS.** `b y` in `lagProcess` (`L160`) is independent of `A` (matching `event_price`), `bound` (`L89`) uses `1/2048 ≤ budget y l`, and exhaustive `2^{11}`-suffix check confirms `(d x y).delta = 0` for all non-arrival `x ∈ R` (§2.2). |
| **§3.2** (`Uniform2752LargeSweepProcess.lean`, `Uniform2752LargeSweepFrame.lean`) | `frame_order` took `∀ x y, (d x y).start ≤ slot y + 9` and `near` on all destinations `y`, which failed at lag-`9` guard destinations (`slot y ≥ 36` forced `slot x = 35 < slot y`, breaking `slot y = 35`). | Added `SlotKind` (`early (t : Fin 36) → 2*t + 1`, `arrival s → 2*(s - 9)`, `late s → 72 + s`, `Process.lean:131–152`), restricted `E x y` in `lagProcess` to `(kind x).source ∧ (d x y).reachable` (`L159`), and restricted `near` in `frame_order` to `(kind y).ordinary` (`Frame.lean:80–103`). | **FIXED & BINDER-EXACT.** Conclusion of `frame_order` matches `direction` of `covered_of_order` (`Uniform2752LargeSweepWhole.lean:133`) verbatim for `E x y := (kind x).source ∧ (d x y).reachable` and `slot x := (kind x).index`. |
| **§3.3** (`Uniform2752LargeSweepMarkers.lean`, `Event.lean`) | `Markers.S` unindexed vs date-dependent omitted endpoints (`t = 35` age `7`, `t = 43` near endpoint) and `outside : Disjoint A R`. | Unchanged in `d155c77a64` (follow-on commits `c50c93f137` and `18fd53ff23` add ordered First marker choices). | **COMPATIBLE (with `t = 43` boundary rule).** Zero-weight padding `a x = 0` handles `Markers.S`, while `R` at `t = 43` **must** omit `X(43, 0, b_{43})` (§2.2). |
| **§3.4** (`Uniform2752LargeSweepChain.lean`, `Uniform2752LargeSweepFresh.lean`) | Fixed horizon `D` across all labels vs `44`-bit guard-tested labels (`Column` consumed by `1020`-column average) and `45`-bit untested labels (complete-root markers at date `45`). | `witnessed` adds `t ≤ D` (`Chain.lean:45`), `tapeHorizon (tested : Bool) := if tested then 44 else 45` (`Chain.lean:57`), `witnessed_labels` takes `tested : (Fin n → L) → L → Bool` (`Chain.lean:59–66`), `first_witness` threads `ud : u ≤ D` (`Fresh.lean:45`). | **SATISFIABLE (one `5`-line helper needed alongside `tape_initial`).** Satisfiable on `Y = Fin width × Bits 45`; at `D = 44`, `TapeCap` holds (`2`-element fiber) whereas `tape_initial`'s `unique` premise holds only at `D = 45` (§2.4). |

### 2.2 Detailed check of §3.1: `lagVisit`, `lagProcess`, and `∑ x ∈ R, (d x y).delta`

In `src/Uniform2752LargeSweepProcess.lean:62–97, 154–176`, `lagProcess` produces:
```lean
RecordProcess (History L X) L X
  (fun x y => (kind x).source ∧ (d x y).reachable)
  (fun y => (∑ l, budget y l) + ∑ x ∈ R, (d x y).delta)
  (fun x y => (d x y).delta) R A
```
1. **State-dependent `basic` and `bound` across all four `(x ∈ A, x ∈ R)` cases:**
   When label `l` holds `s.val l = some x`, `(d x y).bound` and
   `one y l : 1 / 2048 ≤ budget y l` give `(d x y).mass ≤ budget y l + (d x y).delta`:
   * If `x ∈ A` and `x ∉ R`: `cost = (d x y).mass ≤ budget y l + (d x y).delta = basic s l + extra x`.
   * If `x ∈ R` and `x ∉ A`: `cost = (d x y).mass ≤ (budget y l + (d x y).delta) + 0 = basic s l + extra x`.
   * `total s` (`∑ l, basic s l ≤ base`) holds by `terminal_total`, because
     `s : History L X` enforces injectivity of `some x` across labels `l : L`
     (`s.property j l x`), so each `x ∈ R` is held by at most one label `l`.
2. **Independence of `b` from `A` and exactness of `∑ x ∈ R, (d x y).delta`:**
   In `Donor.event_price` (`src/Uniform2752LargeSweepEvent.lean:13–25`), the
   base-price function `b : X → ℚ` is fixed **outside** `∀ A`, while `R` is also
   fixed outside `∀ A` (`R` = ordinary arrivals `A_s` in blocks `1..10` +
   chosen complete-root markers at unresolved slots `t ∈ 36..43` + chosen
   noncenter guard witnesses at turn `44`). Thus `b y = (∑ l, budget y l) + ∑ x ∈ R, (d x y).delta`
   has the exact quantifier scope required by `event_price`.

   Crucially, `∑ x ∈ R, (d x y).delta` sums over **all** `x ∈ R`, not just
   arrival contacts, whereas the Sweep §4 base budget `P y` only allocates
   arrival-exit surpluses (`exit_sum` in `src/Uniform2752LargeSweepIncoming.lean:89`).
   We checked whether any non-arrival site `x ∈ R` can ever contribute
   `(d x y).delta ≠ 0` to any `y ∈ A ∪ R`:
   * **`x ∈ R` is a complete-root marker at slot `a ∈ 36..43` (`finish = a + h ≥ 36`):**
     * If `y ∈ A ∪ R` is an ordinary contact (`normalTarget`, `d.start ≤ 45`),
       `d.start - a ≤ 45 - 36 = 9 < 10`, so `normal_min`
       (`23bc867c73:src/Uniform2752LargeSweepOrdinary.lean:99`) forces
       `(d x y).delta = 0`.
     * If `y ∈ R` is a guard witness at `d.start = 44` (`distant p 44 dst`),
       `d.start - a ≤ 44 - 36 = 8 < 9`, so `guard_placed_min`
       (`23bc867c73:src/Uniform2752LargeSweepOrdinary.lean:77`) forces
       `(d x y).delta = 0`.
   * **`x ∈ R` is a noncenter guard witness at turn `44` (`finish = 44`,
     `src = (w_{44} + g) \bmod 2049` with `g ∈ \{\pm 512, \pm 513, \pm 1024\}`):**
     * Every contact `y` with `d.start ≤ 44` (all early markers `a ∈ 0..35` since
       `i ≤ 7 ⇒ a + 2 + i ≤ 44`, all arrivals `s ≤ 43`, and all date-`≤ 44`
       complete-root/guard contacts) has `¬ (44 < d.start)`, so `(d x y).live` is
       `False` and `(d x y).delta = 0`.
     * The **only** contacts in `A ∪ R` with `d.start = 45` (`lag = 1`) are the
       `8` complete-root top-level `X` rows `X(a, 43 - a, x_0)` for `a ∈ 36..43`.
       Exhaustive Python verification across all `2^{11} = 2,048` eleven-bit
       target suffixes modulo `2049` confirms **zero** lag-`1` hits from any
       `w_{44} + g` (`g ∈ \{\pm 512, \pm 513, \pm 1024\}`) to any retained
       turn-`45` marker (`a ∈ 36..42` full `0 ≤ x_0 ≤ 2^{43 - a}`; `a = 43` far
       endpoint `x_0 = 1 - b_{43}`).
     * **Boundary warning for `a = 43`:** If a producer mistakenly included the
       omitted near endpoint `X(43, 0, b_{43})` in `R`, then at `b_{43} = 0`
       (`g = +513`) and at `b_{43} = 1` (`g = -513`), `(2 · (w_{44} + g) + 1) \bmod 2049`
       hits `X(43, 0, b_{43})` at lag `1` with `(d x y).mass = 1/2` and
       `(d x y).delta = 1023 / 2048`! Because `Sweep` omits the near endpoint
       `x_0 = b_{43}` at `t = 43` and retains only `x_0 = 1 - b_{43}`, every
       retained element of `R` satisfies `(d x_{\text{guard}} y).delta = 0`.

### 2.3 Detailed check of §3.2: `SlotKind` and `frame_order`

`src/Uniform2752LargeSweepProcess.lean:131–152` and
`src/Uniform2752LargeSweepFrame.lean:80–103` define:
```lean
inductive SlotKind where
  | early (t : Fin 36)
  | arrival (s : ℕ)
  | late (s : ℕ)

def SlotKind.index : SlotKind → ℕ
  | .early t => 2*t.val+1
  | .arrival s => 2*(s-9)
  | .late s => 72+s
```
* **Exact match with `covered_of_order` (`src/Uniform2752LargeSweepWhole.lean:133`):**
  Setting `E x y := (kind x).source ∧ (d x y).reachable` and
  `slot x := (kind x).index`, `frame_order` proves
  `∀ x y, E x y → slot x < slot y`, which is syntactically identical to the
  `direction` premise of `covered_of_order`.
* **Check of `.arrival s` for `s ≤ 9` (`Nat` truncated subtraction `2 * (s - 9) = 0`):**
  In blocks `1..2`, arrival dates `s ∈ \{4..9\}` collapse to `SlotKind.index (.arrival s) = 0`.
  This does not break `covered_of_order` or `frame_order`: `covered_of_order`
  does not require `slot` to be injective on `X`, only strictly increasing along
  edges `E x y`; because `SlotKind.source (.arrival s)` is `False`, no edge in
  `E` ever originates at an `.arrival` or `.late` vertex, and for `.early t → .arrival s`,
  `frame_order` derives `t.val + 10 ≤ s` (so `s ≥ 10` whenever `E x y` holds,
  giving `2 * t.val + 1 < 2 * (s - 9)`).
* **Disjointness of `.early` vs `.late` indices:** For every `t : Fin 36`,
  `(SlotKind.early t).index = 2 * t.val + 1 ≤ 71 < 72 ≤ (SlotKind.late s).index`,
  so lag-`9` edges from `.early ⟨35, _⟩` (`index = 71`) to turn-`44` guard
  witnesses `.late _ ` (`index ≥ 72`) satisfy `71 < 72 + s` without triggering
  `near` (`(SlotKind.late s).ordinary = False`).

### 2.4 Detailed check of §3.4: `tapeHorizon`, `witnessed_labels`, and `first_witness`

In `src/Uniform2752LargeSweepChain.lean:57–66`:
```lean
def tapeHorizon (tested : Bool) : ℕ := if tested then 44 else 45

theorem witnessed_labels {n : ℕ} (v : Fin n → Contact S L X) (s : S)
    (I : Finset (L → Y)) (μ : L → Y → ℚ) (W : (Fin n → L) → L → Finset Y)
    (p : L → Y → Path) (tested : (Fin n → L) → L → Bool) (hμ : ∀ l y, 0 ≤ μ l y)
    (hit : ∀ a ∈ I, ∃ f, ∀ l, a l ∈ W f l)
    (cost : ∀ f l, witnessed (p l) (μ l) (W f l)
      (tapeHorizon (tested f l)) (labelPrice v s f l)) :
    ∑ a ∈ I, ∏ l, μ l (a l) ≤ assignments (List.ofFn v) s
```
1. **Joint satisfiability of `(Y, μ, I, tested)` with `Alias29ContactsDraw.draw`:**
   * At fixed target ticket `r` and conditioned on `(Core_l, Vector11_l)_{l ∈ L}`,
     every helper label's turn-`44` position `(Event.path k (a l)).site 44` is
     already determined by `Core_l` (the first `44` direction bits `dir 0 .. dir 43`),
     with zero dependence on `Column_l = (dir 44, dir 45, rank_{11})`.
   * Integrating `(Column_l)` first over the guard-eligible labels yields the
     `1020`-column guard factor `g e c_{10}`, while leaving `dir 44` on every
     non-guard label independent and uniform in `Bool`.
   * Extending each guard-tested label with an independent dummy coin `b_{44} : Bool`
     puts **all** off-center labels on the single shared `45`-bit carrier
     `Y = {o : Fin width // o ≠ owner_r} × (Fin 45 → Bool)` with uniform weight
     `μ l y = 1 / ((width - 1) * 2^{45})`. Whenever `tested f l = true` (e.g. `l`
     is assigned a guard witness at turn `44`, or lies in the guard-tested label
     set, which by §2.2 cannot visit any retained turn-`45` marker!),
     `tapeHorizon true = 44` forces every hop in `followsTape` to satisfy
     `stop ≤ 44` (`i < 44`), so `W f l` is independent of the dummy `45`-th bit
     and its `μ`-sum equals the exact `44`-bit marginal probability.
2. **One `5`-line companion lemma needed alongside `tape_initial` at `D = 44`:**
   `first_witness` (`src/Uniform2752LargeSweepFresh.lean:43`) requires:
   ```lean
   old : TapeCap (p l) (μ l) owner S D 0 (1 / ((width - 1 : ℕ) : ℚ))
   ```
   at `D = tapeHorizon (tested f l)`.
   * When `tested f l = false` (`D = 45`), `tape_initial`
     (`src/Uniform2752LargeSweepTape.lean:119`) proves `old` directly because
     `owner` plus `dir 0 .. dir 44` (`i < 45`) uniquely determines `y ∈ Y`.
   * When `tested f l = true` (`D = 44`), **`old` is still true** on the `45`-bit
     carrier `Y`: any `V ⊆ S` with constant `owner` and constant `dir 0 .. dir 43`
     (`i < 44`) has `|V| ≤ 2` (at most the two values of `dir 44`), so
     `(∑_{y ∈ V} μ l y) · 2^{44} ≤ 2 · ((width - 1)^{-1} 2^{-45}) · 2^{44} = 1 / (width - 1)`.
     However, `tape_initial` itself **cannot** discharge `D = 44` on the `45`-bit
     carrier `Y` because its `unique` premise requires `(∀ i < 44, …) → x = y`.
     Adding a `5`-line `tape_initial_drop` lemma (applying `tape_group` or
     bounding `V.card ≤ 2^{45 - D}` via injection into `Fin (45 - D) → Bool`)
     will let the `contact` producer discharge `first_witness` uniformly for both
     `tested f l = false` and `tested f l = true`.
