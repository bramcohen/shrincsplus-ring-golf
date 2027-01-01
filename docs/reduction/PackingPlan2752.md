# Calibrated `ReaderPack41` Packing Plan and VM Verification Protocol (2752)

## 1. Settled Empirical Basis

Six Linux VM probe runs on `bramcohen/carbon-2-replay-probe` (`ee7dbf5257bd9f162d8c25beaeca1bb2f04d2ef8` and `48b0e21c616fd4f6904b25f268184964761d94d9`, single runs under shared guest load) together with the venue CI audit (`VenueConstantFactor2752.md`) resolve the three open systems constraints governing package shape:

1. **Single-environment `comparator` kernel replay does NOT accumulate memory across declarations or across modules.**
   - `Carbon2Step9Replay` (`48` decls, `335,476,401` hb): **`4.13` GiB** max RSS (`258.9` s, measured).
   - `Carbon2Check28BReplay` (`107` decls, `1,906,600,303` hb): **`4.09` GiB** max RSS (`2,076.5` s under heavy guest contention, measured).
   - `Carbon2CombinedReplay` (`Step9 + StepU64 + Check28B` = `203` decls, `2,483,318,905` hb — **`90.9` GiB (`97.6` GB) sum of solo async Linux peaks** — replayed sequentially into **one live `Lean.Kernel.Environment`**): **`5.24` GiB** max RSS (`1,357.8` s, **`-85.7` GiB measured reduction** below additive accumulation).
2. **`Elab.async = true` (Lean's default) caused the `23–38` GiB within-file Linux blow-up without saving CPU.**
   - `Uniform2754PairedHighStep9`: `37.98` GiB / OOM at `24` GiB (`Elab.async = true`) $\to$ **`3.26` GiB in `268.2` s user** (`Carbon2Step9SyncTC`, `Elab.async = false`, **`-34.72` GiB measured**).
   - `Alias29Check28B`: `23.06` GiB in `1,020.7` s user (`Carbon2Check28BAsync`, `Elab.async = true`) $\to$ **`4.13` GiB** (`Carbon2Check28BSyncTC`, `Elab.async = false`, **`-18.93` GiB measured**; `Check28B`'s `1.907e9`-hb share inside `CombinedReplay` took `1,042.5` s at matched guest load, within `2.1%` of `1,020.7` s).
3. **`verifier/verify.py` runs `lake build Solution` on 2 pinned guest vCPUs (`CPUAffinity="0 1"`, `MemoryMax=24` GiB, `MemorySwapMax=0`) inside nested QEMU/KVM on `blacksmith-16vcpu-ubuntu-2404`, followed by 1-CPU `lean4export` and 1-CPU `comparator` (`enable_nanoda: false`), all inside one `36,000` s wall clock (`<= 34,500` s slow-cluster target).**
   - Because `lake build` uses **no memory-aware scheduler**, any two independent helper files can execute simultaneously on the 2 CPUs; their **combined** cgroup memory (shared `.olean` `mmap` pages counted once + sum of dirty heaps) must stay strictly below `24` GiB at every point in the DAG.

---

## 2. Four-Rule `ReaderPack41` Packing Design

### Rule 1 — Emit `set_option Elab.async false` and `set_option debug.skipKernelTC true` Uniformly Across All Packed Members

In `generators/ReaderPack41.py` (`emit`, lines `352–356`, and `make_plan` byte accounting on line `285`), insert the file-top option header immediately after the `import` block **and** wrap **every** member `m in group` — **including `group[-1]`**, which `generators/ReaderPack41.py:355` previously emitted bare without `section ... ends[m] ... end` — in `section\n<mode_opts>\n<bodies[m]>\n<ends[m]>end\n` so no member command can alter options, `open`s, or `variable`s for later siblings (including `group[-1]`):

- **Mode S2 (Recommended — matches the accepted `S = 2,753` leader policy)**:
  ```lean
  set_option Elab.async false
  set_option debug.skipKernelTC true
  ```
  - **Why Mode S2 dominates on both time and memory**: Every `decide +kernel` theorem emits `<thm>._proof_1 := of_decide_eq_true (Eq.refl true)`, which `comparator` **must** typecheck in full during serial kernel replay regardless of build flags. Leaving kernel checking on during `lake build` checks every `decide +kernel` proof **twice** (`0.5×` wall on 2 CPUs during `lake build` + `1.0×` wall on 1 CPU during `comparator` = `1.5×` total wall).
  - **Build-time savings of Mode S2**:
    - On `Alias29Check28B`: `1,020.7` s / `23.06` GiB $\to$ **`2.86` s user / `1.63` GiB (`1.75` GB)** (**`-1,017.8` CPU s and `-21.43` GiB measured**).
    - On `Uniform2754PairedHighStep9`: `> 301.7` s / `37.98` GiB $\to$ **`10.0` s / `6.98` GiB (`7.5` GB)** (**`-31.0` GiB measured**).
    - Across the 17 paired `High + Load` modules (`KernelPairForecast2752.md`): `5,073.1` CPU s $\to$ `2,351.5` CPU s (**`-2,721.6` CPU s = `-53.65%` measured**), with max worker RSS dropping **`13.94` GB $\to$ `6.98` GB (`-6.48` GiB measured)**.
    - Across the full packaged closure whose serial `comparator` kernel replay takes $R \in [12,000,\ 22,000]$ s, Mode S2 saves **`0.45 R` to `0.50 R` = `5,400–11,000` 2-CPU venue wall seconds (estimated)** while keeping `comparator` replay memory at **`~5.2–8.5` GiB** (`5.24` GiB measured across `Step9 + StepU64 + Check28B` combined; `14.8` GiB measured on full `be1a028` package).
- **Mode S1 (Fallback — `set_option Elab.async false` only, full kernel TC during build)**:
  - Retains full build-time kernel checking while still cutting `Step9` to `3.26` GiB and `Check28B` to `4.13` GiB (measured). Use Mode S1 only during local/CI debugging runs where `comparator` is not invoked; for the venue package, Mode S2 strictly dominates by `5,400–11,000` wall s (estimated).

### Rule 2 — Package-Stratum External-Key Coarsening (`coarse_ext`) to Reclaim `~300` Helper Slots

In `ReaderPack41Memory2752.md`, `ReaderPack41.py` already consumed `963` helpers (`966` entries) on `low21` (`966` helpers / `969` entries on `low28`), so isolating the `41` members above `12` GiB pushed total entries to `1,007–1,039` (**failing the `1,000`-entry gate**).

Graph instrumentation of `generators/ReaderPack41.py:make_plan` (lines `267–313`) reveals the exact bottleneck:
- On `origin/main`'s `12,426` buildable modules (`1,361` bins, `496` singletons), **`1,230` of `1,361` bins (`90.4%`, measured on graph)** are created by `new_profile_key` (`key = (frozenset(effects), frozenset(external))`), because `external` tracks `665` distinct fine-grained `Mathlib.A.B.C` leaf-import subsets!
- Replacing fine-grained external leaf names in `key` by their **top-level package root**:
  $$\text{key}(m) \;=\; \big(\text{effects}(m),\; \{\,\text{pkg}(x) : x \in \text{external}(m)\,\}\big), \qquad \text{pkg}(x) \in \{\texttt{Init},\texttt{Std},\texttt{Lean},\texttt{Mathlib},\texttt{VCVio},\texttt{RiscvZkvm},\texttt{ShrincsGolf}\}$$
  while keeping `frozenset(effects)` **100% strict** for local module global-effect providers (`attribute` without `local`, non-`local` `instance`, `scoped`, `deriving`, `export`, `initialize`, `macro`/`elab`/`syntax`/`notation`) and propagating transitive ancestor slot bounds $\text{anc\_slot}[m][k] = \max_{d \in \text{deps}(m)} \text{anc\_slot}[d][k]$ across all predecessors (including across isolated singletons, making DAG cycles mathematically impossible since $\text{key}(d) \subseteq \text{key}(m)$ is monotone):
  - **Preserves strict cross-package launch-stratum separation**: non-Mathlib integer/reader modules (`{Std}`, `{Lean, Std}`) **never** merge with `Mathlib`, `VCVio`, or `RiscvZkvm` modules.
  - **Intra-stratum `Mathlib` union-header scope caveat and mandatory full-build regression**: Because `generators/ReaderPack41.py:350–351` takes the **union** of member external imports in the packed file header (`import Mathlib.A...`, `import Mathlib.B...`), siblings merged into the same `Mathlib` bin **do** see additional `Mathlib` `[simp]` lemmas, typeclass instances, global attributes, and notations imported by other members of that bin.
    - *Soundness is invariant*: exported constant types and `Solution.lean` theorem statements cannot drift silently (`lean4export` + `comparator` kernel-checks the full closure against `Solution.lean`).
    - *Tactic elaboration requires full-build regression*: extra `Mathlib` `[simp]` lemmas or instances can alter non-terminal `simp` normal forms or instance search and fail elaboration at `lake build` time. Full-closure `lake build` regression is therefore **mandatory**, and any module whose proof script is sensitive to widened `Mathlib` leaf imports is added to a `--solo-fragile` singleton exclusion set (`separate = True`, using `1` of the `245–295` spare helper slots).
  - **Measured graph reductions (`0` DAG cycles in every test)**:
    - `ReaderPack41` 50-entry archive pilot (`596` modules): **`50` $\to$ `34` helpers (`-16` helpers = `-32.0%`, measured)**.
    - `origin/main` buildable subset (`12,426` modules): **`1,361` $\to$ `894` helpers at `cap = 64` (`-467` helpers = `-34.3%`, measured)**, and **`842` helpers at `cap = 128` (`-519` helpers = `-38.1%`, measured)**; singletons fall from `496` to `250`.
  - **Projected base helper count on full `low21` / `low28` (`9,683` modules, `963–966` baseline helpers)**:
    $$F_{\text{base,coarse}} \;\in\; \mathbf{[630,\ 665]\text{ helpers}} \quad (\textbf{saving `298–336` helpers, estimated from `-32.0%` to `-34.3%` measured graph ratios}).$$

### Rule 3 — Explicit Singleton Isolation Set and `lake build` Topological Mutex Chain

With `~330–365` spare helper slots below the `997`-helper ceiling (`1,000` entries minus `ShrincsGolfCandidate/`, `Solution.lean`, and `claim.json`), we isolate all structurally sensitive or high-memory modules without approaching `1,000` entries:

1. **Mandatory syntax / macro / custom-elaborator singletons (`28` modules on `low21`, measured in `ReaderPackFlags2752.md`)**:
   - Already isolated via `separate = True` (`Alias29RvTactic`, `Alias29Host`, `Uniform2754Host`, `AdaptivePoissonDom` if `elab` present, `10` `macro` providers, and `15` trace/radius elaborator providers).
2. **All `8` historical `> 16` GiB Linux stress modules (`ReaderPackLinuxPeaks2752.md`)**:
   - `Uniform2754PairedHighStep9`, `Uniform2754PairedHighStepU64`, `Alias29Check28B`, `Alias29Check28C`, `Alias29Check28D`, `Alias29Check28E`, `Alias29Check10B`, `Alias29Check15B` (`+8` singletons; even though Rule 1 drops their build RSS to `1.6–7.0` GiB, keeping them solo prevents multi-thousand-second serial checks under Mode S1 or heavy `.olean` tables under Mode S2 from delaying downstream merged bins).
3. **All `41` (`low21`) / `35` (`low28`) observed `> 12` GiB elaborator/stage members + `3` `Q6Prefix` scalar bounds (`ReaderPackMemory2752.md`)**:
   - Includes `WidthRun17B7Closed2752`, `WidthRun21B7Closed2752`, `Uniform2754Load18Stage6`, `Load18Stage8`, `Load20Stage1`, `Load21Stage3`, and `--solo-bounds` (`+38` to `+44` net new singletons after overlap).
4. **Two-Tier Co-Scheduling Guard (Calibrated Mutex Chain + Exclusive Topological Barrier)**:
   - Let $R_{\mathrm{sys}} = 2.0\text{ GiB}$ be the Lake + page-table/cgroup overhead reserve (`22.0` GiB usable across the 2 workers) and $M_{\mathrm{ord}} = 7.5\text{ GiB}$ be the ordinary merged-helper ceiling under Mode S2 (`2.0–7.5` GiB). Note that chaining only `> 10.5` GiB helpers against each other would still allow a `15.6` GiB singleton to co-run with an unchained `8.5–10.4` GiB helper (`24.1–26.0` GiB before reserve, breaching `24.0` GiB). We close that co-scheduling hole completely in two tiers:
     1. **Tier A — Calibrated Topological Mutex Chain for Moderately Heavy Helpers ($T_{\mathrm{mutex}} < \text{RSS} \le 14.5\text{ GiB}$)**:
        - Let $M_{\mathrm{chain}} \le 24.0 - M_{\mathrm{ord}} - R_{\mathrm{sys}} = 14.5\text{ GiB}$ be the maximum measured build RSS among non-barrier chained helpers, and set the mutex threshold to:
          $$T_{\mathrm{mutex}} \;=\; \min\!\big(10.5,\; 24.0 - M_{\mathrm{chain}} - R_{\mathrm{sys}}\big)\;\text{GiB}$$
          (for example, $T_{\mathrm{mutex}} = 7.5\text{ GiB}$ if $M_{\mathrm{chain}} = 14.5\text{ GiB}$, or $T_{\mathrm{mutex}} = 9.5\text{ GiB}$ if $M_{\mathrm{chain}} = 12.5\text{ GiB}$).
        - Order all helpers with $\text{RSS} \in (T_{\mathrm{mutex}},\, M_{\mathrm{chain}}]$ consistently with `ordered(graph)` as $S_1 \prec S_2 \prec \dots \prec S_m$ and append `import ShrincsGolfCandidate.<S_i>` to `<S_{i+1}>.lean` ($i = 1, \dots, m-1$). Then no two helpers $> T_{\mathrm{mutex}}$ can co-run, and any chained helper ($\le M_{\mathrm{chain}}$) co-running with any unchained helper ($\le T_{\mathrm{mutex}}$) satisfies $M_{\mathrm{chain}} + T_{\mathrm{mutex}} + R_{\mathrm{sys}} \le 24.0\text{ GiB}$.
     2. **Tier B — Full Topological DAG Barrier for Any Exclusive Singleton ($M_E > 14.5\text{ GiB}$, e.g. `14.6–15.6` GiB)**:
        - Any singleton $E$ with $\text{RSS} > 24.0 - M_{\mathrm{ord}} - R_{\mathrm{sys}} = 14.5\text{ GiB}$ cannot safely co-run even with an ordinary `7.5` GiB merged helper (`15.6 + 7.5 + 2.0 = 25.1` GiB $> 24.0$ GiB).
        - For each such exclusive singleton $E$, take a downward-closed prefix $\mathrm{Pre} \supseteq \mathrm{ancestors}(E)$ ($E \notin \mathrm{Pre}$) in `ordered(graph)` and let $\mathrm{Post} = V \setminus (\mathrm{Pre} \cup \{E\})$. Add `import ShrincsGolfCandidate.<P>` to `E` for every $\mathrm{Pre}$-sink $P \in \max(\mathrm{Pre})$, and add `import ShrincsGolfCandidate.<E>` to every $\mathrm{Post}$-source $Q \in \min(\mathrm{Post})$.
        - Because $\mathrm{Pre}$ is downward-closed and $E$ has no dependencies in $\mathrm{Post}$, $\mathrm{Pre} \prec E \prec \mathrm{Post}$ is **strictly acyclic** and forces `lake build` on 2 CPUs to drain all pre-barrier jobs before starting $E$ and run $E$ **alone on 1 CPU** ($M_E + 0 + R_{\mathrm{sys}} \le 15.6 + 2.0 = 17.6\text{ GiB} \le 24.0\text{ GiB}$).
     - Both Tier A and Tier B edges add **`< 45` B per import line** and **`0` declarations / `0` heartbeats** to `lean4export` and `comparator` replay (`Export.lean` walks expression dependencies of `Solution`, ignoring unused module imports).
5. **Per-File `8` MiB Size Cap Alignment with `carbon-3`**:
   - Keep `generators/ReaderPack41.py`'s raw unminified bin cap at `5,000,000` B (`4.77` MiB raw, `< 8.00` MiB hard cap; post-minification sizes shrink further), and after `carbon-3` minification/table regeneration, optionally raise `max_members` from `64` to `96` on small-file Mathlib bins if an extra `35–50` entry buffer is desired.

---

## 3. Predicted Package Metrics (Closed-Form Ledger with Ranges)

We report two concrete configurations on the `~9,683`-module `low21`/`low28` assembly closure (plus the `~2,000–2,500` additional reduction/program modules as `Uniform2754Roots` closes to `~11,500–12,500` modules):

### Option A — Minimal Patch on Current `ReaderPack41` Grouping (Rule 1 + Rule 3 Mutex Only, `external` Unchanged)

- **File / entry count**: **`966–998` total entries** (`963–995` flat helpers + `3` mandatory entries, **measured** in `ReaderPackMemory2752.md` for `low21`/`low28` default vs `--parts-per-entry 3 --solo-bounds`; note: if closure grows by `+2,500` modules, Option A exceeds `1,000` entries and **requires** Option B).
- **2-CPU launch cost**: $F_0 \approx 210$ non-Mathlib helpers $\times 0.94$ CPU s (`197` CPU s) $+ F_1 \approx 760$ Mathlib/zkVM helpers $\times [3.5,\,6.5]$ CPU s (`2,660–4,940` CPU s) $\implies$ **`1,430–2,570` 2-CPU wall s** total launch cost (**saving `12,000–24,500` 2-CPU wall s estimated** vs `~9,683` unpacked files).

### Option B (Recommended) — `ReaderPack41` + Rule 1 (Mode S2) + Rule 2 (`coarse_ext`) + Rule 3 (`~75` Singletons + Mutex Chain)

- **File / entry count**:
  - On `9,683`-module `low21`/`low28` closure: **`705–755` total entries** (`630–665` `coarse_ext` merged/base helpers + `45–60` net added heavy singletons + `28` parser singletons + `3` mandatory entries; **`245–295` spare entries below `1,000`, estimated** from `-32.0%` to `-34.3%` measured graph coarsening).
  - On full `~12,400`-module closed `Uniform2754Roots` inventory: **`880–955` total entries** (**`45–120` spare entries below `1,000`, estimated** from `894` measured `coarse_ext` bins on `12,426` `origin/main` modules + `~55` net heavy singletons).
- **Largest single file**: **`\le 4.77` MiB unminified** (`4,994,635` B measured max in `ReaderPackPilot2752.md`, **`\ge 3.23` MiB margin** below the `8.00` MiB per-file gate; smaller after `carbon-3` minification).
- **2-CPU launch cost**:
  - $F_0 \in [170,\,230]$ non-Mathlib helpers $\times [0.8,\,1.2]$ CPU s $+$ $F_1 \in [530,\,720]$ Mathlib/zkVM helpers $\times [3.5,\,6.5]$ CPU s $=$ **`1,990–4,960` CPU s (`995–2,480` 2-CPU wall s, estimated)** — saving **`350–780` 2-CPU wall s (estimated)** beyond Option A (`13,000–25,500` 2-CPU wall s saved vs unpacked).
- **Build wall-time saving from Rule 1 Mode S2 (`skipKernelTC = true` + `Elab.async = false`)**:
  - Eliminates duplicate build-time kernel checking across all packed helpers: **`5,400–11,000` 2-CPU wall s saved (estimated)** relative to kernel-checked builds.
- **Peak memory per entry and 2-worker `lake build` cgroup peak (`24.0` GiB hard zero-swap limit)**:
  - **Ordinary merged helpers (`\le 64` members, Mode S2)**: **`2.0–7.5` GiB per worker** (estimated from `1.63` GiB measured on `Check28BSkipTC`, `6.14–6.98` GiB measured on `High`/`Load` skip-TC pairs, and `4.13` GiB measured on full-check `Check28BSyncTC`).
  - **Isolated singletons**: **`1.6–7.5` GiB** for kernel-dominated singletons under Mode S2 (measured `1.63–6.98` GiB); **`8.0–15.6` GiB** for any elaborator/interpreter-heavy singletons (`WidthRun` / large `eval%` tables, estimated from `< 16.8` GB `-M 16000` ceiling), governed by the Rule 3 two-tier guard (`(T_mutex, 14.5]` GiB serialized via Tier A mutex chain with $T_{\mathrm{mutex}} = \min(10.5,\, 24.0 - M_{\mathrm{chain}} - 2.0)\text{ GiB}$; `> 14.5` GiB isolated `1`-CPU-exclusive via Tier B DAG barrier).
  - **Aggregate 2-worker `lake build` cgroup peak (consistent `7.5` GiB ordinary merged ceiling + `2.0` GiB system/cgroup reserve)**:
    $$M_{\text{build,cgroup}} \;\le\; \max\!\big(2 \times 7.5 + 2.0 - M_{\text{shared-olean}},\; M_{\mathrm{chain}} + T_{\mathrm{mutex}} + 2.0 - M_{\text{shared-olean}},\; 15.6 + 2.0\big) \;\in\; \mathbf{[13.5,\ 22.0]\text{ GiB}} \quad (\textbf{`2.0–10.5` GiB hard headroom below `24.0` GiB after reserve, estimated}).$$
  - **Serial `comparator` kernel replay peak (`1` CPU)**:
    $$M_{\text{replay,cgroup}} \;\in\; \mathbf{[5.2,\ 11.5]\text{ GiB}} \quad (\textbf{`12.5–18.8` GiB headroom below `24.0` GiB}; \text{ anchored by `5.24` GiB measured on `CombinedReplay` and `14.8` GiB on `be1a028`}).$$

---

## 4. Five-Step Linux VM Measurement and Validation Protocol

Once `primary` approves this packing design, validate it in the Linux VM (`24,000` MiB zero-swap cgroup, quiesced guest when timing) in five ascending steps before touching production branches:

1. **Step 1 — 50-Entry Pilot Regression (`coarse_ext` + Mode S2 vs Baseline `ReaderPack41` Pilot)**:
   - Run `generators/ReaderPack41.py` on `PILOT_ROOTS` (`596` modules) in baseline (`50` helpers) and `coarse_ext` + Mode S2 (`34` helpers, with uniform `section ... end` wrapping on all members including `group[-1]`).
   - Build both with 2 workers (`CPUAffinity="0 1"`, `MemoryMax=24G`, `MemorySwapMax=0`), verifying `0` union-header `Mathlib` `[simp]`/instance elaboration errors, identical `#print axioms` output, measured 2-CPU launch wall saving across the `16` eliminated helpers (calibrating $c_0, c_1$ directly), and peak cgroup memory (`memory.peak`).
2. **Step 2 — Top-3 Flagged Merged Helpers (`E284`, `E674`, `E683` + `E693`/`E205`/`E229`) Under Mode S1 and Mode S2**:
   - Build the three helpers that `ReaderPackMemory2752.md` flagged above `16` GiB (`E284` led by `WidthRun17B7Closed2752`, `E674` led by `Load18Stage6`, `E683` led by `Load20Stage1`) plus `E229` (`Check28C/D/E`) under Mode S2 and Mode S1 in the `24` GiB Linux cgroup, recording exact `max_rss_kib` to classify every singleton into ordinary (`<= T_mutex`), Tier A mutex chain (`(T_mutex, 14.5]` GiB, with $T_{\mathrm{mutex}} = \min(10.5,\, 22.0 - M_{\mathrm{chain}})$), or Tier B exclusive DAG barrier (`> 14.5` GiB).
3. **Step 3 — Full Packed Tree Static Gate Check (`check_submission.py`)**:
   - Run the venue's `check_submission.py` against the materialized `submission/` directory (`Solution.lean`, `claim.json <= 512` B, `ShrincsGolfCandidate/ReaderPack41E*.lean`) to confirm `entries <= 1,000`, `max_file <= 8,388,608` B, `total_bytes <= 33,554,432` B (once paired with `carbon-3`'s minification/table pass), and `0` forbidden headers.
4. **Step 4 — Full 2-CPU `lake build Solution` Cgroup High-Water Mark**:
   - Execute `lake build Solution` inside `systemd-run --user -p CPUAffinity="0 1" -p MemoryMax=25769803776 -p MemorySwapMax=0` on an idle VM, polling `memory.current` / reading `memory.peak` of the unit cgroup (not just per-child `ru_maxrss`, which misses 2-worker overlap!) to certify `memory.peak <= 20.5` GiB.
5. **Step 5 — End-to-End `lean4export` + `comparator` (`enable_nanoda: false`) Replay**:
   - Run `comparator` on the Step 4 build inside the exact `24` GiB zero-swap cgroup, recording `(T_build, T_export, T_replay, cgroup_memory_peak)` and comparing `T_build + T_export + T_replay` directly against the disposable-VM safe budget $B_{\text{VM,safe}} \in [0.84,\,0.94] \times T_{\text{VM,idle}}(E)$ from `VenueConstantFactor2752.md` §4.
