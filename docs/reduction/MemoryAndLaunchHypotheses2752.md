# Linux Kernel Memory Accumulation, Comparator Replay, and Launch Cost (2752)

## 1. Question and Venue Gate

The submission venue enforces four hard resource gates on a single 2-CPU, 24 GiB (`25,769,803,776` B) Linux container with **zero swap**:

1. **Combined wall time $\le 36,000$ s** across `lake build`, `lean4export`, and single-process `comparator` kernel replay.
2. **Peak resident dirty memory $< 24$ GiB** in every child `lean` process during build (`--parallel`, 2 workers: $\max_t (M_{\text{worker 1}}(t) + M_{\text{worker 2}}(t)) < 24$ GiB) **and** in the single serial `comparator` replay process.
3. **Package geometry**: $\le 1,000$ total entries (at most `997` helper `.lean` files under `ShrincsGolfCandidate/` once `ShrincsGolfCandidate/`, `Solution.lean`, and `claim.json` are counted), $\le 8$ MiB per file, $\le 32$ MiB total source.

Before finalizing the `ReaderPack41` packing plan, we must settle two coupled systems questions:

- **Question 1 (Memory accumulation and `comparator` replay)**: Why does compiling a multi-theorem `decide +kernel` file on Linux consume `7–13×` more memory than on macOS against byte-identical `.olean`s and accumulate linearly across independent theorems within one file (`38.9` GB = `37.98` GiB measured on `Uniform2754PairedHighStep9`), whereas splitting the same 24 theorems into 24 solo files peaks at `1.59–3.3` GiB per file (measured)? Does `comparator`'s replay into a single `Lean.Kernel.Environment` accumulate the same way across declarations and across files?
- **Question 2 (Linux per-file launch cost)**: What governs per-process `lean` startup cost on Linux, why did historical queue medians (`9.40` CPU s/file) over-predict standalone merge savings (`1.72` CPU s/eliminated process in `B003`), and what is the true wall-time trade-off between `~600` and `~950` packed files on 2 CPUs?

---

## 2. Established Lean `v4.33.1` Facts (Verified from Toolchain Source and Binary)

Inspection of the pinned Lean `v4.33.1` library sources and `libleanshared` disassembly establishes five concrete facts that rule out several surface explanations:

1. **The macOS vs Linux gap is real dirty anonymous memory, not an RSS counter artifact.**
   - Compiling `Uniform2754PairedHighStep9` with `lean -j1` against byte-identical `.olean`s peaks at **`2.96` GB `phys_footprint` (compressed pages included) and `5.38` GB RSS in `121` s on macOS** (measured), versus **`38.9` GB (`40,776,929,280` B = `37.98` GiB) on Linux** (measured).
   - Under a 24,000 MiB zero-swap Linux cgroup (`Step9Bisect2752.md`), the Linux kernel OOM-kills `Step9FullControl` at `24,521,108` KiB (`301.66` s, measured) and `Step9FullBisect` at `24,496,216` KiB (`72.37` s, measured). Because the Linux kernel reclaims clean file-backed `.olean` `mmap` pages and `MADV_FREE` pages before invoking the cgroup OOM killer, all `> 24` GiB are **non-reclaimable dirty anonymous pages**.
   - `lean::check_memory("kernel")` reads OS RSS every 200 calls (`/proc/self/statm` on Linux, `MACH_TASK_BASIC_INFO.resident_size` on macOS), not live Lean object counts.

2. **100% of the `31.4` GB excess in `HighStep9` occurs inside C++ kernel typechecking, and `decide +kernel` exports unreduced obligations to `comparator`.**
   - With `set_option debug.skipKernelTC true`, `Uniform2754PairedHighStep9` peaks on Linux at **`7.5` GB in `10` s** (measured), a **`31.4` GB measured build-time reduction** from `38.9` GB. In the same commit without `skipKernelTC`, `Uniform2754PairedHighStepU64` required **`33.6` GB** (`28.05` GB on an earlier trace, measured), and `Alias29Check26B`/`27B`/`28B` reach **`21.8–25.1` GB** (`20.3–23.34` GiB measured on Linux vs `6.3` GB measured on macOS).
   - Why `decide +kernel` behaves this way (`Lean/Elab/Tactic/Decide.lean:103–118`, `Lean/Meta/Tactic/AuxLemma.lean:43–78`): `elabDecideCore (kernel := true)` performs **zero** elaborator WHNF reduction. Instead, it calls `mkAuxLemma` (under `Elab.async = false` locally for the aux lemma) to emit `<thm>._proof_1 : P = true := of_decide_eq_true (Eq.refl true)`, and defines `<thm> := <thm>._proof_1`.
   - When `debug.skipKernelTC = true` is set (`Lean/AddDecl.lean:24–33`), `Kernel.Environment.addDeclWithoutChecking` inserts `<thm>._proof_1` with its **unreduced `of_decide_eq_true (Eq.refl true)` proof term** directly into the `.olean` and `lean4export` output. Consequently, `comparator` (`Lean.Environment.replay` / `Kernel.Environment.addDeclCore`) **must execute the full C++ kernel reduction of every `<thm>._proof_1`** (`46,176`-bit `z9` / `zU64` and `R^d` bignums up to `~900,000` bits) into one `Kernel.Environment`.

3. **Why `LD_PRELOAD=libjemalloc.so` had zero effect (`0.0` GB measured change): Lean `v4.33.1` statically embeds `mimalloc`.**
   - `include/lean/config.h` defines `#define LEAN_MIMALLOC`. Inside `libleanshared`, `lean_alloc_small_object` / `lean_alloc_object` / `lean_free_object` call **statically embedded `mimalloc`** (`mi_malloc_small`, `mi_heap_malloc`, `_mi_free`), completely bypassing libc `malloc` and `LD_PRELOAD` interposition.
   - Only GMP `mpz` limb buffers (`lean::alloc_mpz` -> `___gmp_default_allocate`) call libc `malloc`. The fact that `LD_PRELOAD=libjemalloc.so` did not reduce `HighStep9`'s `38.9` GB peak proves that the `~31.4` GB accumulation lives in **embedded `mimalloc` segments** (kernel `Expr` nodes, local WHNF/infer hash-table arrays, closures), not in glibc `malloc` GMP arenas.

4. **`lean -j1` is NOT single-threaded.**
   - Passing `-j1` constructs `scoped_task_manager(1)` (`m_max_std_workers = 1` worker thread **in addition to** the main command-elaboration thread).
   - With `Elab.async = true` (Lean's default), `Lean/Elab/MutualDef.lean:elabAsync` runs on the main thread and **forks all $N$ `AddConstAsyncResult` branches up front** before waiting ($N = 24$ in `HighStep9`, $N = 72$ in `Step9FullBisect`, $N = 74$ in `Alias29Check28B`), queuing $N$ async tasks into `task_manager` while holding $N$ `asyncEnv` snapshots, `4N` `IO.Promise`s, and $N$ info-tree holes.
   - **Dynamic worker multiplication in `task_manager::wait_for` (`libleanshared` `0x6604f74`–`0x6604fa4`)**: Disassembly of `lean::task_manager::wait_for` shows that whenever a standard-priority worker task (`m_prio <= 8`) blocks on an unfinished `Task` or `IO.Promise` (`lean_task_get`), `wait_for` executes **`m_max_std_workers++` and `spawn_worker()`**, spawning **additional concurrent OS threads even under `lean -j1`**.
   - This triggers directly whenever theorems in an async file depend on earlier async theorems in the same file (`Step9FullBisect`'s 24 `runHitAppend` joins waiting on 48 half-window promises; `Alias29Check28B`'s 31 binary `Tree.join` nodes waiting on 32 `decide +kernel` leaf promises; or out-of-order `env.checked.get` waits inside `Environment.addDeclCore:718`).

5. **Embedded `mimalloc` treats Linux and macOS differently at the OS virtual-memory layer (`include/lean/mimalloc.h:357–390`).**
   - `mi_option_arena_eager_commit` defaults to `2` ("enable **just on overcommit systems**"): **enabled on Linux**, **disabled on macOS**. On Linux, `mimalloc` reserves `1 GiB` arenas eagerly committed (with THP allowed) and purges via `MADV_DONTNEED` after `purge_delay * arena_purge_mult = 100 ms` only when an entire `mi_page_t` slice becomes free **and** thread-local `mi_collect` / purge runs.
   - On macOS, `mimalloc` purges via `MADV_FREE_REUSABLE`, which macOS immediately subtracts from `phys_footprint` (`2.96` GB measured) while leaving clean-reusable pages in `RSS` (`5.38` GB measured).

---

## 3. Competing Hypotheses and Quantitative Predictions

Let $M_{\text{base}}$ be the post-import, pre-kernel-TC process footprint (`7.5` GB = `6.98` GiB measured on `HighStep9` with `skipKernelTC = true`), and let $\Delta M_{\text{check},i}$ be the standalone kernel working-set delta of theorem $i$ (`1.0–2.6` GB, from the `1.59–3.3` GiB solo Linux peaks measured across the 24 `Step9Solo` files).

### Hypothesis H1: `Elab.async` Multi-Branching + `wait_for` Worker Spawning + Cross-Thread `mimalloc` Deferred Reclamation

Under H1, a single C++ `type_checker` call properly decrements reference counts and frees its transient WHNF/infer tables when `lean_add_decl` returns, **provided execution stays on one OS thread**. Under default `Elab.async = true`:

1. Upfront branching and `wait_for` worker spawning allow $W_{\text{eff}} \ge 2$ kernel reductions (or main-thread elaboration + worker-thread kernel reductions) to overlap concurrently (`Step9FullBisect` spawning extra workers across 72 dependent tasks hit 24 GiB in `72.37` s vs `301.66` s for flat 24-theorem `Step9FullControl` — **4.17× faster**, measured).
2. In `mimalloc`, every OS thread owns a private `mi_heap_t`. Objects allocated on thread $A$ (`asyncEnv` closures, expressions, task payloads, or chained kernel environments) and freed on thread $B$ land on lock-free `xthread_free` lists and are **not** reclaimed or purged into `mi_arena` until thread $A$ re-enters collection, causing per-theorem arenas to stack across the file:

$$M_{\text{file,H1}} \approx M_{\text{base}} + W_{\text{eff}} \cdot \max_i \Delta M_{\text{check},i} + \sum_{i=1}^{N} \Delta M_{\text{xthread},i}.$$

**Quantitative predictions under H1 (all estimated ranges against measured baselines):**

- `Carbon2Step9SyncTC` (`HighStep9` with `set_option Elab.async false`, forcing $W_{\text{eff}} = 1$ on the main thread with zero worker tasks): Linux peak drops from `38.9` GB (measured) to **`8.5–12.0` GB (`7.9–11.2` GiB)** — an **estimated saving of `26.9–30.4` GB (`25.1–28.3` GiB)**, passing the 24 GiB cap in one file.
- `Carbon2Check28BSyncTC` (`Alias29Check28B` with `set_option Elab.async false`, eliminating 74 async branches and 31 `Tree.join` promise-wait spawns): Linux peak drops from `25.1` GB / `23.34` GiB (measured) to **`8.0–13.5` GB (`7.5–12.6` GiB)** — an **estimated saving of `11.6–17.1` GB (`10.8–15.9` GiB)**.
- **Comparator replay (`Carbon2Step9Replay`, `Carbon2Check28BReplay`, and `Carbon2CombinedReplay`)**: Because `comparator` replays declarations **strictly sequentially on a single `IO` thread** into one `Kernel.Environment`, $W_{\text{eff}} = 1$ and cross-thread `xthread_free` is zero. Peak RSS stays bounded by the high-water mark of a single check:
  $$M_{\text{replay,H1}} \approx M_{\text{import}} + \max_{i} \Delta M_{\text{check},i} \in [8.5, 14.5]\text{ GB } ([7.9, 13.5]\text{ GiB}),$$
  even in `Carbon2CombinedReplay` where the solo file peaks of `Step9 + StepU64 + Check28B` sum to **`97.6` GB (`90.9` GiB, measured sum)** — an **estimated `83.1–89.1` GB reduction below additive accumulation**.

### Hypothesis H2: Single-Thread Embedded `mimalloc` Linux Arena Retention / Page Fragmentation

Under H2, even on a **single OS thread** (`Elab.async = false` and sequential `Kernel.Environment.addDeclCore`), each `1.3` GB kernel reduction burst allocates millions of small `Expr` / hash-bucket objects across `1 GiB` Linux eager-commit `mimalloc` arenas, and either:
- **(H2a: unpurged free slices)** `mimalloc` frees the `mi_page_t` blocks back to the thread heap, but on Linux neither reuses those size-class blocks across differing burst shapes nor triggers `MADV_DONTNEED` arena purging reliably without explicit `MIMALLOC_PURGE_DELAY=0` / `mi_collect`, OR
- **(H2b: pinned page fragmentation)** a handful of long-lived objects (e.g., `ConstantInfo` entries added to `ConstMap` or persistent Lean runtime caches allocated mid-burst) share `64 KiB` / `2 MiB` `mimalloc` pages with transient `type_checker` objects, preventing whole `mi_page_t` slices from becoming 100% free so `MADV_DONTNEED` can never release the dirty physical pages until `exit()`.

Under H2, dirty anonymous RSS grows monotonically across sequential `addDeclCore` calls on one thread:

$$M_{\text{seq,H2}}(K) \approx M_{\text{base}} + \sum_{i=1}^{K} \alpha_i \,\Delta M_{\text{check},i}, \qquad \alpha_i \in [0.6, 1.0].$$

**Quantitative predictions under H2:**

- `Carbon2Step9SyncTC` still climbs across the 24 theorems to **`25.0–38.9` GB (`23.3–36.2` GiB, estimated)** — saving **`0.0–13.9` GB** relative to `38.9` GB and **still hitting or exceeding the 24 GiB cgroup limit**.
- `Carbon2Step9Replay` (48 sequential `addDeclCore` calls: 24 `_proof_1` reductions + 24 theorem wrappers) climbs linearly at `~1.0–1.3` GB per `_proof_1` and **OOMs at 24 GiB around declaration `24–36` of `48`** (estimated; exact failing ordinal is flushed live to `stderr` by `C2_REPLAY`), or reaches **`26.0–39.0` GB** uncapped.
- `Carbon2CombinedReplay` (replaying `Step9`, `StepU64`, and `Check28B` into one `Kernel.Environment`) **unambiguously OOMs at 24 GiB** (uncapped peak **`55–95` GB**, estimated).
- Running the **exact same `Carbon2Step9Replay` command with `MIMALLOC_PURGE_DELAY=0`** separates H2a (drops back to `8.5–13.0` GB) from H2b (stays `> 24` GiB).
- **Critical venue implication if H2 holds**: In the competition container we do **not** control `comparator`'s environment variables, and `comparator` replays the **entire exported proof DAG in one process**. Under H2, **neither `set_option debug.skipKernelTC true` nor splitting theorems into 997 separate `.lean` files saves `comparator` replay!** If `Carbon2CombinedReplay` climbs past 24 GiB, we must cut total kernel allocation volume in the heavy `decide +kernel` families (`Step9`, `StepU64`, `Alias29Check26B–28B`, and any remaining heavy reader stages) by factoring shared intermediate bignum/certificate values rather than merely splitting files.

### Hypothesis H3: Persistent `Kernel.Environment` `ConstMap` Growth

Under H3, the persistent `ConstantInfo` entries inserted into `Kernel.Environment.constants` account for the memory growth. **Refuted a priori as a primary driver**: each `decide +kernel` theorem adds only its short statement and `of_decide_eq_true (Eq.refl true)` (`< 2` KiB per theorem, `< 100` KiB across all 24 theorems of `Step9`), because the kernel discards the WHNF trace once `is_def_eq` returns `true`. `Carbon2CombinedReplay` retains `st.kenv` live through `kenv_live=true` at the end of `#eval` so any persistent `Kernel.Environment` growth (or H2b page pinning by newly inserted `ConstMap` nodes) is captured identically to `comparator`.

---

## 4. Minimal Discriminating Probes (`bramcohen/carbon-2-replay-probe`)

Branch **`bramcohen/carbon-2-replay-probe`** (commit `ee7dbf5257bd9f162d8c25beaeca1bb2f04d2ef8`, branched from `origin/main` `5e2c5d845281487cd9c622ea60b59400da7938e4`) adds 9 tiny, non-production probe modules (`428` lines total, zero file/proc/network/process I/O):

- **`src/Carbon2ReplayHarness.lean`**: Pure in-Lean `CoreM` harness (`Carbon2Replay.replayModules`). Why we do **not** call `Lean.Environment.replay` directly on `(← getEnv)`: `Lean/Replay.lean:88` contains an early return (`if let some (.thmInfo info') := (← get).env.find? ci.name then ... return`) that **silently skips every already-imported theorem**! Instead, `Carbon2Replay.replayModules` collects all constants from `env.header.moduleData[modIdx]!.constants` for the target `debug.skipKernelTC true` module(s), topologically traverses `ci.getUsedConstantsAsSet`, rewrites internal constant names `c ↦ c._c2replay` lazily one declaration at a time so `alreadyDeclared` never fires and zero `.olean`s are re-mapped, calls `kenv.addDeclCore 0 0 decl (cancelTk? := none)` sequentially into **one accumulating `kenv : Lean.Kernel.Environment`**, and flushes `C2_REPLAY <i>/<total> <name> ms=<dt> hb=<dhb>` to unbuffered `stderr` (`set_option stderrAsMessages false`) after every declaration.
- **Self-contained `Alias29Check28B` triad** (0 excluded tables, `23.34` GiB Linux baseline):
  - `Carbon2Check28BSyncTC` (`set_option Elab.async false`)
  - `Carbon2Check28BSkipTC` (`set_option debug.skipKernelTC true`)
  - `Carbon2Check28BReplay` (`#eval Carbon2Replay.replayModules #[`Carbon2Check28BSkipTC]`)
- **`HighStep9` + `HighStepU64` + 3-module combined replay** (uses queue's `Uniform2754PairedHighRun`, `38.9` GB and `33.6` GB Linux baselines):
  - `Carbon2Step9SyncTC` (`set_option Elab.async false`)
  - `Carbon2Step9SkipTC` (`set_option debug.skipKernelTC true`)
  - `Carbon2Step9Replay` (`#eval Carbon2Replay.replayModules #[`Carbon2Step9SkipTC]`)
  - `Carbon2StepU64SkipTC` (`set_option debug.skipKernelTC true`)
  - `Carbon2CombinedReplay` (`#eval Carbon2Replay.replayModules #[`Carbon2Step9SkipTC, `Carbon2StepU64SkipTC, `Carbon2Check28BSkipTC]`)

### Exact Linux VM Run Protocol and Decision Matrix

Run with `UNIFORM_LEAN_THREADS=1` (`lean -j1`) under the 24,000 MiB zero-swap cgroup (and repeat with `-M 40000` only for any target SIGKILLed at 24 GiB so we record its true peak RSS):

1. `lake env python3 tools/build.py --timings Carbon2Check28BSyncTC`
2. `lake env python3 tools/build.py --timings Carbon2Check28BReplay` *(compiles `Carbon2ReplayHarness` + `Carbon2Check28BSkipTC` first, then replays all `Check28B` defs/theorems/`_proof_1`s sequentially)*
3. `lake env python3 tools/build.py --timings Carbon2Step9SyncTC`
4. `lake env python3 tools/build.py --timings Carbon2Step9Replay`
5. `lake env python3 tools/build.py --timings Carbon2CombinedReplay` *(replays `Step9 + StepU64 + Check28B` — `97.6` GB sum of individual Linux peaks — sequentially into **one** `Kernel.Environment`)*
6. *(Diagnostic only if Step 4 or Step 5 exceeds 24 GiB)*: Re-run the `Carbon2Step9Replay` `lean` command once with `MIMALLOC_PURGE_DELAY=0` to separate H2a (unpurged free `mimalloc` slices) from H2b (page fragmentation pinned by `ConstMap` allocations).

| Outcome | `Step9SyncTC` | `Step9Replay` | `CombinedReplay` (`97.6` GB sum) | Confirmed Mechanism & Immediate Action |
| :--- | :---: | :---: | :---: | :--- |
| **A (H1 pure)** | `8.5–12.0` GB | `8.5–12.5` GB | `9.5–14.5` GB (PASS $< 24$ GiB) | `Elab.async` + `wait_for` worker spawning causes 100% of accumulation. **Comparator replay is safe.** Add `set_option Elab.async false` to heavy packed files (or `skipKernelTC` during build); pack freely up to `850–950` entries under 2-worker `< 24` GiB budget. |
| **B (H1 + mild H2)** | `12.0–18.0` GB | `12.0–18.0` GB | `18.0–26.0` GB | Sequential replay retains `~0.1–0.25` GB per heavy module. Measure per-stage retention slope from `C2_REPLAY` logs and bound total full-closure replay peak before relying on `skipKernelTC`. |
| **C (H2 dominant)** | `25.0–38.9` GB (OOM) | `25.0–38.9` GB (OOM) | OOM (`> 24` GiB) | **Single-thread kernel replay accumulates on Linux.** File splitting and `skipKernelTC` **cannot** save `comparator`! Must refactor heavy `decide +kernel` stages (`Step9`, `StepU64`, `Check26B–28B`, etc.) to cut intermediate kernel allocation volume (shared intermediate checkpoints / smaller `R^d` steps). |

---

## 5. Linux Per-File Launch Cost Model and Calibration

### Reconciling the Three Existing Repo Measurements

Existing notes appeared to disagree by `6×` on per-file launch cost because they measured three different regimes:

1. **Non-Mathlib leaf modules (`NonceMathQueue2752.md`, measured)**: Small files (`\le 4` KiB) outside the Mathlib closure average **`0.94` CPU s/file** (`0.28` s user + `0.66` s sys).
2. **4-worker queue medians on Mathlib-importing modules (`NonceTimeSplit2752.md`, `NonceMathQueue2752.md`, measured)**: Small files reaching Mathlib (`~6` GB of `.olean`s) averaged **`9.40–10.85` CPU s/file** (`3.00–3.59` s user + `6.40–7.12` s sys) under 4 concurrent workers, and **`~7.0` s warm wall/file** on the Linux VM (`build-quirks.md`, measured).
3. **Controlled 1-worker merge A/B (`NonceFreshTiming2752.md`, measured)**: Rebuilding the 17 `orig003` modules standalone took `97.93` CPU s total — only **`3.73` CPU s/file** above clipped body time (vs `9.40` s predicted by the 4-worker queue fit). Merging all 17 files into 1 file (`B003`, eliminating 16 launches) cut startup user+sys CPU by **`55.37` CPU s (`3.46` CPU s/eliminated launch, measured)**, **but increased body elaboration/kernel CPU by `+27.85` CPU s**, yielding a net measured saving of only **`27.52 / 16 = 1.72` CPU s (`1.31` wall s at 1 worker) per eliminated launch** while increasing peak RSS by **`+2.59` GB** (`4.33 -> 6.92` GB, measured).

### Closed-Form Decomposition

For a packed file $f$ with transitive import closure $G(f)$ (`|M(G)|` transitive `.olean` files, `|C(G)|` transitive constants) and body declarations $B(f)$:

$$T_{\text{CPU}}(f) = T_{\text{exec}} + \underbrace{\beta_{\text{sys}}(w)\,|M(G)|}_{T_{\text{mmap+faults}}} + \underbrace{\beta_{\text{user}}\,|C(G)|}_{T_{\text{reloc+finalizeImport}}} + T_{\text{body}}(B, |C(G)|).$$

- **$T_{\text{mmap+faults}}$ (`sys` time)**: Opening and `mmap`-ing `3,000–5,500` `.olean` files plus taking minor page-table faults on touched compacted-region pages costs `0.6–2.2` s `sys` at $w = 1$ worker, rising `1.5–2.8×` at $w = 2\text{--}4$ concurrent workers due to kernel `mmap_lock` / VMA / L3+DRAM page-table contention (explaining why the 4-worker queue saw `6.40–7.12` s `sys` while 1-worker `orig003` saw `~2.1` s `sys`).
- **$T_{\text{reloc+finalizeImport}}$ (`user` time)**: Constructing the initial `ConstMap` and merging `EnvExtension` entries scales linearly with `|C(G)|`: `~0.25` s without Mathlib vs `1.4–3.2` s with full Mathlib + `VCVio` + `RiscvZkvm`.
- **Why merging inflated $T_{\text{body}}$ in `B003` (`+27.85` s measured)**:
  1. Merging $k$ modules widens the header to $\bigcup_{j=1}^k G(f_j)$, paying the union import closure before the first line of code.
  2. Every added declaration enlarges the local `Environment` / `AuxLemmas` / elaborator caches seen by later sections in the same file, and under `Elab.async = true` overlaps $k\times$ more concurrent tasks in `mimalloc` (`+2.59` GB RSS in `B003`).

### Quantitative Launch Savings on the 2-CPU Venue (`36,000` s Gate)

Under 2-CPU `--parallel` venue execution, eliminating one Mathlib-importing file launch saves:

- **With kernel TC active and `Elab.async = true`**: **`1.5–2.8` CPU s (`0.75–1.6` wall s on 2 CPUs)** per eliminated file (estimated from `1.72` CPU s measured at 1 worker in `B003`, adjusted for 2-CPU `sys` contention).
- **With `Elab.async = false` (or `debug.skipKernelTC = true` on packed reader chains, where body CPU is tiny and async heap churn disappears)**: **`3.2–6.0` CPU s (`1.6–3.2` wall s on 2 CPUs)** per eliminated file (estimated from `3.46` CPU s pure startup measured in `B003` up to `~7.0` s warm Linux VM startup).

Across the relevant packing range (`950` entries down to `600` entries, $\Delta F = 350$ eliminated launches):

- **Total launch saving from aggressive packing (`950 -> 600` entries)**: **`525–2,100` CPU s (`260–1,120` wall s on 2 CPUs, estimated)** — i.e., **only `0.7%–3.1%` of the `36,000` wall s venue limit**.
- **Strategic conclusion**: Launch time will **never** threaten the `36,000` s budget (`997` files $\times$ even `3.5` wall s/file on 2 CPUs is `< 3,500` wall s total startup, $< 10\%$ of `36,000` s), whereas exceeding `24` GiB by even `1` MiB is an **instant `SIGKILL`**. Therefore **`ReaderPack41` should use most of the `997`-helper-file budget (`~850–960` files) to minimize per-process memory and avoid cross-family import widening**, rather than packing aggressively down to `500–600` files for a `< 1,000` s wall saving.

### Clean 2-CPU Linux VM Launch Calibration (Run After Replay Probes)

To lock down the exact 2-CPU constants $\beta_{\text{sys}}(2)$ and $\beta_{\text{user}}$ on the Linux VM in `< 3` minutes total wall time without guesswork:

1. Time 10 warm builds (`--parallel`, 2 workers vs 1 worker) of a 1-line module importing only `Init` (`|M|` small), a 1-line module importing `Alias29Host` (non-Mathlib proof closure, `154` modules), and a 1-line module importing `ShrincsGolf` (`Mathlib + VCVio + RiscvZkvm` closure).
2. Compare `16` separate `ReaderPack` slices vs `1` merged `16`-slice module under `set_option Elab.async false` at `--parallel` (2 workers) to measure the net 2-CPU wall s/file and peak concurrent RSS sum directly.

---

## 6. Conditional `ReaderPack41` Packing Roadmap (Priority 3 Preview)

Once the 5 commands on `bramcohen/carbon-2-replay-probe` (`ee7dbf5257bd9f162d8c25beaeca1bb2f04d2ef8`) return from the Linux VM:

- **If Outcome A (`CombinedReplay < 24` GiB and `Step9SyncTC < 14` GiB)**:
  1. Emit `set_option Elab.async false` at the top of every packed multi-theorem kernel/reader module so 2-worker build RSS cannot exceed `2 × M_single_sync < 24` GiB (`< 11.5` GiB per worker target, leaving `1` GiB safety margin for Python driver + page tables).
  2. Partition the ~24,600 modules into `~900–960` flat helper files grouped strictly by **identical or nested import-closure strata** (never merging non-Mathlib integer/reader modules with Mathlib/zkVM modules, saving **`2.5–5.0` CPU s/file estimated** vs cross-stratum packing) and isolating the top heavy kernel modules (`HighStep9`, `HighStepU64`, `Alias29Check26B–28B`, and top reader stages) so two `> 11.5` GiB modules can never co-schedule or exceed `11.5` GiB solo.
- **If Outcome C (`Step9Replay` or `CombinedReplay` OOMs at `24` GiB)**:
  1. File packing and `skipKernelTC` **cannot** rescue `comparator` replay.
  2. Immediately coordinate with `carbon-1` and `primary` to quantify from the `C2_REPLAY` per-declaration slope how many total `decide +kernel` cells can execute across the entire exported proof DAG before `comparator` hits `22` GiB, and factor the heavy `runHit` / `Tree.test` reductions so intermediate bignum states are shared rather than recomputed across dozens of monolithic `Eq.refl true` kernel proofs.
