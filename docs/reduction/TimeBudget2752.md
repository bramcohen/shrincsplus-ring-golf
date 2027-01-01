# Phase time budget and ranked cut list at 2,752 bytes

Base revision: `origin/main` at `9a38d48909dbdc541d6ea124a7cae6cdebba8eae`, cross-checked against `finalassembly_closure_01f2b8d812.txt` (the 54 MB base closure) and the 126 MB 22-input candidate union.

## 1. Venue time gate and the three-phase equation

The competition verifier (`verifier/verify.py`) executes `lake env comparator comparator.json` inside **one** Linux `systemd` cgroup v2 unit pinned to **2 CPUs** (`CPUAffinity`), **24 GiB** hard RAM (`MemoryMax = 25,769,803,776 B`), **zero swap** (`MemorySwapMax = 0`) and **`RuntimeMaxSec = 36,000` wall seconds** (10 hours). Trusted package caches (`Mathlib`, `VCVio`, `RiscvZkvm`) are built during setup outside the timed unit. Inside the unit, all three phases share the single 36,000 s clock:

1. **Build (2 CPUs, parallel across independent modules and intra-module tasks):** `lake build ShrincsGolf.Challenge` and `lake build Solution`.
2. **Export (1 CPU, serial):** `lean4export` on the Challenge and Solution environments.
3. **Comparator replay (1 CPU, serial):** statement check, axiom check and fresh single-threaded Lean kernel replay (`env.replay constMap`) of every declaration in the Solution export closure.

Decompose the candidate's single-thread Linux VM CPU work into:

* $E$: elaboration, tactic search, `.olean` decoding and VM `eval%` evaluation (runs in Build only);
* $L(P)$: per-process startup and `.olean` memory-mapping overhead across $P \le 997$ packaged helper launches (runs in Build only);
* $I_{\mathrm{idle}}$: 2-CPU scheduling idle CPU-seconds caused by critical-path serialization and exclusive $>10\text{ GiB}$ worker slots;
* $K$: single-threaded kernel type-checking CPU-seconds, dominated by `decide +kernel` and `Eq.refl` WHNF reductions;
* $X$: serial `lean4export` wall seconds;
* $R$: serial comparator replay wall seconds, $R = \alpha_R K + R_{\mathrm{elab}}$, where $\alpha_R \approx 0.96\text{--}1.05$ relative to **true single-threaded** kernel CPU on `decide +kernel` proofs (see §2.5 for the flagged sensitivity when build logs report multi-threaded wall/task seconds instead of single-threaded CPU) and $R_{\mathrm{elab}}$ is kernel replay of ordinary tactic-elaborated proof terms.

Without `set_option debug.skipKernelTC true`, kernel work $K$ executes **twice**—once across 2 CPUs during `lake build` and a second time on 1 CPU during `comparator` replay:

$$\mathrm{Wall}_{\mathrm{plain}} \approx \frac{E + L(P) + K + I_{\mathrm{idle}}}{2} + X + (\alpha_R K + R_{\mathrm{elab}}) \approx \frac{E + L(P) + I_{\mathrm{idle}}}{2} + X + R_{\mathrm{elab}} + 1.5\,K.$$

With `set_option debug.skipKernelTC true` inserted at submission packaging (`KTC`), `lake build` skips kernel checking of declarations while `comparator` still checks the entire exported environment in a fresh single-threaded kernel:

$$\mathrm{Wall}_{\mathrm{KTC}} \approx \frac{E + L'(P) + I'_{\mathrm{idle}}}{2} + X + (\alpha_R K + R_{\mathrm{elab}}) \approx \frac{E + L'(P) + I'_{\mathrm{idle}}}{2} + X + R_{\mathrm{elab}} + 1.0\,K.$$

Two immediate consequences govern the cut list:

1. **`skipKernelTC` cannot reduce serial replay $R$.** Even if 2-CPU build time fell to zero, any submission with $R > 35,000\text{ s}$ fails the 36,000 s gate inside single-threaded comparator replay alone.
2. **Kernel seconds dominate wall seconds 2:1 over elaboration seconds.** Under `KTC`, removing $1\text{ CPU s}$ of single-threaded kernel work $K$ saves $\approx 1.0\text{ wall s}$ (and $\approx 1.5\text{ wall s}$ without `KTC`), whereas removing $1\text{ CPU s}$ of elaboration or launch work $E + L(P)$ saves $\approx 0.5\text{ wall s}$.

---

## 2. Measured anchors, reconciled phase ledger, and replay sensitivity

### 2.1 What is measured (versus estimated)

Every figure in §2.3–§4 derived from loop models or cross-machine scaling is explicitly marked **estimated**; only direct Linux VM / contest runner timings, macOS queue logs, and exact `src/` byte counts on `origin/main` are **measured**:

| Anchor | Environment | Measured result | Source |
|---|---|---|---|
| Old leader (`be1a028`, 2,803 B, with `skipKernelTC`) | Linux arm64 VM, 2 CPUs, 24 GiB cgroup | **7,673 s** build + **171 s** (2 exports, 2.2% of build) + **13,615 s** replay = **21,459 wall s**; cgroup peak **14.79 GiB** (comparator RSS 11.9 GiB) | Linux verifier harness; `build-quirks.md` |
| Contest runner vs local arm64 VM (`be1a028` / 2,803 B PRs) | Official x86\_64 runner vs local arm64 VM | Official wall **16,860–19,500 s** = **0.79–0.91×** local arm64 VM (`21,459 s`); ~15% run-to-run spread | Contest PR benchmark logs |
| Ring `SolutionOfCover` (`00aa1b98`, 203 tactic-heavy modules, plain) | Linux arm64 VM, 2 CPUs, 24 GiB cgroup | **796 wall s** build (**1,542 CPU s**) + **60 s** (2 exports, 3.9% of build CPU) + **599 s** replay ($R / \text{build CPU} = 0.39$); peak **7.89 GiB** | Linux verifier harness |
| Single-slice kernel module (`MergeReplay16_6`, 25 theorems) | macOS 1-thread vs Linux VM 1-thread & comparator | macOS `217 s`; Linux 1-thread build **`265 s`** ($1.22\times$ macOS); Linux export **`14 s`** (5.3%); Linux comparator replay **`256 s`** ($\alpha_R = 256/265 = 0.966$) | Calibration run |
| **`Alias29Check28B` (`M2` probe, 65 `q28*` subtree theorems)** | **Linux arm64 VM (`lake build` vs 1-CPU replay)** | **`290 s` async build CPU vs `2,076 s` single-threaded sequential kernel replay (`7.16×` async log!) at `4.1 GiB` replay peak RSS** (vs `23.34 GiB` full parallel build RSS) | **Linux VM `M2` probe (completed)** |
| `skipKernelTC` on 17 `High` + `Load` pairs | macOS paired processes | `High` (10): CPU **2,392 → 1,306 s** ($-45.4\%$), RSS **12.5 → 6.6 GB**; `Load` (7): wall **3,395 → 1,090 s** ($-67.9\%$), CPU **2,681 → 1,045 s** ($-61.0\%$), RSS **13.9 → 7.0 GB** | `KernelPairForecast2752.md` |
| `skipKernelTC` on 3 merged pilot bundles (`B003`, `B009`, `B032`) | macOS queue paired controls (`W22.I22`) | Kernel-heavy `B003`: **103.73 → 5.05 CPU s** ($95.1\%$ kernel); `B009`: **529.90 → 5.98 CPU s** ($98.9\%$ kernel); tactic-heavy `B032`: **57.67 → 70.42 CPU s** ($\approx 0\text{--}5\%$ kernel, noise-dominated) | `NonceFreshTiming2752.md` |
| Module consolidation (`orig003` 17 files → `B003` 1 bundle) | macOS queue paired control | Gross CPU **131.25 → 103.73 s** (**$-1.72\text{ CPU s}$** per eliminated launch, measured); process RSS $+2.59\text{ GB}$ | `FullScope2752.md` |
| Linux vs macOS import throughput & RSS | Linux VM vs macOS host | Linux 8-way warm `import Mathlib`: **~7 s** each (61 modules/min vs macOS 0.15 loads/s). Linux RSS is **2.6–6.8×** macOS RSS (`PairedHighStep9`: **37.98 GiB** Linux OOM vs 5.7 GB macOS; `Alias29Check28B`: **23.34 GiB** build vs 6.3 GB macOS) | `LinuxMemory2752.md`; `build-quirks.md` |
| `FinalPProduct` partial queue build (`capsplit3`) | macOS queue | **588** surviving 33-cell Product runs = **82,506.79 CPU s** (`80,779.62 s` in `C1a`–`C1e` buckets + shared support; excludes `Cell10_16` steps and failed `ScalarCellsC/E` at `16.78 GB`). Plus **67** timed 7-unchosen-cell files = **`8,669.36 CPU s`** (`89,448.98 s` across 655 timed Product files; full 651-row `capsplit3` = `125,184` serial s) | `ProductRedesign2752.md`; `ProductBatch2752.md` |

### 2.2 Reconciling the `250,210 s` forecast with the `116,200–172,100 s` Baseline B

`StepCensus2752.md` / `FullScope2752.md` reported a central forecast of **250,210 wall s** (`323,710 CPU s`). Removing its two uncalibrated model inflations yields the calibrated pre-cut **Baseline B** (`116,200–172,100 wall s` on the 33-cell + `LC` 126 MB union with `KTC` active):

1. **Export inflation ($-71,600\text{ to }-73,100\text{ wall s}$):** `FullScope2752.md` priced export at $0.30\,T = 74,702\text{ serial s}$. Every measured `lean4export` run (`171 s` on leader `be1a028`, `60 s` on `SolutionOfCover`, `14 s` on `MergeReplay16_6`) is **2–5.3%** of compute because `decide +kernel` exports a tiny proof term (`of_decide_eq_true (Eq.refl true)`) rather than a reduction trace; only literal `eval%` / hex bank ASTs enlarge the export stream. Calibrated pre-cut export is **1,600–3,100 wall s** (estimated).
2. **Per-file launch inflation ($-23,000\text{ to }-28,000\text{ build wall s}$):** `FullScope2752.md` added $9.40\,N - 1.72(N - P) = 72,245\text{ CPU s}$ ($N = 9,277$, $P = 580$) above clipped bodies. On the `orig003` control itself, `9.40 N` predicted `159.80 s` above clipped body against `63.33 s` observed ($2.52\times$ over-prediction). On Linux (`~7–14 CPU s` warm import cost per bundled process across $P \approx 850\text{--}957$ pre-consolidation helpers, plus 2-CPU exclusive-slot idle on $>10\text{ GiB}$ workers), total helper launch and slot-idle overhead in Baseline B is **5,400–8,200 build wall s** (Row 8 of §2.4, estimated).

### 2.3 Phase budget: pre-cut baselines, sum of cuts `C1`–`C7`, and post-cut target

All wall times below are **estimated** on the **2-CPU Linux arm64 VM verifier scale** ($1.0\times$ local arm64 VM, where official x86\_64 measured $0.79\text{--}0.91\times$ on `be1a028`). Baseline B starts from the **33-cell + `LC` 126 MB union** (`Part 0`'s 7 unchosen Product cells on 40-cell `main` are accounted separately in §2.4 and `C1` below so they are never double-counted). Every phase column satisfies **$\text{Baseline B} - \sum_{i=1}^{7} C_i = \text{Post-cut target}$** identically at both endpoints and at the central midpoint:

| Phase (inside 36,000 s unit) | Baseline A: full kernel in build (est.) | Baseline B: `KTC` (`skipKernelTC` at packaging, est.) | Cumulative savings of Cuts `C1`–`C7` (est.) | Post-cut target (`KTC` + `C1`–`C7`, est.) | Basis |
|---|---:|---:|---:|---:|---|
| **1. Build wall (2 CPUs)** | 71,000–106,000 s | **16,400–26,200 s** | **$-8,650\text{ to }-14,350\text{ s}$** | **7,750–11,850 s** | Pure body elab/eval% (`11.0k–18.0k s` $\to$ `5.45k–8.55k s`) + helper launch/slot idle (`5.4k–8.2k s` $\to$ `2.3k–3.3k s`); compare `be1a028` `7,673 s` |
| **2. Export wall (1 CPU)** | 1,600–3,100 s | **1,600–3,100 s** | **$-1,200\text{ to }-2,200\text{ s}$** | **400–900 s** | Drops as `rawRad`, `valT`, `RetainedFrontBound`, `C12` & `D1` literal ASTs shrink by `13.2–29.8 MB` |
| **3. Serial replay wall (1 CPU)** | 98,200–142,800 s | **98,200–142,800 s** | **$-87,000\text{ to }-123,800\text{ s}$** | **11,200–19,000 s** | Single-threaded kernel replay $R = \alpha_R K + R_{\mathrm{elab}}$ ($\alpha_R \approx 1.0\times$); untouched by `KTC`, cut directly by `C1`–`C6` |
| **Total unit wall time** | **170,800–251,900 s** | **116,200–172,100 s** | **$-96,850\text{ to }-140,350\text{ s}$** | **19,350–31,750 s** | **Exact central post-cut: `25,550 s`** (`9,800 + 650 + 15,100`) |
| **Margin to 36,000 s gate** | $-134,800\text{ to }-215,900\text{ s}$ | $-80,200\text{ to }-136,100\text{ s}$ | $+96,850\text{ to }+140,350\text{ s}$ | **$+4,250\text{ to }+16,650\text{ s}$** | **Exact central margin: `+10,450 s` (`2.90 h`)** |

### 2.4 Non-overlapping family decomposition of Baseline B (`116,200–172,100 wall s`)

Rows 1–7 hold each family's **pure body elaboration / `eval%` 2-CPU build time (`B`)**, **1-CPU export share (`X`)**, and **1-CPU serial kernel replay (`R`)**; Row 8 holds **all** per-process helper launch, `Mathlib` `.olean` memory-mapping, and $>10\text{ GiB}$ 2-CPU slot-idle build wall time across the union so launch savings (`C7`) never overlap body/import savings (`C1`–`C6`). Every row explicitly names its closure side (`54 MB base 01f2b8d812` vs `+72 MB 22-input supplier`):

| # | Workload family | Closure side (of 126 MB union) | Pre-cut Build $B$ (2 CPUs, est. s) | Pre-cut Export $X$ (1 CPU, est. s) | Pre-cut Replay $R$ (1 CPU, est. s) | Mapped cut & post-cut residual ($B + X + R$, est. s) | Evidence status |
|---:|---|---|---:|---:|---:|---|---|
| **1** | `FinalPProduct` (33 chosen cells + `Cell10_16` + `ScalarCellsC/E` + `Rank`/`FullLow`/`GBank`) | **54 MB base (`01f2b8d812`)** | 3,300–5,700 | 600–1,200 | **51,600–74,000** | Cut by **`C1`** (`ProductRedesign2752`); residual **`6,000–10,600 s`** (`1.1k–1.9k` $B$ + `0.1k–0.3k` $X$ + `4.8k–8.4k` $R$) | **Measured** `82,507` macOS CPU s on 588 modules (`capsplit3`), $+5,300\text{ s}$ `10_16` & `C/E`; phase split **estimated** |
| *(0)* | *(Excluded from 33-cell Baseline B above: 7 unchosen Product cells on 40-cell `main`, 98 files)* | *(54 MB base `01f2b8d812`)* | *(350–750)* | *(50–150)* | *(7,200–10,600)* | *Retired by **`Part 0`** (`7,600–11,500 s`, `-1,560,719 B` measured) $\to$ **`0 s`** residual* | **Measured** `8,669.36` CPU s on 67 files (+31 cached) & `1,560,719 B` on `main`; VM wall **estimated** |
| **2** | Legacy `Uniform2754Load15..21` & `route21` corollaries (`LC`, 111 modules + 20 surgical edits) | **54 MB base (`01f2b8d812`)** | 900–1,300 | 100–200 | **18,000–24,000** | Cut 100% by **`C2`** (`ReaderLoadCut2752`); residual **`0 s`** | **Measured** `24,824` gross / `24,214` clipped macOS CPU s & 61–100% `Load` kernel share; VM split **estimated** |
| **3** | `Alias29Check` (`Check01..28`, `220` files = `880,082 B`, `110` `*B..F` stage trees) | **54 MB base (`01f2b8d812`)** | 550–850 | 90–150 | **9,200–13,400** | Cut by **`C3`** (`Alias29CheckFast2752`); residual **`800–1,950 s`** (`150–290` $B$ + `40–60` $X$ + `600–1,600` $R$) | **Measured** `10,497` clipped macOS CPU s (`83/110` files), `880,082 B`, & `2,076 s` `Check28B` VM replay; total **estimated** |
| **4** | `Late` + `IncompleteD1` (56–60 `D1` lanes, `LateDirect`, 12-cell `Late` close) | **+72 MB 22-input supplier** | 400–700 | 90–190 | **5,900–9,100** | Cut by **`C4`** (`A56`/`D1Schedule` + `6.3`); residual **`1,390–2,190 s`** (`250–410` $B$ + `40–80` $X$ + `1.1k–1.7k` $R$) | **Measured** `~180 s/lane` (`AreaBlocks2752`) + `2,489 s` `LateDirect`; total **estimated** |
| **5** | `Heavy` + `Retained` (`RetainedArithmetic` 20 base files; `RetainedFrontBound`, `Heavy` H1–H3, compact `Walk`) | **54 MB base + +72 MB supplier** | 1,700–2,900 | 360–700 | **5,600–9,200** | Cut by **`C5`** (`FrontMass`/`FrontRound` + `ImplicitSweep`); residual **`2,160–3,300 s`** (`500–740` $B$ + `60–160` $X$ + `1.6k–2.4k` $R$) | **Measured** `7,200` CPU s `RetainedArithmetic`; `Heavy` & compact `Walk` **estimated** *(dense `64,453 s` Walk proxy excluded)* |
| **6** | `PairedHigh`/`Low` + `Rim` + `Interior` (`319` base `PairedHigh*` = `366,042 B`; `C12` tables; `Rim`/`EndExact78`; `Interior`) | **54 MB base + +72 MB supplier** | 1,250–2,250 | 280–520 | **6,400–10,600** | Cut by **`C6`** (`PairedHighFast2752` + `C12` + `Interior`/`Rim` pool); residual **`2,230–3,470 s`** (`550–910` $B$ + `80–160` $X$ + `1.6k–2.4k` $R$) | **Measured** `366,042 B` `PairedHigh*`, `37.98 GiB` `Step9` OOM, `3,481 s` partial `C12`, `5,518 s` partial `Rim`; total **estimated** |
| **7** | `Signer` + `Verifier` + `Reader` + `Nonce` + joint assembly tactic proofs | **54 MB base + +72 MB supplier** | 2,900–4,300 | 80–140 | **1,500–2,500** | Uncut by `C1`–`C6` (launch share in Row 8); residual **`4,480–6,940 s`** (`2.9k–4.3k` $B$ + `80–140` $X$ + `1.5k–2.5k` $R$) | **Measured** `1,941` CPU s on 81 `Verifier` files & `SolutionOfCover` `R/\text{CPU}=0.39$; total **estimated** |
| **8** | Packaged helper launches, `Mathlib` `.olean` mmap & $>10\text{ GiB}$ 2-CPU slot idle ($P \approx 850\text{--}957$) | **126 MB union (build-only)** | 5,400–8,200 | 0 | **0** | Cut by **`C7`** ($\le 600$ helpers $<10\text{ GiB}$ + 7 `Mathlib` root cuts); residual **`2,300–3,300 s`** (`B` only) | **Measured** `~7 s` warm Linux `Mathlib` load & `-1.72 CPU s/file` (`orig003`$\to$`B003`); total **estimated** |
| **Sum** | **Baseline B total (`Rows 1–8`, ex-`Part 0`)** | **126 MB 22-input union** | **16,400–26,200** | **1,600–3,100** | **98,200–142,800** | **Total pre-cut `116,200–172,100 s` $\to$ Post-cut `19,350–31,750 s`** | Every column sums identically to §2.3 & §3 |

*Note on ex-`LC` integration roots:* If `LC` (Row 2) is already disconnected in a candidate root, omit Row 2 and `C2`: starting from the ex-`LC` Baseline B (`97,200–146,600 wall s`: `15,500–24,900` $B$ + `1,500–2,900` $X$ + `80,200–118,800` $R$) and applying `C1, C3–C7` (`-77,850 to -114,850 wall s`) lands on the **identical** post-cut target (`19,350–31,750 wall s`). Conversely, starting from 40-cell `origin/main` adds Row `(0)` (`+7,600–11,500 wall s`), which `Part 0` removes completely (`0 s` net change to the post-cut destination).

### 2.5 Flagged sensitivity: sequential 1-CPU kernel replay versus async build logs

On `MergeReplay16_6` (25 theorems, run single-threaded), Linux 1-CPU `comparator` replay (`256 s`) matched 1-thread `lake build` (`265 s`) at $\alpha_R = 0.966\times$. However, the completed **`M2` Linux VM probe on `Alias29Check28B`** (65 sibling `q28*` `decide +kernel` subtree theorems in one module) measured **`2,076 s` single-threaded sequential kernel replay at `4.1 GiB` peak RSS versus `290 s` async build CPU (`7.16×`)**. Two mechanisms drive $R / T_{\mathrm{build\_log}} > 1\times$ on multi-slice `decide +kernel` modules:

1. **Intra-module Lean `Task` parallelism and log accounting:** Within a single `.lean` file containing dozens of independent `theorem` declarations, `lean` evaluates theorem proofs concurrently across worker threads; any queue log reporting module wall time or primary-task clipped time under-counts total single-threaded kernel work by the intra-module concurrency factor.
2. **Fresh sequential replay (`env.replay constMap`) without elaborator caches:** `comparator` replays every exported constant sequentially on **1 pinned CPU**, re-reducing unfolded definitions whenever intermediate subtrees are not factored through shared value-level declarations.

Crucially, **`C1` (`ProductRedesign2752`), `C3` (`Alias29CheckFast2752`), and `C6` (`PairedHighFast2752`) directly attack this structural multiplier** in addition to cutting raw operation counts: they collapse `5,656` subtree theorems in `Alias29Check` to `~220` stage-bank theorems, collapse thousands of per-slice/per-lane `FinalPProduct` theorems to **one bank-equality theorem per layer**, and replace `PairedHigh`'s 24-slice `1.62`-Mbit `slab * forward` convolutions with `<620`-bit `scalarRunHit`. Pending the queued Linux VM measurements on **`c1cproto3`** (`bramcohen/carbon-1-product-c1c-proto` @ `203ee4a65da5ab53e19e2e0f8d90fe5ba73e7b28`) and **`slabproto1`** (`bramcohen/carbon-1-pairedhigh-slab-proto` @ `ca2f395755604cd7f4cdec7bc50497a406125319`), the table below flags the budget sensitivity to an effective replay multiplier $\alpha_{\mathrm{eff}} \ge 1.0\times$ on residual `decide +kernel` work ($K_{\mathrm{res}} = 9,700\text{--}16,500\text{ s}$, holding tactic replay $R_{\mathrm{elab}} = 1,500\text{--}2,500\text{ s}$ and Build+Export `8,150–12,750 s` fixed):

| Sensitivity scenario | Pre-cut Replay $R$ (1 CPU, est. s) | Post-cut Replay $R$ (1 CPU, est. s) | Post-cut Total unit wall (est. s) | Margin to `36,000 s` arm64 VM gate | Contingency trigger |
|---|---:|---:|---:|---:|---|
| **S0 · Main calibrated budget ($\alpha_{\mathrm{eff}} = 1.0\times$ single-thread $K$)** | 98,200–142,800 | **11,200–19,000** | **19,350–31,750** *(central `25,550`)* | **`+4,250 to +16,650 s`** *(central `+10,450`)* | None; clears 36,000 s across full range |
| **S1 · Moderate multi-slice log under-count ($\alpha_{\mathrm{eff}} = 1.5\times$ on kernel $K$)** | 146,500–213,000 | **16,050–27,250** | **24,200–40,000** *(central `32,100`)* | **`-4,000 to +11,800 s`** *(central `+3,900`; x86\_64 `0.85×`: `20.6k–34.0k`)* | Pull `C1d` `<4`-shift scalar path + `RetainedArithmetic` bank sharing (`-2.5k to -4.5k s`) |
| **S2 · Severe multi-slice amplification ($\alpha_{\mathrm{eff}} = 2.0\times$ on residual $K$; up to `7.16×` pre-cut `Check`)** | 210,000–340,000+ | **20,900–35,500** | **29,050–48,250** *(central `38,650`)* | **`-12,250 to +6,950 s`** *(central `-2,650`)* | Triggered if `c1cproto3` / `slabproto1` measure $\alpha_{\mathrm{eff}} > 1.4\times$: require `D1Schedule` full scalar close + `Rim`/`Retained` single-theorem bank fusion to push $K_{\mathrm{res}} < 8,000\text{ s}$ |

---

## 3. Ranked non-overlapping cut list (`C1`–`C7`)

**Strict non-overlapping identity with companion notes:**
* Row **`0 · KTC`** moves from **Baseline A** (`170,800–251,900 wall s`) to **Baseline B** (`116,200–172,100 wall s`). Rows **`C1`–`C7`** are mutually compatible cuts measured **against Baseline B**, so `KTC` and `C1`–`C7` never double-count removed kernel work.
* **`C1` IS [`ProductRedesign2752.md`](ProductRedesign2752.md)** (`C1a`–`C1e` on the 33 chosen cells; `Part 0` against 40-cell `main` shown separately; **alternative** to `ProductBatch2752` `PB` and `ReaderCombined2752` `PC`, never summed with `PB`/`PC`).
* **`C2` IS `ReaderLoadCut2752.md`** (`LC`).
* **`C3` IS [`Alias29CheckFast2752.md`](Alias29CheckFast2752.md)** (**alternative** to `CheckSparse2752.md`, never summed with `CheckSparse2752`).
* **`C6` CONTAINS [`PairedHighFast2752.md`](PairedHighFast2752.md)** (`3,000–5,700 s` replay, `-15,000 to -35,000 B`, and the `37.98 GiB` `Step9` OOM fix on the 54 MB base closure) **plus** the non-overlapping `C12` `PairedLow/High` table compaction and `Interior`/`Rim` pooling (`1,800–2,500 s` replay, `900–1,700 s` Build+Exp, `-1,540,000 to -4,500,000 B`); `PairedHighFast2752` is **never** added a second time on top of `C6`.
* IDs `C4`–`C6` are kept in stable `C4, C5, C6` numbering across all notes (all three lie in the `5,000–9,900 wall s` mid-tier band).

| ID | Closure side | Cut description & companion note | Wall s saved under `KTC` (est. range) | Phase split: Replay $\Delta R$ / Build $\Delta B$ / Exp $\Delta X$ (est. s) | Evidence basis (measured vs. estimated) | Raw source $\Delta$ bytes (range) | $\Delta\mu\text{G}$ |
|---|---|---|---:|---|---|---:|---:|
| **0 · `KTC`** | 126 MB union | Insert `set_option debug.skipKernelTC true` in packaged files only (keep full kernel checking in dev/queue) | **54,600–79,800** *(vs Baseline A; already in Baseline B)* | $0$ / $-54,600\text{ to }-79,800$ / $0$ | **Estimated** from **measured** 45–99% kernel shares (`KernelPairForecast2752`, `W22.I22`) | $+22,000\text{ to }+40,000$ *(est.)* | $0$ |
| **1 · `C1`** | **54 MB base (`01f2b8d812`)** | **`ProductRedesign2752` (`C1a`–`C1e` on 33 chosen cells)**: (`C1a`) width-share `j=5..11` & `cBank_4` across loads `12..25` (`-98` `StepC..F` files, excl. `StepG`); (`C1b`) 51-lane `cBank_3` with `checkCore3Top` (`-99` `StepB*` files) + $O(1)$ `fastRank`; (`C1c`) `noSentinel10` rounded-bank equality + 19-load `<2^76` `(k,x+y,h,w)` guard (**all `-33` `StepG` files**, prototyped in `c1cproto3`); (`C1d`) carry-free `W_rev(e)` (`<2^68`), `OfferBank`, demanded cores; (`C1e`) `eval%` `valTBank`/`radBank`, `selDiag` `cMatBank`, 2-module `CellCommonPure` split *(+`Part 0` vs 40-cell `main`: `+7,600–11,500 s`, `-1,555,000 to -1,560,719 B`)* | **49,500–70,300** *(57,100–81,800 incl. `Part 0` vs 40-cell `main`)* | $-46,800\text{ to }-65,600$ / $-2,200\text{ to }-3,800$ / $-500\text{ to }-900$ *(Build+Exp: `-2,700 to -4,700`)* | **Measured** `80,779.62 CPU s` (`capsplit3`), `870,954 B` (`C1a`), `782,573 B` (`C1b`), `1,089,965 B` (`C1c`), `3,949,483 B` (`C1e`), `1,560,719 B` (`Part 0`); loop counts & VM wall **estimated** | **$-6,210,000\text{ to }-6,655,000$** *(est. net; $-7.77\text{M to }-8.22\text{M}$ incl. `Part 0`)* | $0$ |
| **2 · `C2`** | **54 MB base (`01f2b8d812`)** | **`ReaderLoadCut2752` (`LC`)**: disconnect dead legacy `Uniform2754Load15..21` (`106` files) + `5` `ReplayVerified` modules and unused `funded21`/`threeOK` corollaries in `20` shared files | **19,000–25,500** *(0 if already omitted in root)* | $-18,000\text{ to }-24,000$ / $-900\text{ to }-1,300$ / $-100\text{ to }-200$ *(Build+Exp: `-1,000 to -1,500`)* | **Measured** `24,824 s` gross / `24,214 s` clipped macOS CPU & 61–100% `Load` kernel share; VM wall **estimated** | **$-634,000\text{ to }-887,000$** *(measured files + est. edits)* | $0$ |
| **3 · `C3`** | **54 MB base (`01f2b8d812`)** | **`Alias29CheckFast2752` (`C3`, replaces `CheckSparse2752`)**: trinomial + 7-scalar degree-6 `poly` (`35.05M` `584,641`-bit powers $\to 0$, $\le 79$-bit scalars), stage-0 `terminal` memo (`6.46M` $\to 10,488$), `StageItem` + lazy-guard `PrefixRec` (`19.20M` $\to 3.80M$ edges; `5,656` $\to \sim 220$ `decide +kernel` decls) | **9,050–12,450** *(up to `23.5k–42.6k` under `Check28B` `7.16×` sensitivity)* | $-8,600\text{ to }-11,800$ / $-400\text{ to }-560$ / $-50\text{ to }-90$ *(Build+Exp: `-450 to -650`)* | **Measured** `880,082 B` (`220` files), `10,496.72 s` (`83/110` files), & `2,076 s` `Check28B` VM replay; loop counts & post-cut wall/size **estimated** | **$-480,000\text{ to }-544,000$** *(est. net vs `880,082 B` measured)* | $0$ |
| **4 · `C4`** | **+72 MB 22-input supplier** | **`Late` / `IncompleteD1` direct area (`A56` / `D1Schedule2752`) + 12-cell pooled `Late` close (`6.3`)**: replace $56\times 180\text{ s}$ lane sweeps by direct scalar/area induction | **5,000–7,800** | $-4,800\text{ to }-7,400$ / $-150\text{ to }-290$ / $-50\text{ to }-110$ *(Build+Exp: `-200 to -400`)* | **Measured** `180 s/lane` (`AreaBlocks2752`) & `A56` rate (`SingleKernel2752`); VM wall & net bytes **estimated** | **$-1,500,000\text{ to }-2,670,000$** *(est. vs aligned D1 lists)* | $0$ |
| **5 · `C5`** | **54 MB base + +72 MB supplier** | **`Heavy` & `RetainedFrontBound` sieve compression (`G2` + `G4.1`)**: `FrontMass` + `FrontRound`, 2-pass shared front rates (`11.7.11`), and `ImplicitSweep` 239 brackets / `(13,33]` merge retiring the 14–17 MB `RetainedFrontBound` sieve cone | **5,500–9,500** | $-4,000\text{ to }-6,800$ / $-1,200\text{ to }-2,160$ / $-300\text{ to }-540$ *(Build+Exp: `-1,500 to -2,700`)* | **Measured** `7,200 s` `RetainedArithmetic` logs; `HeavyGateEstimate2752` & sieve retirement **estimated** | **$-2,500,000\text{ to }-14,000,000$** *(est.)* | $-0.01\text{ to }+0.05$ |
| **6 · `C6`** | **54 MB base + +72 MB supplier** | **`PairedHighFast2752` (`3,000–5,700 s` replay, `-15k to -35k B`, fixing `37.98 GiB` `Step9` OOM via `<620`-bit `claimPoly` + `stepH15`, prototyped in `slabproto1`, plus `Tile` `arrival`/`checkLocal` hoisting) + `C12` `replayQ`/`scheduled109` table compaction + `Interior`/`Rim` pooling (`W23.I6`, `W23.RR`)** | **5,700–9,900** | $-4,800\text{ to }-8,200$ / $-700\text{ to }-1,340$ / $-200\text{ to }-360$ *(Build+Exp: `-900 to -1,700`)* | **Measured** `366,042 B` `PairedHigh*`, `37.98 GiB` `Step9` OOM, `3,481 s` `C12`, `5,518 s` `Rim`; split & VM wall **estimated** | **$-1,555,000\text{ to }-4,535,000$** *(est.: `-15k..-35k` `PairedHighFast` + `-1.54M..-4.50M` `C12`/pool)* | $0$ |
| **7 · `C7`** | **126 MB union (build-only)** | **Bundle consolidation ($P \approx 850\text{--}957 \to \le 600$ helpers, Linux RSS $<10\text{ GiB}$/worker removing 2-CPU exclusive-slot stalls) + narrow 7 `import Mathlib` roots (`W22.I3`)** *(disjoint from `C1e` `CellCommonPure`)* | **3,100–4,900** | $0$ / $-3,100\text{ to }-4,900$ / $0$ *(Build+Exp: `-3,100 to -4,900`)* | **Measured** `-1.72 CPU s/file` (`orig003`$\to$`B003`), `~7 s` Linux `Mathlib` load, & `3.8 CPU s/launch` (`W22.I15`); VM wall **estimated** | **$-350,000\text{ to }-530,000$** *(est. import header & wrapper reduction)* | $0$ |
| **Total (`C1`–`C7`)** | **126 MB union** | **Exact sum of mutually disjoint cuts `C1`–`C7` from Baseline B (`116,200–172,100 wall s`)** | **96,850–140,350** *(104,450–151,850 incl. `Part 0`)* | **$-87,000\text{ to }-123,800$** / **$-8,650\text{ to }-14,350$** / **$-1,200\text{ to }-2,200$** | **Post-cut total: `19,350–31,750 wall s` (central `25,550 s`) vs `36,000 s` cap** | **$-13,229,000\text{ to }-29,821,000$** *(`-14.78M to -31.38M` incl. `Part 0`)* | **$\le +0.05$** |

### Running wall-time balance at exact central midpoints (`Baseline B = 144,150 s`: `21,300 s` Build + `2,350 s` Export + `120,500 s` Replay)

Every row below subtracts the exact midpoint $(\text{low} + \text{high}) / 2$ of the corresponding row in the cut table above, with zero unbooked adjustments:

| Step applied | $\Delta B$ (s) | $\Delta X$ (s) | $\Delta R$ (s) | Build $B$ (2 CPUs, s) | Export $X$ (1 CPU, s) | Replay $R$ (1 CPU, s) | Total wall (s) | Margin to 36,000 s (s) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Baseline B (`KTC` active, 33-cell + `LC` union)** | — | — | — | 21,300 | 2,350 | 120,500 | **144,150** | $-108,150$ |
| After **`C1`** (`ProductRedesign2752` `C1a`–`C1e`, `-59,900 s`) | $-3,000$ | $-700$ | $-56,200$ | 18,300 | 1,650 | 64,300 | **84,250** | $-48,250$ |
| After **`C2`** (`ReaderLoadCut2752` `LC`, `-22,250 s`) | $-1,100$ | $-150$ | $-21,000$ | 17,200 | 1,500 | 43,300 | **62,000** | $-26,000$ |
| After **`C3`** (`Alias29CheckFast2752`, `-10,750 s`) | $-480$ | $-70$ | $-10,200$ | 16,720 | 1,430 | 33,100 | **51,250** | $-15,250$ |
| After **`C4`** (`Late` / `IncompleteD1` direct area + `6.3`, `-6,400 s`) | $-220$ | $-80$ | $-6,100$ | 16,500 | 1,350 | 27,000 | **44,850** | $-8,850$ |
| After **`C5`** (`Heavy` + `RetainedFrontBound` sieve cut, `-7,500 s`) | $-1,680$ | $-420$ | $-5,400$ | 14,820 | 930 | 21,600 | **37,350** | $-1,350$ |
| After **`C6`** (`PairedHighFast2752` + `C12` + `Interior`/`Rim`, `-7,800 s`) | $-1,020$ | $-280$ | $-6,500$ | 13,800 | 650 | 15,100 | **29,550** | **$+6,450$** |
| After **`C7`** (Bundle consolidation $\le 600$ + 7 `Mathlib` roots, `-4,000 s`) | $-4,000$ | $0$ | $0$ | **9,800** | **650** | **15,100** | **25,550** *(range `19,350–31,750`)* | **$+10,450$** *(range `$+4,250\text{ to }+16,650$`)* |

---

## 4. Why `C1` ([`ProductRedesign2752.md`](ProductRedesign2752.md)) beats `PB`/`PC` as top item

The earlier `ProductBatch2752` (`PB`, `39,979 CPU s`) and `ReaderCombined2752` (`PC`, `30,452 CPU s`) proposals pack six cells into **62,208-bit** integers and require **2,705 kernel projection slices** (`648,152` transpositions) and `1.55–1.60 MB` of replacement slice files, leaving `G1` ~24,000–33,000 s above its 6,500 s budget.

As detailed and source-verified in [`ProductRedesign2752.md`](ProductRedesign2752.md) (reproducible via `python3 -I -B tools/replay_notes.py ProductRedesign2752`), five strictly local structure theorems require **zero multi-cell 62,208-bit integers** and **zero transpose slices**, while cutting 33-cell Product time by **`49,500–70,300 wall s` (estimated)** and raw source by **`-6.21 to -6.66 MB`** (`57,100–81,800 wall s` and `-7.77 to -8.22 MB` including `Part 0` against 40-cell `main`, all on the 54 MB `01f2b8d812` base closure):

1. **`C1a` — Exact width-sharing on `j = 5..11` and `cBank_4` across all 14 chosen shared loads `q ∈ {12..25}` (`11,200–15,500 wall s` est., `-870,954 to -930,000 B`; excl. `StepG`):**
   * `buildGuardBank q` (`j = 11`) does not take `u`; for `j ∈ {5..10}`, `shapeOf u j`, `alphaOf u j = (1, 1)`, and `mix = [(0, 1, 1)]` are independent of `u`; and `rawRad{q}_16` equals `rawRad{q}_32` bit-for-bit on **all `j ∈ {4..10}`** across all shared loads.
   * Re-exporting `bank11 .. bank5`, `cBank_4`, `cMeta_ok_4`, and `step_block_5..10` from `Cell{q}_16` deletes **`98` `u = 32` `StepC..F` files (`870,954 B` measured)** and trims `u = 32` `StepC1` to `j = 4` (`StepG` is booked solely in `C1c` so there is zero overlap).
   * *(Separately, **`Part 0`** retires the 7 unchosen Product cells `6_16..8_16, 9_32..11_32, 26_32` + `GBankQ7..8` + `RootCostV4*` and edits 16 in-closure consumers, deleting **`98` in-closure files = `1,560,719 B` measured** and **`7,600–11,500 wall s` estimated**.)*
2. **`C1b` — 51-lane `cBank_3` with Lean-checked `checkCore3Top` + $O(1)$ `fastRank` (`7,000–10,500 wall s` est., `-740,000 to -782,573 B`):**
   * Factoring `shift ∈ {0, 1, 2, 3}` out of `cBank_3` via a depth-13 51-lane `(top, H51)` bank (with `< 2^76` `checkCore3Top` ensuring zero lane carry spill) cuts `j = 3` contract work $4\times$ and deletes **`99` `StepB*` files (`782,573 B` measured)**; `fastRank` replaces the `74,382`-iteration `rankPair`/`unrankPair` scans in `CellTable.lean` by $O(1)$ triangular lookup tables.
3. **`C1c` — Sentinel-guarded (`noSentinel10`) constructive rounded-bank equality + 19-load `< 2^76` `(k, x+y, h, w)` guard (`16,300–21,300 wall s` est., `-1,010,000 to -1,075,000 B`; prototyped in `c1cproto3`):**
   * Proving once symbolically that `buildGuardBankFast` (checked `< 2^76` and lane-antitone across 19 loads, reducing guard arrival folds $287\times$: `3,240,864` $\to$ `11,286` estimated) and `roundPair (stepAccFast ...)` (under `noSentinel10 cBank` + `checkBankDenPos rSub`) preserve `< 2^76 < R144` well-formedness and imply `checkStepAt` deletes **all `33` `StepG.lean` files (`1,089,965 B` measured, `17,238.08 CPU s` measured on 32 cells)** and all 48-lane `checkStepFast` loops.
4. **`C1d` — Carry-free reverse shift polynomial `W_rev(e)` (`< 2^68`), `(k, x+y, h, w)` `OfferBank`, and demanded contract cores (`8,000–12,500 wall s` est., `-40,000 to +30,000 B`):**
   * Precomputing $W_{\mathrm{rev}}(e) = \sum_{(r,w)} w \cdot 2^{144(19-r)}$ once on the 5,138 `SharedEBank` edges (verified by `checkEBankTotW68 eBank = true`, ensuring $W_{\mathrm{rev}}(e) \cdot \text{lane} < 2^{68} \cdot 2^{76} = 2^{144}$ with zero carry into adjacent 144-bit lanes) cuts inner shift-multiply operations $10.4\times$ (`62.97M` $\to$ `6.03M` estimated), while `(k, x+y, h, w)` offer sharing cuts `rawOffers` $3.1\times$ (`376,365` $\to$ `121,539` estimated).
5. **`C1e` — `eval%` `valTBank`/`radBank` from `stack fullLow`, shared `cMatBank` via `selDiag`, and 2-module `CellCommonPure` split (`7,000–10,500 wall s` est., `-3,550,000 to -3,900,000 B`):**
   * Replaces **`2,568,924 B` measured** of `rawRad` hex literals (`33` `Cell*Defs.lean`) and **`1,380,559 B` measured** of `ScalarCellsA..E.lean` `valT` literals (**`3,949,483 B` measured** total, eliminating the `ScalarCellsC/E` `16.78 GB` OOM), and decouples pure-`Nat` `Step*` modules (`2` local imports) from `CellTableC`'s `3,672`-module / `105`-`Mathlib` import cone.

---

## 5. Status of Linux VM calibration probes and active Lean prototypes

1. **`M1` + `C1c`/`C1a`/`fastRank` head-to-head prototype (`c1cproto3`, IN FLIGHT in Linux VM):**
   * **Branch & SHA:** `bramcohen/carbon-1-product-c1c-proto` at `203ee4a65da5ab53e19e2e0f8d90fe5ba73e7b28`.
   * **Targets:** Fresh uncached baseline copies `Uniform2752FinalPProductCell12_{16,32}Step{G,C}Base` versus prototype `Uniform2752FinalPProductCell12C1cProto` (`C1c` + `C1a` + `fastRank`).
   * **Settles:** Exact Linux 2-CPU build time, peak RSS, `lean4export` time, and 1-CPU sequential `comparator` replay ratio $\alpha_{\mathrm{eff}}$ before and after `C1c` + `C1a` on load $q = 12$.
2. **`M2` — `Alias29Check28B` Linux `comparator` replay & memory probe (COMPLETED):**
   * **Measured result:** **`290 s` async build CPU vs `2,076 s` single-threaded sequential kernel replay (`7.16×`) at `4.1 GiB` replay peak RSS** (confirming that the earlier `23.34 GiB` full-build peak was parallel elaboration+kernel overlap resolved by `KTC`, while single-threaded sequential replay of `Check28B` alone costs `2,076 s`—motivating immediate Lean prototyping of [`Alias29CheckFast2752.md`](Alias29CheckFast2752.md) `C3`).
3. **`PairedHighStep9` `37.98 GiB` OOM fix & `C6` head-to-head prototype (`slabproto1`, IN FLIGHT in Linux VM):**
   * **Branch & SHA:** `bramcohen/carbon-1-pairedhigh-slab-proto` at `ca2f395755604cd7f4cdec7bc50497a406125319`.
   * **Targets:** `Uniform2754PairedHighStep9BridgeProto` (proving all 24 exact `Step9` `runHit` theorems via 0-Mathlib `<620`-bit `scalarRunHit`) and head-to-head `MediumStep9Base` versus `MediumStep9BridgeProto`.
   * **Settles:** Confirms `< 24 GiB` peak RSS and exact 1-CPU sequential replay speedup on `PairedHighStep9` and `MediumStep9` ([`PairedHighFast2752.md`](PairedHighFast2752.md)).
4. **`M3` — Tactic-heavy certificate field (`VerifierLimits2752`, 838 local modules, 69 external imports):**
   * **Target on `origin/main`:** `VerifierLimits2752` (plain vs `skipKernelTC` 2-CPU build, `lean4export`, and 1-CPU `comparator` replay), settling $R_{\mathrm{elab}} / \text{Build CPU}$ and Linux warm launch overhead on RISC-V verifier tactic proofs.

All measured `src/` byte inventories, non-overlapping phase sums, central running-balance rows, and replay-sensitivity scenarios in §§2–4 are verified deterministically by `docs/reduction/scripts/TimeBudget2752.py` (`python3 -I -B tools/replay_notes.py TimeBudget2752`).

