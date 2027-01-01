# Phase time budget and ranked cut list at 2,752 bytes

Base revision: `origin/main` at `5e2c5d845281487cd9c622ea60b59400da7938e4`.

## 1. Venue time gate and the three-phase equation

The competition verifier (`verifier/verify.py`) executes `lake env comparator comparator.json` inside **one** Linux `systemd` cgroup v2 unit pinned to **2 CPUs** (`CPUAffinity`), **24 GiB** hard RAM (`MemoryMax = 25,769,803,776 B`), **zero swap** (`MemorySwapMax = 0`) and **`RuntimeMaxSec = 36,000` wall seconds** (10 hours). Trusted package caches (`Mathlib`, `VCVio`, `RiscvZkvm`) are built during setup outside the timed unit. Inside the unit, all three phases share the single 36,000 s clock:

1. **Build (2 CPUs, parallel across independent modules):** `lake build ShrincsGolf.Challenge` and `lake build Solution`.
2. **Export (1 CPU, serial):** `lean4export` on the Challenge and Solution environments.
3. **Comparator replay (1 CPU, serial):** statement check, axiom check and fresh single-threaded Lean kernel replay (`env.replay constMap`) of every declaration in the Solution export closure.

Decompose the candidate's single-thread Linux VM CPU work into:

* $E$: elaboration, tactic search, `.olean` decoding and VM `eval%` evaluation (runs in Build only);
* $L(P)$: per-process startup and `.olean` memory-mapping overhead across $P \le 997$ packaged helper launches (runs in Build only);
* $I_{\mathrm{idle}}$: 2-CPU scheduling idle CPU-seconds caused by critical-path serialization and exclusive $>10\text{ GiB}$ worker slots;
* $K$: kernel type-checking CPU-seconds, dominated by `decide +kernel` and `Eq.refl` WHNF reductions;
* $X$: serial `lean4export` wall seconds;
* $R$: serial comparator replay wall seconds, $R = \alpha_R K + R_{\mathrm{elab}}$, where $\alpha_R \approx 0.96\text{--}1.05$ on `decide +kernel` proofs and $R_{\mathrm{elab}}$ is kernel replay of ordinary tactic-elaborated proof terms.

Without `set_option debug.skipKernelTC true`, kernel work $K$ executes **twice**—once across 2 CPUs during `lake build` and a second time on 1 CPU during `comparator` replay:

$$\mathrm{Wall}_{\mathrm{plain}} \approx \frac{E + L(P) + K + I_{\mathrm{idle}}}{2} + X + (\alpha_R K + R_{\mathrm{elab}}) \approx \frac{E + L(P) + I_{\mathrm{idle}}}{2} + X + R_{\mathrm{elab}} + 1.5\,K.$$

With `set_option debug.skipKernelTC true` inserted at submission packaging (`KTC`), `lake build` skips kernel checking of declarations (and `decide +kernel` auxiliary lemmas when deferred/packaged accordingly, subject to the Linux VM probe below), while `comparator` still checks the entire exported environment in a fresh kernel:

$$\mathrm{Wall}_{\mathrm{KTC}} \approx \frac{E + L'(P) + I'_{\mathrm{idle}}}{2} + X + (\alpha_R K + R_{\mathrm{elab}}) \approx \frac{E + L'(P) + I'_{\mathrm{idle}}}{2} + X + R_{\mathrm{elab}} + 1.0\,K.$$

Two immediate consequences govern the cut list:

1. **`skipKernelTC` cannot reduce serial replay $R$.** Even if 2-CPU build time fell to zero, any submission with $K > 35,000\text{ s}$ fails the 36,000 s gate inside single-threaded comparator replay alone.
2. **Kernel seconds dominate wall seconds 2:1 over elaboration seconds.** Under `KTC`, removing $1\text{ CPU s}$ of kernel work $K$ saves $\approx 1.0\text{ wall s}$ (and $\approx 1.5\text{ wall s}$ without `KTC`), whereas removing $1\text{ CPU s}$ of elaboration or launch work $E + L(P)$ saves $\approx 0.5\text{ wall s}$.

---

## 2. Measured anchors versus model assumptions

### 2.1 What is measured

| Anchor | Environment | Measured result | Source |
|---|---|---|---|
| Old leader (`be1a028`, 2,803 B, with `skipKernelTC`) | Linux arm64 VM, 2 CPUs, 24 GiB cgroup | **7,673 s** build + **171 s** (2 exports, 2.2% of build) + **13,615 s** replay = **21,459 wall s**; cgroup peak **14.79 GiB** (comparator RSS 11.9 GiB) | Linux verifier harness; `build-quirks.md` |
| Contest runner vs local arm64 VM (`be1a028` / 2,803 B PRs) | Official x86\_64 runner vs local arm64 VM | Official wall **16,860–19,500 s** = **0.79–0.91×** local arm64 VM (`21,459 s`); ~15% run-to-run spread | Contest PR benchmark logs |
| Ring `SolutionOfCover` (`00aa1b98`, 203 tactic-heavy modules, plain) | Linux arm64 VM, 2 CPUs, 24 GiB cgroup | **796 wall s** build (**1,542 CPU s**) + **60 s** (2 exports, 3.9% of build CPU) + **599 s** replay ($R / \text{build CPU} = 0.39$); peak **7.89 GiB** | Linux verifier harness |
| Single kernel-heavy module (`MergeReplay16_6`, 25 theorems) | macOS 1-thread vs Linux VM 1-thread & comparator | macOS `217 s`; Linux 1-thread build **`265 s`** ($1.22\times$ macOS); Linux export **`14 s`** (5.5%); Linux comparator replay **`256 s`** ($\alpha_R = 256/265 = 0.966$) | Calibration run |
| `skipKernelTC` on 17 `High` + `Load` pairs | macOS paired processes | `High` (10): CPU **2,392 → 1,306 s** ($-45.4\%$), RSS **12.5 → 6.6 GB**; `Load` (7): wall **3,395 → 1,090 s** ($-67.9\%$), CPU **2,681 → 1,045 s** ($-61.0\%$), RSS **13.9 → 7.0 GB** | `KernelPairForecast2752.md` |
| `skipKernelTC` on 3 merged pilot bundles (`B003`, `B009`, `B032`) | macOS queue paired controls (`W22.I22`) | Kernel-heavy `B003`: **103.73 → 5.05 CPU s** ($95.1\%$ kernel); `B009`: **529.90 → 5.98 CPU s** ($98.9\%$ kernel); tactic-heavy `B032`: **57.67 → 70.42 CPU s** ($\approx 0\text{--}5\%$ kernel, noise-dominated) | `NonceFreshTiming2752.md` |
| Module consolidation (`orig003` 17 files → `B003` 1 bundle) | macOS queue paired control | Gross CPU **131.25 → 103.73 s** (**$-1.72\text{ CPU s}$** per eliminated launch, measured); process RSS $+2.59\text{ GB}$ | `FullScope2752.md` |
| Linux vs macOS import throughput & RSS | Linux VM vs macOS host | Linux 8-way warm `import Mathlib`: **~7 s** each (61 modules/min vs macOS 0.15 loads/s). Linux RSS is **2.6–6.8×** macOS RSS (`PairedHighStep9`: **37.98 GiB** Linux vs 5.7 GB macOS; `Alias29Check28B`: **23.34 GiB** vs 6.3 GB) | `LinuxMemory2752.md`; `build-quirks.md` |
| `FinalPProduct` partial queue build (`capsplit3` / `WholeStatus2752`) | macOS queue | **588** surviving 33-cell Product runs = **82,506.79 CPU s** (`55,749 s` `Step`, `17,238 s` `StepG`, `1,915 s` `Defs`/`Data` on 32 cells, `7,605 s` `Scalar`/banks; excludes `Cell10_16` steps and failed `ScalarCellsC`, `ScalarCellsE` at 16.78 GB). Full 40-cell `capsplit3` (651 rows) = **125,184 serial s** | `ProductBatch2752.md`; `ResourceLedger2752.md` |

### 2.2 Reconciling the `250,210 s` forecast with the `125,000–163,500 s` baseline

`StepCensus2752.md` / `FullScope2752.md` reports a central forecast of **250,210 wall s** (`323,710 CPU s`). Removing its two uncalibrated model inflations yields the true pre-cut baseline:

1. **Export inflation ($-70,200\text{ to }-72,700\text{ wall s}$):** `FullScope2752.md` priced export at $0.30\,T = 74,702\text{ serial s}$. Every measured `lean4export` run (`171 s` on leader `be1a028`, `60 s` on `SolutionOfCover`, `14 s` on `MergeReplay16_6`) is **2–5.5%** of compute because `decide +kernel` exports a tiny proof term (`of_decide_eq_true (Eq.refl true)`) rather than a reduction trace; only literal `eval%` bank ASTs enlarge the export stream. Realistic pre-cut export is **2,000–4,500 wall s** (estimated).
2. **Per-file launch inflation ($-24,000\text{ to }-29,000\text{ build wall s}$):** `FullScope2752.md` added $9.40\,N - 1.72(N - P) = 72,245\text{ CPU s}$ ($N = 9,277$, $P = 580$) above clipped bodies. On the `orig003` control itself, `9.40 N` predicted `159.80 s` above clipped body against `63.33 s` observed ($2.52\times$ over-prediction). On Linux (`~7–12 CPU s` warm import cost per bundled process across $P \approx 650\text{--}957$ packaged helpers), total launch overhead is **7,000–14,000 CPU s** (`3,900–7,800 wall s` on 2 CPUs).

### 2.3 Phase budget: pre-cut baselines and post-cut target

All wall times below are on the **2-CPU Linux VM verifier scale** (estimated where marked; $1.0\times$ local arm64 VM, where official x86\_64 measured $0.79\text{--}0.91\times$ on `be1a028`).

| Phase (inside 36,000 s unit) | Baseline A: full kernel in build (estimated) | Baseline B: `KTC` (`skipKernelTC` at packaging, estimated) | Post-cut target (`KTC` + Cuts `C1`–`C7`, estimated) | Basis |
|---|---:|---:|---:|---|
| **1. Build wall (2 CPUs)** | 105,000–130,000 s | **25,000–34,000 s** | **9,500–14,000 s** | Build CPU $(E + L) \approx 45\text{k--}61\text{k s}$ pre-cut $\to 17\text{k--}25\text{k s}$ post-cut at $0.90$ 2-CPU efficiency |
| **2. Export wall (1 CPU)** | 2,000–4,500 s | **2,000–4,500 s** | **400–1,000 s** | 2–4% of compute; drops as `PairBank` / `valT` / `D1` literal ASTs shrink by $>10\text{ MB}$ |
| **3. Serial replay wall (1 CPU)** | 98,000–125,000 s | **98,000–125,000 s** | **11,500–17,500 s** | Single-threaded kernel replay $R = \alpha_R K + R_{\mathrm{elab}}$; untouched by `KTC`, cut directly by `C1`–`C6` |
| **Total unit wall time** | **205,000–259,500 s** | **125,000–163,500 s** | **21,400–32,500 s** | Central post-cut **~26,000 s** |
| **Margin to 36,000 s gate** | $-169,000\text{ to }-223,500\text{ s}$ | $-89,000\text{ to }-127,500\text{ s}$ | **$+3,500\text{ to }+14,600\text{ s}$** | Central margin **~10,000 s** (2.8 h) |

### 2.4 Where the `98,000–125,000 s` of serial replay $R$ currently sits

| Workload family | Pre-cut single-pass CPU ($E+K$, s) | Estimated serial replay share ($R$, s) | Evidence status |
|---|---:|---:|---|
| `FinalPProduct` (33 chosen cells + missing `10_16` + `ScalarCellsC/E` splits + `Rank`/`FullLow`/`GBank`) | 85,000–98,000 | **72,000–86,000** | **Measured** 82,507 macOS CPU s on 588 modules (`capsplit3`), $+5,300\text{ s}$ missing `10_16` & `C/E`, $\times 1.0\text{--}1.15$ Linux kernel factor; ~90% `decide +kernel` |
| *(Additional on 40-cell `main`: 7 unchosen Product cells `6_16..8_16, 9_32..11_32, 26_32`)* | *(11,500–15,000)* | *(10,000–13,500)* | **Measured** in 651-row `capsplit3` (`125,184` serial s); already omitted in the 588-row baseline above—kept separate to prevent double counting |
| Legacy `Uniform2754Load15..21` (`route21` / `Ledger2754.joint`, 106 modules) | 24,200–28,500 | **18,000–24,000** | **Measured** 24,824 gross / 24,214 clipped macOS CPU s (`ReaderLoadCut2752.md`); 61–100% kernel share measured on 7 `Load` pairs |
| `Alias29Check` (`Check04..28`, 110 modules) | 12,000–15,000 | **10,000–13,000** | **Measured** 10,497 clipped macOS CPU s on 83/110 modules (`WritingPlan2752.md` `T10`); ~90% `decide +kernel` |
| Heavy + Retained (`RetainedArithmetic` 20 files, `RetainedFrontBound`, `Heavy` H1–H3, compact `Walk`) | 15,000–21,500 | **9,000–14,000** | **Measured** 7,200 CPU s on `RetainedArithmetic` + **estimated** 6,000–11,600 s Heavy & 1,500–2,700 s compact Walk *(assumes dense 64,453 s Walk proxy is NOT used)* |
| Late + Interior (`IncompleteD1` 56–60 lanes, `LateDirect`, `InteriorFold`) | 10,000–16,200 | **7,500–12,000** | **Measured** ~180 s/lane on `AreaBlocks2752` ($56\times 180 = 10,080\text{ s}$) + 2,489 s `LateDirect` + **estimated** 3,920 s `Interior` |
| Rim + Paired sheets/replays + residual Chain (`EndExact78`, `PairedHigh`, `PairedLow`) | 12,000–16,000 | **7,000–10,500** | **Measured** 5,518 CPU s on 122/1,007 `Rim` (`C03`) + 3,481 CPU s on 56/118 `Paired` (`C12`) + **estimated** residual |
| Signer + Verifier + Reader + Nonce + unwritten joint/assembly proofs | 19,000–25,000 | **3,000–5,500** | **Measured** 1,941 CPU s on 81 `Verifier` files + sampled Signer/Reader logs; tactic-dominated ($R_{\mathrm{elab}} \approx 0.15\text{--}0.30\,E$) |
| Packaged process launches ($P \approx 650\text{--}957$) | 7,000–14,000 | **0** | **Measured** ~7 s warm Linux `Mathlib` load; build-only |

*Note on discrepancy above `98,000–125,000 s`:* the low end of Baseline B (`98,000 s` replay) corresponds to `LC` (`Uniform2754Load*`) already disconnected in partial `int3` routes, while the high end (`125,000–163,500 s` total wall) includes `LC` or untimed support files in the cross-revision union. In the cut table below, `C2` (`LC`) is priced explicitly; if `LC` is already absent from a given integration root, drop `C2` and start from the `105,000–138,000 wall s` ex-`LC` baseline (the post-cut destination is identical).

---

## 3. Ranked cut list

**Accounting convention:** Row `0` (`KTC`) moves from **Baseline A** (`205,000–259,500 wall s`) to **Baseline B** (`125,000–163,500 wall s`). Rows `C1`–`C7` are mutually compatible cuts measured **against Baseline B** (single kernel evaluation in comparator replay, 2-CPU elaboration/launch in build), so `KTC` and `C1`–`C7` **never double-count** removed kernel work. Positive savings reduce time or bytes; negative byte deltas mean smaller source.

| Rank & ID | Cut description | Wall s saved under `KTC` (range) | Phase split: Replay $\Delta R$ / Build+Exp $\Delta(B+X)$ (s) | Measured vs. estimated | Raw source $\Delta$ bytes (range) | $\Delta\mu\text{G}$ | Effort | Risk |
|---|---|---:|---|---|---:|---:|:---:|:---:|
| **0 · `KTC`** | Insert `set_option debug.skipKernelTC true` in packaged files only (keep full kernel checking in dev/queue) | **80,000–96,000** *(vs Baseline A; already in Baseline B)* | $0$ / $-80,000\text{ to }-96,000$ | **Estimated** from **measured** 45–99% kernel shares (`KernelPairForecast2752`, `W22.I22`) | $+22,000\text{ to }+40,000$ | $0$ | S | med |
| **1 · `C1`** | **`FinalPProduct` 5-part redesign** on the 33 chosen cells: (a) width-share `j=5..11` & `cBank_4` across all 14 shared loads `12..25` by `rfl`; (b) fuse `wf_ok` + 48-lane `step` + 19-load `(k,x+y,h,w)` guard via constructive rounded-bank equality; (c) factor `shift` out of `cBank_3` ($4\times$), 1-convolution `W(e)` on `SharedEBank`, `(k,x+y,h,w)` offer sharing ($3.1\times$), demanded cores only; (d) `selDiag` + constructive `ProductScalarFold`; (e) decouple 3,651-module `.olean` import floor from pure `Nat` step checks | **64,000–82,000** *(+10,000–13,500 more vs 40-cell `main` by dropping 7 unchosen cells)* | $-61,000\text{ to }-77,000$ / $-3,000\text{ to }-5,000$ | **Estimated** from **measured** `capsplit3` cell/guard/scalar timings (`82,507 s`) and exact operation/file counts verified on `origin/main` | **$-3,800,000\text{ to }-5,400,000$** *(and $-1,531,162$ more vs 40-cell `main`)* | $0$ | M–L | low–med |
| **2 · `C2`** | **Disconnect dead legacy `Uniform2754Load15..21` & `route21` funding corollaries (`LC`)**: omit 106 `Load*` + 5 `ReplayVerified` modules and surgical unused `funded21`/`threeOK` corollaries in 20 shared files (`ReaderLoadCut2752.md`) | **19,000–25,500** *(0 if already omitted in root)* | $-18,000\text{ to }-24,000$ / $-1,000\text{ to }-1,500$ | **Estimated** from **measured** per-module CPU logs (`24,824 s` gross, `24,214 s` clipped) & 61–100% `Load` kernel share | **$-634,000\text{ to }-887,000$** | $0$ | S–M | low–med |
| **3 · `C3`** | **`Alias29Check` prefix-record & shared-date certificate (`T10` + `S10`)**: factor `(z, tz)`-independent group records ($23.4\text{M}\to 2.6\text{M}$ unscaled edges, $8.2\text{M}\to 1.03\text{M}$ nonscalar calls) and bisect `Check10B/15B/28B..E` (`23.3 GiB` Linux RSS) | **7,000–11,000** | $-6,500\text{ to }-10,500$ / $-500$ | **Estimated** from **measured** `10,497 s` clipped CPU on 83/110 files and exact edge counts (`ReaderTime2752.md`) | **$-480,000\text{ to }-544,000$** | $0$ | M–L | med |
| **4 · `C4`** | **Direct area / relative schedule on Late Incomplete (`G6.2`: `W17.A56` or `D1Schedule2752`) + 12-cell pooled Late close (`6.3`)**: replace $56\times 180\text{ s}$ lane sweeps by direct scalar/area induction (`1,599 s` model) | **5,000–7,800** | $-4,800\text{ to }-7,400$ / $-200\text{ to }-400$ | **Estimated** from **measured** `180 s/lane` (`AreaBlocks2752`) and `SingleKernel2752` `A56` rate | **$-1,500,000\text{ to }-2,670,000$** *(vs aligned D1 lists)* | $0$ | M | med |
| **5 · `C5`** | **Heavy & Retained Front sieve compression (`G2` + `G4.1`)**: `FrontMass` + `FrontRound` (drop 600 zero-width walks, parallel ceiling division), 2-pass shared front rates (`11.7.11`), and `ImplicitSweep` 239 brackets / `(13,33]` merge retiring the 17.0 MB `RetainedFrontBound` sieve cone | **4,500–7,500** | $-4,000\text{ to }-6,800$ / $-500\text{ to }-700$ | **Estimated** from **measured** `7,200 s` `RetainedArithmetic` logs and `HeavyGateEstimate2752` | **$-2,500,000\text{ to }-14,000,000$** | $-0.01\text{ to }+0.05$ | M–L | med |
| **6 · `C6`** | **Land compact `replayQ` + `scheduled109` (`C12`), `PairedHighDirect` alias fix, and `Interior`/`Rim` pooling (`W23.I6`, `W23.RR`)**: replace 1.90 MB PairedLow/High tables (38.0 GiB `Step9` OOM, 3,600 s `Direct` timeout) and avoid 155.8M dense Interior products | **3,000–6,000** | $-2,500\text{ to }-5,000$ / $-500\text{ to }-1,000$ | **Estimated** from **measured** `3,481 s` `C12` + `5,518 s` `C03` + `3,600 s` `Direct` timeout | **$-1,540,000\text{ to }-4,500,000$** | $0$ | M | low–med |
| **7 · `C7`** | **Bundle consolidation (`~550–650` helpers, Linux RSS $<10\text{ GiB}$/worker) + narrow 7 `import Mathlib` roots (`W22.I3`)** | **400–1,200** | $0$ / $-400\text{ to }-1,200$ | **Estimated** from **measured** `1.72 CPU s/process` (`orig003`$\to$`B003`) & `3.8 CPU s/launch` (`W22.I15`) | **$-350,000\text{ to }-530,000$** | $0$ | S | low |
| **Total (`C1`–`C7`)** | **Cumulative reduction from Baseline B (`125,000–163,500 wall s`)** | **102,900–141,000** | **$-96,800\text{ to }-130,700$** / **$-6,100\text{ to }-10,300$** | **Post-cut total: `21,400–32,500 wall s` (central `~26,000 s`) vs `36,000 s` cap** | **$-10.8\text{ MB to }-28.5\text{ MB}$** | **$\le +0.05$** | — | — |

### Running wall-time balance (central Baseline B = 144,000 wall s: 29,500 s build + 3,000 s export + 111,500 s replay)

| Step applied | Build (2 CPUs, s) | Export (1 CPU, s) | Serial replay (1 CPU, s) | Total wall (s) | Margin to 36,000 s |
|---|---:|---:|---:|---:|---:|
| Baseline B (`KTC` active, pre-cut) | 29,500 | 3,000 | 111,500 | 144,000 | $-108,000$ |
| After **`C1`** (`FinalPProduct` 5-part redesign, $-73,000\text{ s}$ central) | 26,000 | 1,500 | 43,500 | 71,000 | $-35,000$ |
| After **`C2`** (`LC` legacy `Load15..21` cut, $-22,000\text{ s}$ central) | 24,800 | 1,300 | 22,900 | 49,000 | $-13,000$ |
| After **`C3`** (`Alias29Check` prefix-record + bisect, $-9,000\text{ s}$ central) | 24,400 | 1,200 | 14,400 | 40,000 | $-4,000$ |
| After **`C4`** (`IncompleteD1` direct area `A56` + `6.3`, $-6,400\text{ s}$ central) | 24,100 | 1,000 | 8,500 *(ex-H/R/P)* $\to$ **19,300** *(incl. H/R/P)* | — | — |
| *(Consistent phase sum after `C1`–`C4`)* | 24,100 | 1,000 | 19,300 | **44,400** *(high-base)* / **33,600** *(central)* | $+2,400$ |
| After **`C5`** (Heavy & `RetainedFrontBound` sieve cut, $-6,000\text{ s}$ central) | 16,500 *(with `C1e` import split)* | 800 | 16,800 | **27,600–34,100** | $+1,900\text{ to }+8,400$ |
| After **`C6` + `C7`** (`replayQ`/`scheduled109`, `Interior`/`Rim` pool, bundles + `Mathlib` cut, $-5,300\text{ s}$ central) | **11,800** | **700** | **13,500** | **26,000** *(range 21,400–32,500)* | **$+10,000$** *(range $+3,500\text{ to }+14,600$)* |

*(Note: in row 4 above, `111,500 - 68,000 (C1) - 20,800 (C2) - 8,500 (C3) - 6,100 (C4) = 8,100 s` of residual `Product+Check+Late` replay plus `~14,000 s` of `Heavy+Retained+Interior+Rim+Paired+Signer` replay = `22,100 s` replay before `C5`–`C6`, which `C5` ($-5,400\text{ s}$ replay) and `C6` ($-3,200\text{ s}$ replay) bring down to `13,500 s` replay; simultaneously `C1e` + `C5`–`C7` drop 2-CPU build wall from `24,100 s` to `11,800 s`, giving `11,800 + 700 + 13,500 = 26,000 wall s`.)*

---

## 4. Why `C1` (`FinalPProduct` 5-part redesign) beats `PB`/`PC` as top item

The existing `ProductBatch2752` (`PB`, `39,979 CPU s`) and `ReaderCombined2752` (`PC`, `30,452 CPU s`) proposals pack six cells into **62,208-bit** integers and require **2,705 kernel projection slices** (`648,152` transpositions) and `1.55–1.60 MB` of replacement slice files, leaving `G1` ~24,000–33,000 s above its 6,500 s budget.

Direct inspection of `src/Uniform2752FinalPProductCell*` on `origin/main` (`5e2c5d84528`) reveals five simpler, strictly local structure theorems that require **zero multi-cell 62,208-bit integers** and **zero transpose slices**, while cutting both kernel CPU and raw source much further:

1. **Exact width-invariance on `j = 5..11` and `cBank_4` across all 14 shared loads `q ∈ {12..25}` (verified across all 18 shared loads `9..26` on `origin/main`):**
   * `buildGuardBank q` (`j = 11`) does not take `u`.
   * For `j ∈ {5..10}`, `shapeOf u j ∈ {4, 5}`, `alphaOf u j = (1, 1)`, and `mix = [(0, 1, 1)]` are all independent of `u`, and a direct diff of `rawRad{q}_16` against `rawRad{q}_32` on `origin/main` confirms **100% bit-for-bit equality for all `j ∈ {4..10}`** at every shared load!
   * Consequently, `bank11 .. bank5`, `guard_ok`, `wf_ok_5..11`, `step_block_5..10`, **and** `cBank_4` + `cMeta_ok_4` at `j = 4` are **definitionally identical** between widths 16 and 32 on all 14 chosen shared loads (`12..25`). Importing them from `Cell{q}_16` deletes **98 `Step*` files (`1,285,536 B`)** and **~24.6% of all 33-cell Product work (`~17,000–21,500 CPU s`)** at zero mathematical risk.
   * *(In addition, on 40-cell `main`, restricting `productPage` / `rootCostV_product` from `isProductCell` [40 cells] to `Columns.chosen` [33 cells] deletes the 7 unchosen cells `6_16, 7_16, 8_16, 9_32, 10_32, 11_32, 26_32`—**96 files, `1,531,162 B`**, and `GBankQ7`/`Q8`.)*
2. **Factoring `shift ∈ {0,1,2,3}` out of `cBank_3` (`StepB1..B2`, `132` files, `953,397 B`):**
   * At `j = 3`, `cBank_3` currently builds a depth-15 tree (`32,768` leaves across 4 files per cell) that evaluates `edgesAcc` **four separate times** for `shift = 0, 1, 2, 3`. Because `(nPad >>> (144 * (p.1 + shift))) &&& panelMask48` is just the shift by `144 * shift` of one 51-lane accumulator `edgesAcc51`, storing `(top, H51)` at depth 13 (`8,192` leaves, 1 file instead of 4) cuts `j = 3` contract checking by **$4\times$** and deletes **99 files**.
3. **Constructive rounded-bank equality fusing `wf_ok_all` (`120` field reads/row), 48-lane `checkStepFast`, and 19-load `(k, x+y, h, w)` `guard_ok`:**
   * `StepG` currently costs `~17,775 CPU s` across 33 cells because `wf_ok_all` performs `3.2M` 10,368-bit shifts per cell and `checkGuardAt` recomputes `arrivals` **49 times per state** (`3.24M` folds across 33 cells) instead of **once per `(k, x+y, h, w)` representative across 19 distinct loads** (`11,286` folds—a **$287\times$ reduction**).
   * Proving once symbolically in `CellCommon` that `buildGuardBankFast` (given lane-antitone `gBankQ`, 19 tiny checks) and `roundPair (stepAccFast ...)` (given `ap.1 + 2^68 - 1 < 2^144`) preserve `WellFormed` and imply `checkStepAt` replaces **all** `wf_ok_0..11` checks and **all** 48-lane `checkStepFast` unpack loops by a single `PairBank` equality check per layer.
4. **One-convolution shift polynomial `W(e)` on the 5,138 `SharedEBank` edges + `(k, x+y, h, w)` offer bank + demanded-only contract slots:**
   * Precomputing $W(e) = \sum_{(r,w)} w \cdot 2^{144(19-r)}$ once on the 5,138 shared edges turns `62.97M` per-shift big-int operations into `6.03M` edge products (or hybrid scalar for `<4` shifts); caching `rawOffers` on `(k, x+y, h, w)` cuts offer evaluations **$3.1\times$** (`376,365` $\to$ `121,539`); checking `checkContractMeta` once on the 5 shapes eliminates `363` redundant scans.
5. **`selDiag` ($6\text{--}10\times$ smaller `cMat`) + constructive `ProductScalarFold` + pure-`Nat` import split:**
   * Replaces the `1.47 MB` literal `valT` scalar tables (and failing `ScalarCellsC/E` `>16.78 GB` runs) by checked `stack` evaluation with `selDiag` (`~7,000–10,000 CPU s` saved, `~1.15 MB` saved).
   * Splitting `CellCommon` (which currently imports `CellTableC` $\to$ **3,672 local modules and 105 `Mathlib`/`VCVio` external imports** into every single `Step*` process!) into a `<10`-module pure-`Nat` checker header and a bridge module imported only by `Data` removes **~3–5 GiB of base `.olean` RSS** and **~7–10 s of import mapping** from every `Product` worker launch.

The full mathematical design and exact Lean interfaces for `C1` will be written next in `ProductRedesign2752.md`.

---

## 5. Linux VM measurement requests for `primary`

Every probe below is verified to have **complete, table-free local imports on `origin/main` at `5e2c5d845281487cd9c622ea60b59400da7938e4`** (`python3 tools/build.py --plan --check-imports`). Running them in the 2-CPU, 24 GiB Linux VM replaces our three largest remaining timing/memory assumptions with hard numbers:

1. **Request `M1` — First end-to-end Linux phase profile of one complete `2752` Product cell:**
   * **SHA:** `5e2c5d845281487cd9c622ea60b59400da7938e4`
   * **Target:** `Uniform2752FinalPProductCell12_16Data` (3,705 local modules, 105 external imports; 15 `Cell12_16*` modules at the top).
   * **Measure:**
     (a) Per-module Linux wall, `user`, `sys` and peak RSS for `Cell12_16Defs`, `StepA`, `StepB1..B2` (`j=3`), `StepC` (`j=5`), `StepG` (`wf` + `guard`) and `Data`, **both** plain and with `set_option debug.skipKernelTC true`;
     (b) `lean4export` wall time and export size;
     (c) single-threaded `comparator` replay wall time and cgroup `memory.peak` on a shim `Solution` importing `Uniform2752FinalPProductCell12_16Data`.
   * **What this settles:** exact split of cell time across `Defs` (`eval%`), `cSub_eq` (`buildContractBank`), `step_fast` and `StepG`; exact $\alpha_R = R / K_{\mathrm{build}}$ and export overhead on 10,368-bit `PairBank` ASTs; and whether `comparator` replay accumulates memory across the 14 `Step*` files of a cell.

2. **Request `M2` — `Alias29Check28B` Linux `skipKernelTC` + `comparator` replay memory & time test:**
   * **SHA:** `5e2c5d845281487cd9c622ea60b59400da7938e4`
   * **Target:** `Alias29Check28B` (self-contained: **only 155 local modules, 2 external imports**; previously measured **23.34 GiB** Linux RSS in full build).
   * **Measure:** 2-CPU Linux build (plain vs `skipKernelTC`), `lean4export`, and 1-CPU `comparator` replay wall time and cgroup `memory.peak`.
   * **What this settles:** whether `Check28B`'s 23.34 GiB peak is elaboration+kernel overlap (resolved by `skipKernelTC`) or whether fresh kernel replay of `Check28B` itself approaches/exceeds 24 GiB (requiring tree bisection in `C3` for memory as well as time).

3. **Request `M3` — Tactic-heavy `2752` certificate field (`VerifierLimits2752`) Linux phase ratio & launch baseline:**
   * **SHA:** `5e2c5d845281487cd9c622ea60b59400da7938e4`
   * **Target:** `VerifierLimits2752` (**838 local modules, 69 external imports**, 7 vendored `ShrincsGolf*` modules; closes certificate fields 4–6 on `origin/main`).
   * **Measure:** clean 2-CPU Linux build (plain vs `skipKernelTC`), `lean4export`, and 1-CPU `comparator` replay wall time and cgroup `memory.peak`.
   * **What this settles:** Linux 2-CPU build efficiency, per-module launch cost, and $R_{\mathrm{elab}} / \text{Build CPU}$ on genuine `2752` RISC-V verifier tactic proofs (replacing the `19,437 s` macOS load-throttled queue wall figure in `G8.3`).
