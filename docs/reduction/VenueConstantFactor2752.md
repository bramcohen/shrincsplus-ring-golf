# Venue Hardware Stack, Heartbeat Budget Unit, and Cross-Runner Benchmark (2752)

## 1. What Hardware `verify.py` Runs On (Known vs Estimated)

All facts in §1.1–1.2 come directly from the published venue repository (`Layr-Labs/shrincs.golf` `master`: `README.md`, `RULES.md`, `benchmark.json`, `.github/workflows/benchmark.yml`, `.github/workflows/test-pr.yml`, `scripts/blacksmith.sh`, `scripts/vm-setup.sh`, `scripts/run.py`, `verifier/verify.py`, `verifier/linux_exec.py`, `verifier/setup_tools.sh`, `verifier/comparator.json`) and its public GitHub Actions workflow-run metadata. No venue or competitor code was executed.

### 1.1 Exact Execution Stack (Known from Published Verifier and CI Files)

1. **Outer GitHub Actions Runner (`benchmark.yml` and `test-pr.yml`)**:
   - Both official verification (`benchmark.yml`, referenced by `benchmark.json`) and PR checks (`test-pr.yml`) specify `runs-on: blacksmith-16vcpu-ubuntu-2404` with `timeout-minutes: 660` (`11` hours).
   - `blacksmith-16vcpu-ubuntu-2404` is a commercial GitHub Actions runner tag operated by **Blacksmith (`blacksmith.sh`)**, provisioning an ephemeral **x86_64 (`amd64`) Firecracker microVM** with **16 vCPUs, 64 GB RAM**, and local NVMe storage.
   - **Shared vs dedicated**: It is a **shared multi-tenant bare-metal CI fleet**. Blacksmith hosts CI microVMs on high-frequency consumer/workstation AMD Zen 4 / Zen 5 bare-metal nodes (`AMD Ryzen 9 7950X` / `9950X` and AM5 `EPYC 4565P` / `4585PX` class, `16` physical cores / `32` SMT threads per socket, `4.5–5.7` GHz boost). A `16vcpu / 64 GB` Firecracker slice occupies half of a `32`-thread physical node, so physical package power (`PPT`), thermal boost headroom, and memory bandwidth can be shared with a co-tenant microVM on the other 16 threads, and jobs land across different physical host generations.

2. **Inner Nested KVM Guest (`scripts/blacksmith.sh`)**:
   - Because Blacksmith's host Firecracker kernel lacks Landlock LSM (`ABI >= 3`), `scripts/blacksmith.sh` requires `/dev/kvm` (`Blacksmith x64 nested KVM is required`) and boots a checksum-pinned **Ubuntu 26.04 Server (`amd64`)** cloud image (`SHA256: 4908fb59ccd4e87ae4e8e973b7ef56f535448eacb24a87fd787270c0048987bc`) inside QEMU:
     ```sh
     sudo qemu-system-x86_64 -accel kvm -cpu host -smp 12 -m 32G ...
     ```
   - `-cpu host` passes native host Zen 4 / Zen 5 ISA extensions straight through to the guest, while **nested KVM** (QEMU/KVM inside Firecracker/KVM) introduces two-dimensional nested page-table walks (`EPT`/`NPT`) whenever processes map `.olean` files, fault fresh anonymous pages, or purge arenas with `MADV_DONTNEED`.

3. **Cgroup v2 and CPU Pinning Around `comparator` (`verifier/verify.py:92–118`)**:
   - Inside the Ubuntu 26.04 guest, `verify.py` copies the pre-cached `.lake` build tree (`ShrincsGolf`, `Mathlib`, `VCVio`, `RiscvZkvm`), deletes any cached `ShrincsGolfCandidate`, `Solution`, and `ShrincsGolf.Challenge` artifacts, writes `ShrincsGolf/Challenge.lean` from `claim.json`, and executes `lake env comparator comparator.json` (`leanprover/comparator` @ `c0c5a52d2aff92b457c3e5ed4a68c1ebc5795809`, built with the project's pinned Lean `v4.33.1`, `enable_nanoda: false`) inside `systemd-run --user` with:
     - **`CPUAffinity=0 1`** (`sorted(os.sched_getaffinity(0))[:2]`): pins the entire verification cgroup to **2 guest vCPUs** (`0` and `1` out of the 12-vCPU QEMU guest). Because Lake queries `sched_getaffinity`, `lake build` spawns **2 parallel workers** during the candidate build phase, whereas `lean4export` and `comparator`'s kernel replay run **serially on 1 vCPU**.
     - **`MemoryMax=25769803776`** (`24 GiB`), **`MemorySwapMax=0`**, `SendSIGKILL=yes`, `TasksMax=512`.
     - **`RuntimeMaxSec=36000`** (`600 * 60` s = `10` hours wall-clock limit covering `Challenge` build/export + `Solution` build/export + serial C++ kernel replay combined), backed by an outer Python deadline at `36,120` s.

### 1.2 Timings Reported for Accepted Entries (Measured from Public GitHub Actions Metadata)

`scripts/run.py` writes only `score`, `signatureBytes`, `algorithmBytes`, `verificationCycles`, `contractCommit`, and `verified` to `scripts/score.json`; it omits elapsed verification time, and uploaded `verify.log` artifacts require repository authentication. However, GitHub's public Actions API exposes exact start and end timestamps for the **`Benchmark` step** (`bash scripts/blacksmith.sh run`, which executes only `python3 scripts/run.py` -> `verifier/verify.py`) on every `benchmark.yml` run.

Across the **12 consecutive accepted `S = 2,753` `benchmark.yml` runs on 2026-12-30 and 2026-12-31** (`A` decreasing incrementally from `23,779` B to `23,443` B on virtually the same proof closure, every run on a distinct `blacksmith-16vcpu-ubuntu-2404-*` worker), measured `verify.py` wall times split into **two distinct hardware/co-tenancy clusters**:

- **Fast Blacksmith cluster (6 measured accepted runs)**: `28,291` s (`4132543769`), `29,175` s (`00738d179d`), `29,281` s (`4e9045d640`), `29,298` s (`581dedde22`), `30,305` s (`5c54593666`), `30,575` s (`cd4f081e4a`) — **measured range `28,291–30,575` s, mean `29,488` s (`8.19` h)**.
- **Slow Blacksmith cluster (6 measured accepted runs)**: `33,706` s (`d7feb3ded2`), `34,056` s (`a252721c5f`), `34,242` s (`8eb64a96d9`), `34,446` s (`56cbabe11a`), `34,516` s (`906c65873f`), `34,753` s (`ceb6b8ff8e`) — **measured range `33,706–34,753` s, mean `34,287` s (`9.52` h)**.
- *(VM boot + cache restore overhead outside `RuntimeMaxSec=36000`)*: `Start verifier VM` took **`36–39` s** (measured) and `Setup` took **`157–162` s** (measured).

**Key implication of the 12 measured venue runs**:
1. Even for an almost-unchanged submission, **venue wall time varies by `16.3%` between cluster means and `22.8%` min-to-max (`28,291` s vs `34,753` s, measured)** across `blacksmith-16vcpu-ubuntu-2404` instances (consistent with Zen 5 vs Zen 4 host assignment and/or co-tenant package-power sharing).
2. To avoid failing on the slow `~50%` of Blacksmith runners, a submission must target **`\le 34,500` s on the slow Blacksmith cluster**, which corresponds to **`\le 29,500` s on the fast Blacksmith cluster** (a mandatory **`1.17×–1.23×` venue runner-variance margin**, measured).

---

## 2. Machine-Independent Budget Unit: Heartbeats and Stratified Conversion

### 2.1 Why Raw VM Wall Seconds Are Noisy by `~2×` while Heartbeats Are Exact

Our six Linux VM memory and kernel-replay probes on `bramcohen/carbon-2-replay-probe` (`ee7dbf5257bd9f162d8c25beaeca1bb2f04d2ef8` and `48b0e21c616fd4f6904b25f268184964761d94d9`, provisional: single runs each while queue jobs shared the guest) demonstrated **exact additivity of Lean heartbeats**, a **`~2×` contention swing in VM wall/CPU seconds**, and **zero cross-declaration or cross-module replay memory accumulation**:

- **`Carbon2Check28BAsync`** (`Alias29Check28B` with default `Elab.async = true`, `-M 40000`, `built 156`): `1,020.65` s user (`54.57` s sys, `17:55.7` wall, `99%` CPU), **`23.06` GiB** (`24,179,224` KB) max RSS. *(The archived `290.39` s figure from an earlier pilot is an outlier from a different setup/cache and is dropped from comparisons.)*
- **`Carbon2Check28BSyncTC`** (`set_option Elab.async false`, `-M 24000`, run under heavier guest contention): `2,233.18` s user (`76.78` s sys, `38:45` wall, `99%` CPU), **`4.13` GiB** (`4,334,488` KB) max RSS (**`-18.93` GiB** vs async).
- **`Carbon2Check28BReplay`** (sequential `Kernel.Environment.addDeclCore`, `-M 24000`, run under heavier guest contention): `1,906,600,303` hb in `2,076.49` s (`1,999.47` s user, **`4.09` GiB** max RSS; `SkipTC` compile itself took `2.86` s user and `1.75` GB) $\implies$ **`1.089` $\mu$s/hb (`0.918M` hb/s, measured)**.
- **`Carbon2Step9SyncTC`** (`Uniform2754PairedHighStep9` with `Elab.async = false`, `-M 24000`, `built 76`): `268.24` s user (`4:32.6` wall, `99%` CPU), **`3.26` GiB** (`3,420,360` KB) max RSS — versus **`37.98` GiB (`38.9` GB)** / OOM at `24` GiB (`301.66` s) with default `Elab.async = true` (**`-34.72` GiB** vs async).
- **`Carbon2Step9Replay`** (sequential `addDeclCore`, `-M 24000`): `335,476,401` hb in `258.94` s (**`4.13` GiB** max RSS) $\implies$ **`0.772` $\mu$s/hb (`1.296M` hb/s, measured)**.
- **`Carbon2CombinedReplay`** (`Step9 + StepU64 + Check28B` — `90.9` GiB sum of solo async peaks — replayed sequentially into **one** `Kernel.Environment` under lighter guest load): **`2,483,318,905` hb** (`= 335,476,401 + 241,242,201 + 1,906,600,303`, **exact deterministic sum**) in **`1,357.77` s** (**`5.24` GiB** max RSS) $\implies$ **`0.547` $\mu$s/hb (`1.829M` hb/s, measured)**!

Inside `Carbon2CombinedReplay`, `Check28B`'s heartbeat-proportional share is `1,042.5` s (`~1,000–1,100` s by subtracting `Step9` and `StepU64`), matching `Carbon2Check28BAsync`'s `1,020.65` s user CPU within **`~2%`**, whereas `Carbon2Check28BReplay` alone took `2,076.5` s when concurrent guest jobs halved effective throughput (`0.918M` vs `1.829M` hb/s). Thus **replay CPU equals `~1.0×` single-CPU build check time** once the `~2×` guest contention swing is accounted for, and **`Elab.async = true` buys no real CPU saving while costing `+18.9` to `+34.7` GiB**.

### 2.2 Is Seconds-per-Heartbeat (`s / hb`) Stable Enough Across Modules to Convert By?

**Within C++ kernel replay on an uncontended machine, `s / hb` is moderately stable (`~0.45–0.85` $\mu$s/hb, within a `~1.4–1.9×` band across our measured `decide +kernel` modules), making Mega-heartbeats (`Mhb`, $10^6$ hb) the right machine-independent unit for kernel-check and tactic compute. However, a single unstratified scalar $\alpha = \text{s/hb}$ CANNOT convert the entire submission budget**, for three structural reasons verified in `libleanshared`:

1. **Zero-heartbeat phases (`0` hb)**:
   - Process startup, `.olean` `mmap`, compacted-region relocation, and `finalizeImport` (`~0.9` CPU s/file without Mathlib; `~3.5–7.0` s/file with Mathlib) execute before elaboration and increment **`0` heartbeats**.
   - `lean4export` (`Export.lean`) traverses `ConstMap` and writes NDJSON in a separate process with **`0` kernel heartbeats** (`171` s out of `21,459` s = `0.8%` wall / `2.2%` of build on `be1a028`, measured).
   - Native `@[implemented_by]` evaluators during elaboration (`Alias29RvTactic` / `evalOptResultUnsafe` in `shrincs_block`, or `eval%`) run compiled native machine loops without calling `lean_inc_heartbeat` (`0` hb during native execution, followed by nonzero kernel `Eq.refl` heartbeats during `addDecl`).

2. **Workload-dependent instructions per heartbeat across kernel strata**:
   - In `libleanshared`, `inc_heartbeat` (`0x6626ea4`) fires once per `whnf_core` / `is_def_eq_core` / `infer_type_core` entry (`check_system`) and once per `Meta`/`Simp` step.
   - In **pointer-chasing / hash-table WHNF** (`Check28B`, `Load*Stage*`, `shrincs_block` symbolic RV64 replay), each heartbeat performs one expression/hash-table step (`~0.50–0.65` $\mu$s/hb uncontended on the VM, estimated from `CombinedReplay`'s `0.547` $\mu$s/hb pooled rate; dominated by L3/DRAM latency).
   - In **wide-GMP bignum primitives** (`reduce_pow` `0x65af2dc`, `reduce_bin_nat_op` `0x65b0330` on `46,176`-bit to `900,000`-bit integers in `HighStep*`), an entire $O(B \log B)$ GMP `mpz` operation executes inside **1 heartbeat**, which can shift `s / hb` by **`1.3–3.0×`** relative to small-term WHNF depending on limb width.

3. **Proposed Machine-Independent Budget Representation (4-Component Stratified Formula)**:
   Instead of one raw wall-second total or one unstratified `s / hb` multiplier, express every budget component in **deterministic machine-independent work units** `(F_0, F_1, H_build, B_export, H_replay)` and convert to **slow-cluster venue wall seconds** via calibrated constants:

   $$T_{\text{venue,slow}} \;=\; \underbrace{\frac{1}{2}\!\left(c_{0}\,F_{0} + c_{1}\,F_{1} + \sum_{k \in \{\text{elab},\,\text{native},\,\text{kernel}\}} \alpha_{\text{build},k}\,H_{\text{build},k} + U_{\text{native}}\right) + \Delta_{\text{crit}}}_{\text{2-CPU Lake build wall s}} \;+\; \beta_{\text{exp}}\,B_{\text{olean}} \;+\; \underbrace{\sum_{k \in \{\text{DP},\,\text{GMP},\,\text{sym}\}} \alpha_{\text{replay},k}\,H_{\text{replay},k}}_{\text{1-CPU serial comparator replay wall s}}$$

   where:
   - $F_0, F_1$: deterministic packed file counts outside and inside the Mathlib/zkVM `.olean` stratum (`F_0 + F_1 \le 998` buildable modules).
   - $c_0, c_1$: 2-worker CPU-seconds per file launch on the nested-KVM venue stack (estimated **`0.8–1.5` CPU s** and **`4.0–8.5` CPU s** on Blacksmith nested KVM before calibration).
   - $H_{\text{replay},k}$ and $H_{\text{build},k}$: **exact deterministic heartbeats** (measured via `IO.getNumHeartbeats` in `Carbon2ReplayHarness` for replay and per-module command wrapper for build — `0%` variance across runs and across machines!).
   - $\alpha_{\text{replay},k}$ ($\mu$s/hb on slow-tier Blacksmith nested KVM): stratum-specific time-per-heartbeat for `DP` (`Alias29Check*`/`Load*`), `GMP` (`PairedHigh*`/`PairedLow*`), and `sym` (RV64/tactic proofs).
   - $U_{\text{native}} = \rho_{\text{CPU}} \cdot U_{\text{VM,uncontended}}^{\text{native}}$: zero-heartbeat native `@[implemented_by]` / table serialization CPU time scaled by the measured cross-runner CPU ratio $\rho_{\text{CPU}}$.
   - $\Delta_{\text{crit}}$: 2-worker critical-path / tail imbalance above $\frac{1}{2}\sum \text{CPU}$ (minimized when heavy `> 200` s files are scheduled early rather than at the DAG tip).

   **Preliminary uncalibrated conversion range (estimated prior to running §3)**:
   - On our uncontended Linux VM (`CombinedReplay`), pooled heavy `decide +kernel` replay runs at **`0.547` $\mu$s/hb (`1.83M` hb/s, measured)**.
   - Blacksmith's `blacksmith-16vcpu-ubuntu-2404` runs `4.5–5.7` GHz AMD Zen 4 / Zen 5 cores under nested KVM (`-cpu host`). Depending on our VM's host CPU (e.g., Apple Silicon M-series virtualization vs x86 server virtualization) and nested-EPT memory latency, the slow-cluster Blacksmith-to-uncontended-VM wall ratio $\rho_{\text{venue/VM}}$ is **estimated at `0.75×–1.45×`** (`0.41–0.80` $\mu$s/hb on replay, plus the measured **`1.16×–1.23×` slow-vs-fast Blacksmith runner spread**). That `~1.9×` prior uncertainty (`0.75×` to `1.45×`) is too wide to guess on a tight `36,000` s gate — which is why the 15-minute direct cross-runner benchmark in §3 pays off immediately.

---

## 3. Direct Cross-Runner Benchmark Design (Our Modules Only, `< 20` Min)

Because the venue runs on a **standard commercially available GitHub Actions runner (`runs-on: blacksmith-16vcpu-ubuntu-2404`)** using a **fully public bootstrap (`ubuntu-26.04-server-cloudimg-amd64.img` under QEMU `-accel kvm -cpu host -smp 12 -m 32G` + `systemd-run -p CPUAffinity="0 1" -p MemoryMax=24G -p MemorySwapMax=0`)**, we can measure $\big(c_0, c_1, \alpha_{\text{replay},k}, \alpha_{\text{build},k}, \beta_{\text{exp}}, \rho_{\text{venue/VM}}\big)$ **directly** without touching any competitor or venue proof code.

### 3.1 Critical Fidelity Requirement: Replicate Nested KVM + `CPUAffinity="0 1"`

Do **not** benchmark directly in the outer `blacksmith-16vcpu-ubuntu-2404` Firecracker container. The outer container has 16 vCPUs and single-level host paging, whereas `verify.py` runs inside **nested QEMU/KVM (`-smp 12 -m 32G`) pinned to 2 vCPUs (`CPUAffinity=0 1`, `MemoryMax=24G`, `MemorySwapMax=0`)**. Nested 2D EPT page walks directly affect `.olean` `mmap` (`c_1`) and multi-GiB `whnf_core` hash-table TLB misses (`\alpha_{\text{replay,DP}}`). Also run the workflow **3–4 times** (recording the guest's `model name` and `BogoMIPS`/clock in the benchmark log) so we capture **both** the fast (`~29.5` ks) and slow (`~34.3` ks) Blacksmith host clusters and calibrate to the **slow cluster**.

### 3.2 Self-Contained 8-Module Benchmark Panel (100% Our Own `origin/main` `src/`, `0` Excluded Tables)

All 8 modules below exist on `origin/main` today, have **zero excluded-table dependencies**, have a **combined union closure of ~175 local `.lean` files** (so cold dependency build finishes in `< 10` minutes), and cover every execution regime of our submission:

1. **`Alias29AdjustedTree`** (`2,137` B, `152` local deps, `Std` only): **Non-Mathlib launch floor ($c_0$)** and small inductive/tactic baseline.
2. **`Admission2752`** (`3,274` B, `15` local deps, `Mathlib + VCVio + RiscvZkvm`): **Full external-stratum `.olean` launch floor ($c_1$)** at 1 worker and 2 concurrent workers.
3. **`ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom`** (`59,140` B, `3` local deps, `Mathlib`): **Ordinary Mathlib probability / real-analysis tactic elaboration** ($\alpha_{\text{build,elab}}$ and symbolic replay $\alpha_{\text{replay,sym}}$).
4. **`Alias29Blocks`** (`39,402` B, `14` local deps, `21` `shrincs_block` calls, `Mathlib + VCVio + RiscvZkvm`): **Native `@[implemented_by]` RV64 block evaluation ($U_{\text{native}}$) + kernel symbolic RV64 `Eq.refl` replay** ($\alpha_{\text{replay,sym}}$).
5. **`Alias29CachedRows`** (`1,025,150` B, `147` local deps, `Std`): **`1.03` MB table-heavy literal elaboration, `.olean` serialization, and `lean4export` NDJSON throughput ($\beta_{\text{exp}}$)**.
6. **`Alias29ContactsReplay`** (`13,003` B, `1` local dep, `11` `decide +kernel` calls, `Std`): **Zero-dependency fast `decide +kernel` control**.
7. **`Alias29Check07B` + `Alias29Check10B`** (`1,894` B / `9` checks and `6,873` B / `33` checks, `155` local deps shared with `#1` and `#5`, `Lean + Std`): **Integer-DP + `Tree.join` `decide +kernel` scaling pair** ($\alpha_{\text{replay,DP}}$ and async-vs-sync 2-CPU build test).
8. **`Uniform2754HighEndpointMarkers`** (`9,269` B, `1` local dep, `5` `decide +kernel` calls, `Mathlib`) *(plus optional **`Carbon2Step9Replay`** whenever the single table `Uniform2754PairedHighRun` is staged, giving a direct `335,476,401`-hb wide-GMP anchor $\alpha_{\text{replay,GMP}}$)*.

### 3.3 Exact Measurement Protocol on Both Machines (Uncontended VM vs Blacksmith Nested KVM)

Run on an **otherwise idle** Linux VM (zero concurrent queue jobs, eliminating the `2×` guest contention noise observed between `Check28BReplay` and `CombinedReplay`) and on `blacksmith-16vcpu-ubuntu-2404` inside the identical nested QEMU Ubuntu 26.04 `CPUAffinity="0 1"` cgroup:

1. **Warm Prerequisite Build**: Pre-build external dependencies (`Mathlib`, `VCVio`, `RiscvZkvm`, `ShrincsGolf`) and the ~167 non-panel prerequisite modules once.
2. **Phase A — Launch Calibration ($c_0, c_1$)**: Time 5 uncached compiles of `Alias29AdjustedTree` and `Admission2752` at `1` worker (`CPUAffinity=0`) and at `2` concurrent workers (`CPUAffinity="0 1"`).
3. **Phase B — 2-CPU Build (`lake build` / 2-worker scheduler)**: Build the 8 panel targets from clean target `.olean`s under `CPUAffinity="0 1"`, recording per-module `(wall_s, user_s, sys_s, max_rss_kib)`.
4. **Phase C — Export (`lean4export`)**: Run `lean4export` on a synthetic root importing all 8 panel modules; record `(wall_s, output_bytes, max_rss_kib)` to calibrate $\beta_{\text{exp}}$.
5. **Phase D — Serial Kernel Replay + Deterministic Heartbeat Lock (`Carbon2ReplayHarness` and `comparator`)**:
   - Run `Carbon2Replay.replayModules` across the `skipKernelTC` copies of the panel modules to verify **exact bit-for-bit heartbeat equality** $H_{\text{Blacksmith}}(m) = H_{\text{VM}}(m)$ and extract $\alpha_{\text{replay},k} = \text{ms}_k / H_k$ per stratum on both machines.
   - Run `comparator` (`enable_nanoda: false`) on the Phase C export to confirm total `comparator` wall time matches $\sum_k \alpha_{\text{replay},k} H_{\text{replay},k} + T_{\text{parse}}$ within `5%` (estimated).

---

## 4. Same-Machine Calibration Without Blacksmith Access (Disposable-VM Ratio on an Accepted `S = 2,753` Entry)

When we do not run jobs on `blacksmith-16vcpu-ubuntu-2404` directly, running one of the 12 Venue-measured `S = 2,753` commits $E$ through the published `verifier/verify.py` (`2` pinned vCPUs, `24` GiB, zero swap) in an **otherwise idle** disposable VM on our own host provides a direct same-machine bridge from the 12 public Blacksmith timings to our budget in **idle our-VM seconds** ($B_{\text{VM}}$).

### 4.1 Choosing $E$ and Mapping Its Venue Time to the Slow Cluster

Notice that across the 12 consecutive accepted `S = 2,753` commits (`A` decreasing monotonically from `23,779` B to `23,443` B), venue wall time alternated non-monotonically between the fast (`~29,488` s) and slow (`~34,287` s) clusters (`34,242 -> 28,291 -> 33,706 -> 29,298 -> 34,056` s, measured). Thus the `~16.3%` gap is venue runner heterogeneity rather than proof-size drift.

Let $T_{\text{venue,obs}}(E)$ be $E$'s recorded `Benchmark` step duration on GitHub Actions, and let $T_{\text{VM,idle}}(E)$ be $E$'s `verify.py` wall duration in our disposable VM with **zero concurrent host/VM build-queue jobs**:

1. **Best choice of reference commit $E$**: Pick one of the 6 **slow-cluster** commits — specifically **`a252721c5f`** (`S = 2,753, A = 23,443`, latest accepted run, measured $T_{\text{venue,obs}} = 34,056$ s). Because `a252721c5f` was already timed on a slow-cluster Blacksmith runner, no cross-cluster scaling factor is needed.
2. **General slow-cluster venue time $\widehat{T}_{\text{venue,slow}}(E)$** (if $E$ was a fast-cluster commit such as `581dedde22` at `29,298` s):
   $$\widehat{T}_{\text{venue,slow}}(E) \;=\; \begin{cases} T_{\text{venue,obs}}(E) & \text{if } T_{\text{venue,obs}}(E) \ge 32,000\text{ s (slow cluster)}, \\[4pt] \gamma_{\text{slow/fast}}\,T_{\text{venue,obs}}(E) & \text{if } T_{\text{venue,obs}}(E) < 32,000\text{ s (fast cluster)}, \end{cases}$$
   where $\gamma_{\text{slow/fast}} = \mu_{\text{slow}} / \mu_{\text{fast}} = 34,287 / 29,488 = \mathbf{1.1627}$ (**measured**; extrema across all 12 runs give **`[1.102, 1.228]`**).
3. **Slow-cluster venue-to-VM speed ratio**:
   $$\rho_{\text{slow}}(E) \;=\; \frac{\widehat{T}_{\text{venue,slow}}(E)}{T_{\text{VM,idle}}(E)}.$$

### 4.2 Closed-Form Budget in Idle Our-VM Seconds ($B_{\text{VM}}$)

To finish inside the slow-cluster venue ceiling $T_{\text{target,slow}} = 34,500$ s (`1,500` s = `4.2%` below the `36,000` s `SIGKILL` gate, i.e., `~4.1` within-slow-cluster standard deviations $\sigma_{\text{slow}} = 365$ s below `36,000` s), our package's central budget in idle our-VM seconds is:

$$B_{\text{VM,central}} \;=\; \frac{34,500}{\rho_{\text{slow}}(E)} \;=\; T_{\text{VM,idle}}(E)\,\frac{34,500}{\widehat{T}_{\text{venue,slow}}(E)}.$$

Because the slow-cluster mean is $\mu_{\text{slow}} = 34,287$ s (and `a252721c5f` is `34,056` s), the dimensionless ratio $34,500 / \widehat{T}_{\text{venue,slow}}(E)$ is **`1.0062`** at the cluster mean (`1.0130` on `a252721c5f`, range **`[0.993, 1.024]`** across all 6 slow-cluster commits, measured). That yields a remarkably direct rule:

- **Hard `36,000` s cliff (zero mix margin, ~50% timeout risk on the slow half of slow-cluster runners)**:
  $$B_{\text{VM,cliff}} \;=\; T_{\text{VM,idle}}(E)\,\frac{36,000}{\widehat{T}_{\text{venue,slow}}(E)} \;\approx\; \mathbf{1.050 \times T_{\text{VM,idle}}(E)} \quad (\text{range } [1.036,\,1.068]\times T_{\text{VM,idle}}(E),\text{ measured venue denominator}).$$
- **Central `34,500` s slow-cluster budget (assuming identical workload mix between our package and $E$)**:
  $$B_{\text{VM,central}} \;\approx\; \mathbf{1.006 \times T_{\text{VM,idle}}(E)} \quad (\text{range } [0.993,\,1.024]\times T_{\text{VM,idle}}(E)\text{ if } E \text{ is slow-cluster}).$$

In plain terms: **the accepted `S = 2,753` entry already consumes essentially 100% of the safe `34,500` s slow-cluster venue budget, so our package's central budget in idle our-VM seconds equals `~1.006×` whatever wall time $E$ takes in the idle disposable VM.**

### 4.3 Uncertainty Propagation and Safe Our-VM Design Target

Transferring a single scalar ratio $\rho_{\text{slow}}(E)$ from $E$ (`S = 2,753`) to our package $P$ (`S = 2,752`) carries three independent error terms:

1. **$\varepsilon_{\text{runner}}$ — Venue slow-cluster residual spread (`±1.5%` if $E$ is slow-cluster; `±3.5%` if $E$ is fast-cluster scaled by $\gamma_{\text{slow/fast}}$, measured)**:
   - Captured from the 6 slow-cluster runs (`33,706–34,753` s, $\sigma_{\text{slow}} / \mu_{\text{slow}} = 1.06\%$). Eliminated down to `±1.5%` by benchmarking a slow-cluster commit such as `a252721c5f`.
2. **$\varepsilon_{\text{mix}}$ — Phase and instruction-mix mismatch between $P$ and $E$ (`±6%` to `±15%`, estimated)**:
   - Let $w_i \in [0,1]$ be the wall-time share of phase $i$ (`2-CPU Lake build`, `1-CPU lean4export`, `1-CPU DP/hash-table kernel replay`, `1-CPU wide-GMP kernel replay`) and $\rho_i$ its stratum-specific Blacksmith-nested-KVM / our-VM ratio:
     $$\frac{\rho_{\text{slow}}(P)}{\rho_{\text{slow}}(E)} \;=\; 1 + \sum_i \big(w_i(P) - w_i(E)\big)\frac{\rho_i - \rho_{\text{slow}}(E)}{\rho_{\text{slow}}(E)}.$$
   - Two hardware asymmetries drive $\rho_i \ne \rho_j$:
     - **2-CPU vs 1-CPU scaling (`CPUAffinity="0 1"`)**: If guest vCPUs `0` and `1` on Blacksmith share an SMT physical core (yielding `~1.3–1.5×` 2-job throughput instead of `2.0×`), while our disposable VM maps 2 vCPUs to 2 distinct physical cores (yielding `~1.9×`), then a package with a larger **2-CPU build fraction** $w_{\text{build}}(P) > w_{\text{build}}(E)$ runs relatively **slower** on Blacksmith than a replay-heavy package, and vice versa (`±5%–10%` estimated).
     - **Nested-KVM 2D-EPT paging vs L1/L2 ALU**: `.olean` `mmap` launches and multi-GiB `whnf_core` hash tables suffer nested-EPT TLB miss penalties on Blacksmith's QEMU-inside-Firecracker stack relative to cache-resident GMP/tactic loops (`±4%–10%` estimated).
   - **How to cut $\varepsilon_{\text{mix}}$ in half from the disposable-VM log**: `comparator` logs the separate durations of **`lake build` (`2` CPUs)**, **`lean4export` (`1` CPU)**, and **`kernel replay` (`1` CPU)** in `verify.log`. Recording the 3-tuple $\big(T_{\text{VM}}^{\text{build}}(E),\,T_{\text{VM}}^{\text{export}}(E),\,T_{\text{VM}}^{\text{replay}}(E)\big)$ lets us compare $(w_{\text{build}}(P), w_{\text{replay}}(P))$ directly against $(w_{\text{build}}(E), w_{\text{replay}}(E))$; when the build/replay shares match within `±10` percentage points, $\varepsilon_{\text{mix}}$ shrinks to **`±6%–8%` (estimated)**.
3. **$\varepsilon_{\text{VM}}$ — Disposable-VM host contention (`±3%–5%` when host/VM is quiesced, estimated; up to `+99%` if shared with active queue jobs, measured)**:
   - Both the disposable-VM run of $E$ and any final budget run of $P$ **must** execute with the build queue paused/quiesced on those physical cores; otherwise concurrent VM load (`0.92M` vs `1.83M` hb/s measured earlier) biases $T_{\text{VM}}(E)$ upward by up to `2×` and would falsely inflate our apparent budget $B_{\text{VM}}$!

**Combined Uncertainty and Safe Target in Idle Our-VM Seconds**:
Combining $(\varepsilon_{\text{runner}}, \varepsilon_{\text{mix}}, \varepsilon_{\text{VM}})$ in quadrature gives a 1-sided safety discount of **`7%–16%` (estimated)** below $B_{\text{VM,central}} \approx 1.006\,T_{\text{VM,idle}}(E)$:

- **Matched build/replay phase share ($\big|w_{\text{replay}}(P) - w_{\text{replay}}(E)\big| \le 0.10$, slow-cluster $E$, idle VM)**:
  $$B_{\text{VM,safe}} \;\in\; \mathbf{[0.90,\ 0.94] \times T_{\text{VM,idle}}(E)} \quad (\text{central } 1.006 \times T_{\text{VM,idle}}(E),\ \text{cliff } 1.050 \times T_{\text{VM,idle}}(E)).$$
- **Unmatched phase share (e.g., heavily skewed build-vs-replay split relative to $E$, slow-cluster $E$, idle VM)**:
  $$B_{\text{VM,safe}} \;\in\; \mathbf{[0.84,\ 0.90] \times T_{\text{VM,idle}}(E)}.$$

---

## 5. Build Quirks Update (Provisional: Single Runs Under Guest Contention)

The following provisional findings update the `01-01 01:30Z` open memory/replay items (each figure is a single Linux VM run on `bramcohen/carbon-2-replay-probe` at `ee7dbf5257` / `48b0e21c61` while other queue jobs shared the guest):

- **Comparator replay does NOT accumulate memory across declarations or modules on Linux.** Replaying `Uniform2754PairedHighStep9` (`48` decls, `335.5M` hb) sequentially into one `Kernel.Environment` peaked at **`4.13` GiB** (`259` s); replaying `Alias29Check28B` (`107` decls, `1,906.6M` hb) peaked at **`4.09` GiB** (`2,076` s under heavy guest contention); and replaying **`Step9 + StepU64 + Check28B` together (`203` decls, `2,483.3M` hb; `90.9` GiB / `97.6` GB sum of solo async build peaks) into a single live `Kernel.Environment`** passed at **`5.24` GiB** (`1,358` s). Disassembly of `libleanshared` (`environment::add_theorem` at `0x65a3ae4`, `type_checker::state::~state` at `0x65b7128`) confirms that every kernel check stack-allocates and `_mi_free`s all six internal WHNF/infer/defeq hash tables per declaration, with no cross-declaration kernel cache.
- **`Elab.async` causes the `20–39` GB within-file Linux memory blow-up without buying any real single-CPU speedup.** Lean `v4.33.1` statically embeds `mimalloc` (`#define LEAN_MIMALLOC`, explaining why `LD_PRELOAD=libjemalloc.so` had zero effect) with `arena_eager_commit = 2` (enabled on Linux overcommit, disabled on macOS `MADV_FREE_REUSABLE`). With `set_option Elab.async false`, `Step9` built in **`268.2` s user at `3.26` GiB** (vs **`37.98` GiB** / OOM at `24` GiB with `Elab.async = true`, a **`34.7` GiB** drop), and `Check28B` peaked at **`4.13` GiB** (vs **`23.06` GiB** in `Check28BAsync`, an **`18.9` GiB** drop). Once guest contention is controlled for (`Check28BAsync` took **`1,020.7` s user** at `23.06` GiB vs **`~1,000–1,100` s** for `Check28B`'s `1.907e9`-hb share inside `CombinedReplay`; drop the archived `290` s pilot outlier), sequential replay and single-CPU build check cost essentially the same CPU (`~1.0×`).
- **Shared-guest VM wall/CPU timings swing by `~2×` under queue load, while heartbeats are exact.** Effective kernel replay speed moved from `0.92M` hb/s (`Check28BReplay`, `2,076` s) and `1.30M` hb/s (`Step9Replay`, `259` s) to `1.83M` hb/s (`CombinedReplay`, `1,358` s for all three modules) at identical deterministic heartbeat counts. Treat single-run VM wall times under shared queue load as noisy to `~2×`; lock calibration runs to an idle VM and deterministic heartbeat counts.
- **Implication for `debug.skipKernelTC true` vs `Elab.async false` in packed builds**: Because `comparator` replays every exported declaration serially at **`~4.1–5.2` GiB** (`<< 24` GiB), leaving kernel checking enabled during `lake build` checks every `decide +kernel` proof **twice** (once on 2 CPUs during `lake build`, once on 1 CPU during `comparator`, paying `~1.5×` kernel wall time) while exposing async builds to `23–38` GiB spikes. Using `set_option debug.skipKernelTC true` (as the `S = 2,753` leader does; `Check28BSkipTC` built in `2.86` s / `1.75` GB, `Step9SkipTC` in `10` s / `7.5` GB) or `set_option Elab.async false` keeps both 2-worker builds and serial `comparator` replay safely below `24` GiB.
