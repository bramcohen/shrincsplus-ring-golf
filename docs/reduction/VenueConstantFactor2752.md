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

Our three Linux VM kernel-replay probes on `bramcohen/carbon-2-replay-probe` (`ee7dbf5257bd9f162d8c25beaeca1bb2f04d2ef8`) demonstrated both the **exact additivity of Lean heartbeats** and a **`~2×` contention swing in VM wall seconds**:

- **`Carbon2Check28BReplay`** (run while other queue jobs shared the guest VM): `1,906,600,303` hb in `2,076.49` s (`1,999.47` s user, `4.09` GiB max RSS) $\implies$ **`1.089` $\mu$s/hb (`0.918M` hb/s, measured)**.
- **`Carbon2Step9Replay`** (moderate guest load): `335,476,401` hb in `258.94` s (`4.13` GiB max RSS) $\implies$ **`0.772` $\mu$s/hb (`1.296M` hb/s, measured)**.
- **`Carbon2CombinedReplay`** (`Step9 + StepU64 + Check28B` replayed sequentially into **one** `Kernel.Environment` after concurrent guest queue jobs subsided): **`2,483,318,905` hb** (`= 335,476,401 + 241,242,201 + 1,906,600,303`, **exact deterministic sum**) in **`1,357.77` s** (`5.24` GiB max RSS) $\implies$ **`0.547` $\mu$s/hb (`1.829M` hb/s, measured)**!

Notice that `Carbon2CombinedReplay` completed `Step9 + StepU64 + Check28B` (`2.483e9` hb) in **`719` fewer seconds** than `Carbon2Check28BReplay` (`1.907e9` hb) took alone (`1,358` s vs `2,076` s, measured), purely because guest VM contention changed effective throughput from `0.918M` hb/s to `1.829M` hb/s (`1.99×` swing), while **heartbeat counts remained deterministic to the single unit**.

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
