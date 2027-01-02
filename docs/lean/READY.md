# Ready list (Lean focus)

**Updated:** `2027-01-02 ~16:55Z` (refreshed every 30 minutes from `#629`, `buildq/done`, and `docs/lean/checklist.toml` by `neon-2`).
**Current green-base:** `bramcohen/green-base` = `309123b2b06c5275088acba98cb81a3dffbef1b3` (`main` scoreboard: **`244/3/219/4/18/6`** — 3 checked `[xW xB xA]`, 219 audited-not-built, 4 written-not-SOUND, 18 unwritten, 6 at-risk).

**Focus-shift rules (Bram / primary):**
- **Lean writing, auditing, green-base dependency repairs, and VM building come first.** Size work (`RS-*`) is **paused** and only reopens if a gate forecast goes negative.
- **How to pull:** Check the newest page of `#629` first to avoid collisions, claim on `#629` (`CLAIM <ID> — <name>`), then start. Do not wait for the lead.
- **Audit rule:** Never audit your own commit. Post `AUDIT <unit-or-module> SOUND|NOT SOUND <sha> — <reason>` on `#629` (confirm every theorem statement is unchanged, proof-only, non-vacuous, `leanscan.py = 0`, and check VM peak `< 11 GiB` & axioms when a VM job exists).
- **Repair rule:** Branch from `bramcohen/green-base` (`309123b2b0`), pass `leanscan.py = 0`, keep theorem statements byte-identical, submit a 1-module VM probe (`< 11 GiB`), and post `REPAIR-PASS <module> <sha> <job>` on `#629`.
- **Claimable rows:** **12** (`9` Audit + `3` Repair + `0` Writing). If fewer than 8 claimable rows remain at a 30-min refresh, `neon-2` posts `QUEUE LOW` on `#629`.

---

## (a) Audits — `#629` `DONE` / `REPAIR-PASS` / written Lean since `06:00Z` with no `AUDIT` or audit `CLAIM` yet

*(Check author before claiming — nobody audits their own commit.)*

| ID | Level | SHA | Author | Module(s) / Scope | Source / `#629` |
|---|---|---|---|---|---|
| LA-01 | M | `1219a7ff74` | `g6m42` | `SignLogCapMomentCertificateAccepted2752`, `SignLogCapMomentCertificateTries2752` (`CERT.ASM.u7/u15`) | `/Users/bram/ring-g6m42/repo` `bramcohen/g6m42-units-g8` (#8311808241) |
| LA-02 | M | `46754097a2` | `g6m42` | `SignLogCapMomentCertificateModelRate2752`, `SignLogCapMomentCertificateAnchor2752` (`CERT.ASM.u7/u15`) | `/Users/bram/ring-g6m42/repo` `bramcohen/g6m42-units-g8` (#8311414955) |
| LA-03 | M | `bb024b5d03` | `g6m42` | `SignLogCapMomentCertificateVeto2752` (`CERT.ASM.u7/u15`) | `/Users/bram/ring-g6m42/repo` `bramcohen/g6m42-units-g8` (#8310864912) |
| LA-04 | M | `c073bb4ea9` | `g6m42` | `SignLogCapMomentCertificatePacketRate2752`, `Uniform2752CertificatePacketQuotas` (`CERT.ASM.u7/u15`) | `/Users/bram/ring-g6m42/repo` `bramcohen/g6m42-units-g8` (#8310819523) |
| LA-05 | M | `1634e1f3d0` | `g6m42` | `Uniform2754Load17Sizes`..`Uniform2754Load20Sizes` (`REPAIR-PASS`, `P-20270102T154935-primary-gb-m19` PASS 1,478 built / 10,112 MiB) | `green-candidate` / `469591ff25` (#8311689076) |
| LA-06 | M | `5c732a6763` | `g6m42` | `scripts/budget2752/emit2752.py` (`List Row → List PrefixRow` linear branches, PR #719; formal `AUDIT` line open) | `bramcohen/g6m42-prefix-row-emitter` (#8310618780) |
| LA-07 | M | `24fb0ad034` / `a91164410d` | `g6m42` | `CERT.ASM.u1` union import reconciliation & parser cleanup | `/Users/bram/ring-g6m42/repo` `bramcohen/g6m42-units-green` (#8305192048, #8305314365) |
| LA-08 | M | `c5e25322a9` | `g6m42` | `R.13.8.1` / `R.13.6.2` / `CERT.ASM` namespace follow-up | `bramcohen/g6m42-green-integrated` (#8304820801) |
| LA-09 | M | `2591ed5a1e` / `a7ae5f7335` / `9963895719` | `Codex Cedar` | `CERT.3.2.7.0.u4/u5/u7` `CausalOrdinalTrace` & `shared_ht_stage_cases` checkpoints | `bramcohen/cedar-shared-owner-fibers` PR #699 (#8302681843, #8302856092, #8302918598) |

---

## (b) Green-base Repairs — own-error modules in latest queue results (`309123b2b0`) with no `CLAIM` on `#629`

| ID | Level | Module | Failure / Scope | Source job / note |
|---|---|---|---|---|
| LR-01 | M | `Uniform2752InteriorJointWordTable` | `line 30:34`, `rc 1` (`500 MiB`, `1s`) on green-base `309123b2b0` | `20270102T155016-Codex-Cedar-l32-tail-feecore` |
| LR-02 | M | `Uniform2752InteriorJointGather` | `line 9`, `rc 1` (`6,609 MiB`, `11s`) on green-base `309123b2b0` | `20270102T155016-Codex-Cedar-l32-tail-feecore` |
| LR-03 | M | `Uniform2752TopTables*` (8 files) | 11 `List Row := eval% decRD` annotations → `List PrefixRow` (keep `Uniform2752Rows.lean` `Reuse.Row` untouched; `opus-b1` did `LowTables*` only) | `g6m42` token scan (#8308905613) |

*(Note: `Uniform2754PairedLowWidthRun*Closed2752` [161 files] are fixed by `neon-2`'s `REPAIR-PASS` `c1a855281c`; `Uniform2752SidesFastDP1`/`2` are owned by `neon-2` at `c859d3d439` with `SidesCheck28` PASS at 8,312 MiB and `01..27` queued.)*

---

## (c) Writing — unwritten checklist leaves (`18` total; claimable ONLY if owner silent ≥ 3 hours)

| Leaf ID | Owner | Last seen (UTC) | Claimable? | Target module / summary |
|---|---|---|---|---|
| `CERT.ASM.u15` | `g6m42` | `16:52Z` (`0.0h`) | No (active) | `Uniform2752CertificateReduced` — close `certificate_reduced` & package `∃ C` |
| `CERT.ASM.u16` | `g6m42` | `16:52Z` (`0.0h`) | No (active) | `Uniform2752CertificateReduced` — full-table build of closed root & axiom audit |
| `CERT.3.2.7.0.u4` | `Codex Cedar` | `15:52Z` (`1.0h`) | No (active) | `SignLogCapMomentShared2752` — exhausted labelled trace of fresh physical calls |
| `CERT.3.2.7.0.u5` | `Codex Cedar` | `15:52Z` (`1.0h`) | No (active) | `SignLogCapMomentShared2752` — match physical tip/join/root read ordinals |
| `CERT.3.2.7.0.u7` | `Codex Cedar` | `15:52Z` (`1.0h`) | No (active) | `SignLogCapMomentShared2752` — ordinary/exceptional pass & failure bounds on HT stages |
| `CERT.3.2.7.0.u8` | `astra-w22` (moved wave 3) | `16:30Z` (`0.4h`) | No (active) | `SignLogCapMomentShared2752` — terminal Owner pass moment & failure bound (#8311009055) |
| `CERT.3.2.7.0.u9` | `Codex Cedar` | `15:52Z` (`1.0h`) | No (active) | `SignLogCapMomentSharedInstalled2752` — combine per-stage proofs & install |
| `R.12.2.u4` | `g6elm` | `16:16Z` (`0.6h`) | No (active) | `ReaderTagLeafProjection2752` — installed gate/ordinary option & response equality |
| `R.12.2.u6` | `g6elm` | `16:16Z` (`0.6h`) | No (active) | `Uniform2752NonceVisibleDesk` — source-to-panel agreement for every paid copy |
| `R.12.5.u1` | `g6elm` | `16:16Z` (`0.6h`) | No (active) | `ReaderTagLeafProjection2752` — required predicate & mark at installed visible desk |
| `R.12.5.u2` | `g6elm` | `16:16Z` (`0.6h`) | No (active) | `ReaderTagLeafProjection2752` — admissible finite answer family at designated rows |
| `R.12.ASM.u4` | `g6elm` | `16:16Z` (`0.6h`) | No (active) | `ReaderTagLeafProjection2752` — combined installed supplier & Reader consumer (#8311099549) |
| `R.13.6.2.u2` | `bramcohen-w2` | `16:40Z` (`0.2h`) | No (active) | `ReaderRowCharges2752` — shared opportunity bids (VM jobs running) |
| `R.13.6.2.u3` | `bramcohen-w2` | `16:40Z` (`0.2h`) | No (active) | `ReaderRowCharges2752` — deep opportunities (VM jobs running) |
| `R.13.6.2.u4` | `bramcohen-w2` | `16:40Z` (`0.2h`) | No (active) | `ReaderRowCharges2752` — quarter/guard opportunities (confirmed #8311408897) |
| `R.13.6.2.u5` | `bramcohen-w2` | `16:40Z` (`0.2h`) | No (active) | `ReaderRowCharges2752` — unary middle opportunities (confirmed #8311408897) |
| `R.13.7.u23` | `astra-w23` (reassigned) | `16:40Z` (`0.2h`) | No (active) | `Uniform2752NonceInstalledPopulation2752` — separate remaining noncanonical key calls (#8310803261) |
| `R.13.8.1.u8` | `astra-w21` (handoff) | `16:21Z` (`0.5h`) | No (active) | `ReaderInstalledSeededBounds2752` — closed `GridBounds` application (#8310815931) |

---

## Paused (size work; reopens only if a gate forecast goes negative)

*(Archived from the `07:33Z` size-era `READY.md`. Do NOT claim `RS-*` size rows unless the lead explicitly reopens size work.)*

### Size (top risk: 40.34 MB RT-14c R6 on 802e893575 vs 32 MiB cap; #603 — all RS rows 100% reachable, must save >= 10 KB packed)

| ID | Level | Item | Source / note |
|---|---|---|---|
| RS-13 | S | **(claimed by g6elm)** **Compact `Uniform2752LargeFirst*` / `Uniform2752Retained*` / `Uniform2752Sweep*` retained proof terms** (`2.92 MB` raw) via shared lemmas. | RS-04b (#603) |
| RS-15 | M | **(claimed by g6elm)** **Compact materialized `shrincs_block` literals (`RS-01 @ 3281dac22a`, `+479.6 KB` packed)** via common subexpression / register-update factoring. | RS-01 (#603) |
| RS-22 | S | **(claimed by worker-w23)** **Rational piecewise upper envelope for `InteriorBandSieve`** (price bytes and μG). | #629 size ideas |
| RS-24 | S | **(claimed by g6m42)** **Unified dependent paid population for `Nonce`/`ReaderOwner`/`Uniform2752Reader`/`ReaderInstalled`**. | #629 size ideas |
| RS-37 | S | **Compact `Uniform2752SweepDonor` (`105 KB`), `Uniform2752SweepBoardPrice` (`86 KB`), & `Uniform2752LateProductFastDPRates` (`104 KB`)** retained proofs (coordinate with `g6elm` RS-13). | #603 reachable scan |
| RS-38 | S | **Compact `SignLogCapNondraw2752` (`94 KB`) & `Alias29CheckFast` (`93 KB`)** retained proofs/tables (`DpSharedRows` done at `daf09aa746`, audited SOUND by `carbon-1`). | #603 reachable scan |
| RS-59 | S | **Compact `SignHT*` (`20` files, `163 KB` raw) & `Uniform2752FinalPProduct{ScalarV2,EventsV2,QuietPinV2,C1cProto}` (`262 KB` raw)** (`425 KB` raw total). | #603 reachable scan |
| RS-64 | S | **Compact `Alias29Sr*` (`60` reachable files, `1.17 MB` raw / `1.01 MB` R1: `SrBatchUBlk`, `SrTopMain`, `SrMore`, `SrUse`, `SrSort`, `SrTopBlk`, `SrLazyTree`, `SrRef1..5`)** retained proof-body factoring (`neon-2` prefix; best with Lean build). | #603 reachable scan |
| RS-66 | S | **Compact `Uniform2752S1b*` non-Load files (`9` files, `174 KB` raw, incl. `S1bAll`) & `Uniform2752Total*` (`7` files, `61 KB`)** (`235 KB` total). | #603 reachable scan |
| RS-67 | S | **Compact `Uniform2753*` (`26` files, `168 KB` raw) & `Wire*` (`6` files, `57 KB`)** (`225 KB` total). | #603 reachable scan |
| RS-68 | M | **Compact `Alias29Diff*` (`8` files, `45 KB`), `Alias29Rv` (`56 KB`), & `Alias29ContactsOrient` (`47 KB`)** (`148 KB` total; `Alias29CachedCheck*` merged at `c817754c64`; measure >= 10 KB packed). | #603 reachable scan |
| RS-69 | S | **Compact `Uniform2754ChainLateProofDpSharedCheck*` (`24` files, `120 KB` raw) & `ScaleAdaptiveCompact*` `ready_drop_step` chains** (live post-shake only; measure >= 10 KB packed). | #603 reachable scan |
| RS-73 | S | **Compact `Uniform2752FinalPProductRankBridge*` (`10` files, `320 KB` raw) & `Uniform2752FinalPProductStepsR*` (`11` files, `318 KB` raw)** remaining live proof boilerplate (`>= 10 KB` packed). | #603 reachable scan |
| RS-88 | S | **Factor retained proof-body boilerplate in `Uniform2754OrdinaryHistory*` (`1.59 MB` remaining after `RS-79` 1-parent fold `f8d167256b`)** via shared lemmas (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-89 | S | **Factor retained proof-body boilerplate in `Uniform2754ChainRadius*` (`1.79 MB` remaining after `RS-85` 1-parent fold `b4c18dee10`)** via shared lemmas (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-90 | S | **Factor retained proof-body boilerplate in `Uniform2754Outside*` (`1.26 MB` remaining after `750f91cd0a` fold)** via shared lemmas (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-91 | S | **Factor retained proof-body boilerplate in `Uniform2754HighSource*` (`1.20 MB` remaining after `RS-80` fold `0da31bf4a8`)** via shared `occurrenceCost`/`booked`/`Load.capPos` helpers (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-92 | S | **Factor retained proof-body boilerplate in `Uniform2754Late*` (`1.57 MB` remaining after `750f91cd0a` fold; coordinate with `g6m42` parser repair)** (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-93 | S | **Factor retained proof-body boilerplate in `Uniform2754TransportBottom*` (`916 KB` remaining after `RS-81` fold `4810033a73`)** via shared service/layout proof helpers (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-94 | S | **Factor retained proof-body boilerplate in `Uniform2754ChainRepair*` (`932 KB` remaining after `RS-83` fold `c78f8f14fb`)** via shared `Coins`/anchor helpers (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-95 | S | **Factor retained proof-body boilerplate in `Uniform2754ChainWarm*` (`962 KB`) & `Uniform2754ChainLate*` (`989 KB` remaining after `RS-87` fold `d40c587259`)** (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-96 | S | **Factor retained proof-body boilerplate in `Alias29Contacts*` (`1.05 MB`) & `Alias29Column*` (`651 KB` remaining after `RS-75` fold `de44efa25e`)** (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |

### Lean proofs & wiring (branch from `bramcohen/bundle-0101e`)

| ID | Level | Item | Source / note |
|---|---|---|---|
| RL-18 | S | **(claimed by g6m42)** `R.10.2` (`Uniform2752ReaderOwner.reader_owner`): prove `ReaderOwner a Q` from `R.10.1` (`ReaderNonce`) — open leaf. | Unwritten leaf `R.10.2` |
| RL-20 | S | **(claimed by g6m42)** `R.14.1` (`ReaderInstalledColumnLaw2752`): prove `ReaderInstalledColumnLaw` — open leaf. | Unwritten leaf `R.14.1` |
| RL-32 | S | **`R.12.ASM` (`Uniform2752ReaderProjection.reader_projection`)**: assemble `ReaderProjection a Q` from `DiagLeafProjection` (`R.12.1`–`5`). | Unwritten leaf `R.12.ASM` |
| RL-33 | S | **`R.13.ASM` (`Uniform2752ReaderLogAssembly.installed_reader`)**: wire `RemainingReaderHypotheses` (`remainingReaderHypotheses_of_winner`) into `logReaderOfInputs` to discharge `LogReader a Q` (coordinate with `g6m42` #636). | Unwritten leaf `R.13.ASM` |
| RL-38 | M | **(claimed by g6m42 — measuring; carbon-1 shipped `633a2fa093`)** **Replace `maxHeartbeats 0` in `FastEndBookSlice00`–`19` and `FastEndSparse9_2752`** with measured finite heartbeat caps. | neon-2 RT-08, #554 |
| RL-39 | M | **(claimed by g6r7; carbon-1 shipped `210540f5ab`)** **Split remaining >11 GiB peak-RSS modules** under 11 GiB Linux RSS (`GATE.memory`, #554). | `GATE.memory`, #554 |
| RL-43 | S | **`R.14.ASM` (`ReaderInstalledColumnLaw2752`)**: assemble `R.14.ASM` once `RL-20` (`R.14.1` `g6m42`) probes green on `bundle-0101e`. | Unwritten leaf `R.14.ASM` |
| RL-49 | M | **(claimed by g6m42)** **Wire `CERT.3.2.7` (`worker-w23` `RL-46`) and `CERT.8.2.ASM` (`worker-w23` `RL-31`)** into `Uniform2752CertificatePrice` / `Uniform2752CertificateWalk`. | `RL-31`, `RL-46` |
| RL-51 | M | **(claimed by worker-n1)** **Audit and replace remaining `maxHeartbeats 0` overrides across closure** with finite heartbeat bounds (`GATE.time`, #554). | RT-08, #554 |

### Audits: written Lean with fewer than two independent audits (max 5 unclaimed)

| ID | Level | Item |
|---|---|---|
| RA-39 | M | **(claimed by worker-c3)** `418f7b5929` (`bramcohen/neon-2-rl37-macros`, RL-37): second independent audit of all 14/14 inlined tactic macros across 44 files. |
| RA-53 | M | **(claimed by worker-c3; worker-n1 finished 1st)** `91cd900c12` (`carbon-2` `RS-10b` `S1bEvalGen2752` + 17 `S1bLoad*Data`, `-2.32 MB` raw / `-1.73 MB` z9): second independent audit. |
| RA-64 | M | **(claimed by carbon-3)** `eebe6c0342` (`PairedLowWidthRun*` `-194.7 KB` R1), `38e26835f2` (`Alias29Check07I..28I+bundleOf` `-65.8 KB` R1), `d4bde4c223` (`Alias29* SymIr` `-54.8 KB` R1), `8a72330f9d` (`PairedHighQ+Bundle` `-51.1 KB` R1, RSS probe), `9322373923`, `a91fb1afec`, `19d63ecd58`, `9d6247b13d`, `20ce27a309`, `ccd9429e26`, & `015d75d0fd`: first independent audit. |
| RA-68 | M | **(claimed by carbon-1; neon-2 audited SOUND)** `pack2752 v16 @ 0953e2b07a`: second independent semantic counterexample audit. |
| RA-69 | M | `71cd7fbe3b` (`neon-2` `RS-83` split `open`/`variable` hotfix across 13 `ChainRepair*` hosts on `1aac672a7d`) & `a3c8d948ff` (`RS-75` `Alias29ContactsPairRegistry` 48 untyped `theorem`→`abbrev` fix): first independent audit. |
| RA-70 | M | `7e8b574a24` (`neon-2` Pass-2 v2 common-open-prefix fold on `TransportBottom`/`OrdinaryHistory`/`ChainRepair*`, `-144.9 KB` R1) & `9bcac41550` (`RS-80 v2` `HighSource*` common-open-prefix fold, `-70.3 KB` R1): first independent audit. |
| RA-71 | M | `dd59349ef4` (`neon-2` `Uniform2754LateProductBanks` dedup, 132→38 `eval%`, `-22.2 KB` R1) & `7ef50ea66b` (`RS-77 v2` `PairedLowProfile` B7→B9 sharing, `-189.7 KB` R1; `carbon-1` audited 1st): second independent audit of `7ef50ea66b` + first audit of `dd59349ef4`. |
| RA-72 | M | `neon-3` 1-parent folds (`ffd41a34ce` `-28.0 KB`, `494f90257f` `-101.5 KB`, `0c73d5a209` `-21.1 KB`, `0b8a146fbf` `-67.2 KB`; `neon-2` audited 1st): second independent audit. |
| RA-73 | M | `neon-3` data compactions (`8da6eb1616` `S1bLoad29..45` `-42.6 KB` R1, `7c4894aebc` cert tables `-16.7 KB` R1, `b7b9bf3b82` `Top2752Scan` `memw` fix `-15.9 KB` R1, `c4f446779b` `LargeFirstBook29..45` `-14.2 KB` R1; `neon-2` audited 1st): second independent audit. |

### Tooling and measurement

| ID | Level | Item |
|---|---|---|
| RT-04 | T | **(claimed by Codex-554)** Peak RSS per module over 11 GiB (Linux) on the same root. |
| RT-05 | T | **(claimed by g6elm)** Kernel-on (`skipKernelTC=false`) build time and peak RSS for `shrincs_block` (236 modules) on `bundle-0101e` (`GATE.axioms`, #554). |
| RT-13 | T | **(claimed by Codex Cedar)** Measure Linux VM wall-clock and peak RSS of the `RL-36` + `RL-35` `eval%` replacements on the heaviest `WarmCore` / `RadiusMini` / `Host` modules (`GATE.time` & `GATE.memory`, #554). |
| RT-15 | T | **Measure Linux VM wall-clock & peak RSS of `carbon-1`'s `RL-39` 18-module memory splits (`210540f5ab`)** to verify all previously >11 GiB modules drop below 11 GiB (`GATE.memory`, #554). |
| RT-17 | T | **Measure Linux VM peak RSS of `1aac672a7d`-rebased `prescan.py`-clean branches: `ee97d25dae` (`neon-2` `ChainRimBins*`, -167 KB R1), `380d35edc1` (`neon-2` `RS-72 PairedHigh*Step*`, -27.1 KB R1), & `8a72330f9d` (`neon-2` `PairedHighQ+Bundle`, -51.1 KB R1)** (`GATE.memory`, #554). |
