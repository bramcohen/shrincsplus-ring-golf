# Full-Scope Size Gate Sheet (2,752 Bytes)

Living size gate sheet for the `bramcohen/shrincsplus-ring-golf` 2,752-byte Lean 4.33.1 submission.
Venue limits (`verifier/verify.py`): **`33,554,432` B (`32.000` MiB)** total source bytes, **`8,388,608` B (`8.000` MiB)** max single file, **`1,000` entries** (files + directories; `3` fixed entries `claim.json`, `Solution.lean`, `ShrincsGolfCandidate/`).
Units: `1 MB = 1,000,000 B`, `1 MiB = 1,048,576 B`. Every number is tagged `[meas.]` (direct `tools/build.py --source-size`, `git ls-tree` deduplicated branch diff, or `tools/pack2752.py` Mode S2 run) or `[est.]`.

---

## 1. Cut Progression on `SignLogCompleteAssembly2752` (`int3` Closure)

All packed runs use `tools/pack2752.py` (`R4 decl-shake → R3 Base-85 → R1 minsyntax → R2 ReaderPack41 --no-instance-split`, Mode S2) anchored on `SignLogCompleteAssembly2752` / `Alias29.U2752.images2752_certificate_of_inputs`.

| Stage / Branch | Git SHA | Raw Closure (`--source-size`, incl. 7 vendored) | Non-Vendored Modules | Packed Bytes (`pack2752`) | Packed MiB | Pack Ratio (`packed/raw`) | Venue Entries | Largest Pack File | Gap to 32.000 MiB (`int3` only) | Summary JSON |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| Baseline `int3-signer` | `1e14956398` | `66,889,919` B `[meas.]` | `11,280` | `45,753,151` B `[meas.]` | `43.634` | `0.684` | `457 / 1,000` | `2,010,206` B | `+11.634` MiB | `Pack2752Int3Summary.json` |
| + `B6-2` + `B6-5a/b/c` + `ShrinkExcluded` (`2ca184d204`) | `906c04f8b9` | `58,778,159` B `[meas.]` | `11,153` | `40,548,000` B `[meas.]` | `38.670` | `0.690` | `501 / 1,000` | `1,864,468` B | `+6.670` MiB | `Pack2752Int3CutsSummary.json` |
| + `C1` (`Part 0` + `C1a` + `C1c` + `fastRank` + `C1e` on 33 cells) | `98183fe479` | `51,877,053` B `[meas.]` | `10,915` | `37,366,061` B `[meas.]` | `35.635` | `0.721` | `494 / 1,000` | `1,297,998` B | `+3.635` MiB | `Pack2752C1ProductSummary.json` |
| + `C6` (`PairedHighFast2752`, 61 files / 548 `runHit` thms; fixes `Step9` 37.98 GiB OOM) | `e11e753680` | `51,966,656` B `[meas.]` | `10,917` | *(measured with B6-5d/e)* | — | — | — | — | — | — |
| + **`B6-5d` + `B6-5e`** (`Early34.grid` `eval%` + `ScaleAdaptiveCompact500..900` `buildClaims`/`RTree`) | `907bcf4ece` | `49,979,669` B `[meas.]` | `10,918` | `36,042,724` B `[meas.]` | `34.373` | `0.722` | `495 / 1,000` | `1,297,992` B | `+2.373` MiB | `Pack2752B65deSummary.json` |
| + **`B6-3`** (`FullLowDefs` `eval%` `KeyTree` from `S0..S5.data`, `-1.10 MB` raw / `-1.05 MiB` packed) | **`e8566377eb`** | **`48,877,338` B `[meas.]`** | **`10,918`** | **`34,940,625` B `[meas.]`** | **`33.322`** | **`0.715`** | **`495 / 1,000`** | **`835,560` B** | **`+1.322` MiB** | `Pack2752B63Summary.json` |

---

## 2. Full-Scope Packed Size and Entry Range (Anchored on `e8566377eb`)

### Method and Pack Ratios
1. **Base (`int3` + landed cuts)**: exact `tools/pack2752.py` measurement on `bramcohen/neon-3-b6-3-fulllow` @ `e8566377eb` (`34,940,625` B = `33.322` MiB, `495 / 1,000` entries, `0.715` packed/raw ratio).
2. **Existing addition branches**: exact `git ls-tree -r -l` byte sum of `src/*.lean` files added relative to `merge-base` and **not already present** in `907bcf4ece`'s `10,925`-module closure (deduplicated across sibling branches so shared modules are counted once).
3. **Unwritten remaining glue**: explicit `[est.]` ranges from each workstream's current handoff/plan.
4. **Packed-to-raw ratio applied to additions**:
   - **Low (`0.60`)**: table/literal-heavy additions under `R4 + R3 Base-85 + R1 minsyntax + R2`.
   - **Central (`0.72`)**: matches the measured `0.721–0.722` packed/raw ratio on `98183fe479` and `907bcf4ece` (after dense hex tables are already pruned).
   - **High (`0.82`)**: pure-proof modules with fewer dead declarations and no hex literals.
5. **Supersessions**: legacy modules already in `907bcf4ece` that drop out once compact replacements land (currently `543` `Late` modules = `1,646,932` B `[meas.]` in `907bcf4ece`).

### Full-Scope Ledger

| # | Component | Source / Anchor | Measured Raw Delta | Estimated Unwritten Raw | Total Raw Delta | Packed Low (`0.60`) | Packed Central (`0.72`) | Packed High (`0.82`) |
|---|---|---|---:|---:|---:|---:|---:|---:|
| 0 | **Base `int3 + cuts + C1 + C6 + B6-5d/e + B6-3`** | `e8566377eb` | `48.85` MB (`10,918` mods) `[meas.]` | `0` | `48.85` MB | **`33.32` MiB** `[meas.]` | **`33.32` MiB** `[meas.]` | **`33.32` MiB** `[meas.]` |
| 1 | **`Heavy`** (`3.1–3.4`, excl. `SieveBins` = `0` B) | `neon-1-heavy-s1b` (`70a1f40249`: `Sweep*` `4.61` MB + `S1bLoad*/FinalDate` `8.67` MB) + `Uniform2752SweepDonor.lean` | `+13.27` MB (`+1,261` mods) `[meas.]` | `+0.03..0.10` MB `[est.]` | `+13.30..13.37` MB | `+7.61` MiB | `+9.14` MiB | `+10.45` MiB |
| 2 | **`reader-calls`** (`M1–M5`) | `neon-2-reader-calls` (`a9b0ebcf9f`) | `+0.20` MB (`+40` mods) `[meas.]` | `0` | `+0.20` MB | `+0.11` MiB | `+0.14` MiB | `+0.16` MiB |
| 3 | **`Reader.bounds/agree`** | Dedup union of `neon-2-reader-{agree,partial,cheap-inputs}` + `neon-1-AgreeNextReady2752` (excl. `reader-calls`) + remaining glue | `+2.32` MB (`+643` mods) `[meas.]` | `+0.30..1.20` MB `[est.]` | `+2.62..3.52` MB | `+1.50` MiB | `+2.10` MiB | `+2.75` MiB |
| 4 | **`Low.joint`** | Dedup union of `carbon-2-joint-glue` + `opus-b1-joint-staged` + `neon-1-joint-prefix` (`+223` mods / `0.98` MB) + `neon-2-low-rows-terminal` extra (`+117` mods / `0.33` MB) + glue | `+1.31` MB (`+340` mods) `[meas.]` | `+0.10..0.50` MB `[est.]` | `+1.41..1.81` MB | `+0.81` MiB | `+1.10` MiB | `+1.41` MiB |
| 5 | **Compact `Low.late`** (`C4+`, net of supersession) | `neon-2-late-swap` + `astra-w23-m1-late` + `latefast-c41/c43` (`+22` mods / `0.36` MB `[meas.]`) + wiring (`+0.10..0.30` MB `[est.]`), minus `~0.80..1.40` MB superseded from `543` `Late` mods (`1.65` MB `[meas.]`) in `907bcf4ece` | `+0.36` MB add / `1.65` MB pool `[meas.]` | `-0.80..-1.40` MB net `[est.]` | `-0.94..-0.14` MB | `-0.70` MiB | `-0.40` MiB | `-0.10` MiB |
| **Total** | **Full-scope packed submission** | **All 5 additions over `e8566377eb`** | **`+17.46` MB raw adds `[meas.]`** | **`-0.37..+0.40` MB net `[est.]`** | **`65.2..67.4` MB raw** | **`42.65` MiB** | **`45.40` MiB** | **`47.99` MiB** |
| **Gap** | **Remaining gap to `32.000` MiB (`33,554,432` B)** | | | | | **`+10.65` MiB OVER** | **`+13.40` MiB OVER** | **`+15.99` MiB OVER** |

### Venue Entries (Filesystem Count)
- Base `907bcf4ece`: **`495 / 1,000` entries** (`492` pack files + `3` fixed entries) for `10,240` live modules (~`20.8` modules/pack).
- Full-scope additions (`~2,200–2,350` net modules): **`+70` to `+130` pack files** → **`565` (low) / `595` (central) / `625` (high) of `1,000` venue entries** (`~375–435` entries spare; **CLEARS**).
- Max single file: **`1.30` MiB** (`ReaderPack41E444.lean`) vs **`8.00` MiB** limit (**CLEARS**).

---

## 3. Largest Remaining Byte Pools (Where the `14.5` MiB Must Come From)

| Pool | Current Raw Size | Notes / Actionable Cuts |
|---|---:|---|
| **`Heavy` (`neon-1-heavy-s1b`)** | `13.27` MB (`~9.1` MiB packed) | Single largest remaining pool (`SweepDonorCert{16,32,64}` = `2.43` MB, `S1bLoad*Data` = `~7+` MB, `SweepWaveBooks` + `SweepTransferGraph` = `0.74` MB). Under `neon-1` byte study. |
| **`Uniform2752` (`FinalPProduct` + `RankCert`)** | `10.37` MB raw (`9.16` MB post-R4) | `B6-3` `FullLowDefs` (`1.11` MB single largest file in `907bcf4ece`, `-1.08` MB raw), `B6-4` `EBankDefs` (`0.66` MB, `-0.42` MB raw), `C1b.1` 51-lane `StepB` (`-0.78` MB raw), `C8` `RankCertFast2752` (`0dd3d75b97`). |
| **`SignLog` + `Sign` + `HT3` + `Verifier`** | `11.00` MB raw (`9.96` MB post-R4) | Proof-heavy; candidate for stronger `R1` / `R4` (aggressive proof-term/helper shaking) and `SignLog` repetition factoring. |
| **`Alias29` + `Uniform2754` + `Chain` + `Other`** | `20.18` MB raw (`15.78` MB post-R4) | `C2` (`Uniform2754Load*`, `0.17` MB in `int3`), `C3` (`Alias29CheckFast`, `0.34` MB in `int3`, primarily VM-time), `B6-5a Stage 2` (`EndExact78Closed2752`, `-0.16` MB raw), plus deeper `R1`/`R4` and shared-table compaction. |
