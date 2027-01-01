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
| + **`B6-3`** (`FullLowDefs` `eval%` `KeyTree` from `S0..S5.data`, `-1.10 MB` raw / `-1.05 MiB` packed) | `e8566377eb` | `48,877,338` B `[meas.]` | `10,918` | `34,940,625` B `[meas.]` | `33.322` | `0.715` | `495 / 1,000` | `835,560` B | `+1.322` MiB | `Pack2752B63Summary.json` |
| + **`C3` + `R4+/R1+/R2+` (`pack2752` v2)** (`private`-local `R4+` + `open`/`diag` prune + dot-prefix/tactic-keyword fix, `R1+` internal-namespace rename + safe indent compress + binop tighten + `min_len=4`, `R2+` pack-top `set_option` hoist; live Lean 4.33.1 clean build verified on 83-mod pure-Std packed tree) | `629c5ed02a` | `48,960,545` B `[meas.]` | `10,918` | `32,469,281` B `[meas.]` | `30.965` | `0.664` | `493 / 1,000` | `742,318` B | `-1.035` MiB (CLEARS!) | `Pack2752R14PlusSummary.json` |
| + **`CellStep` `navEqRange` fold** (`PairBank.navEqRange` / `join4` / `join8` across all 312 closure `Cell*Step*` mods, `-2.202` MB raw / `-1.432` MiB packed; also fixes `Cell9_16`/`10_16` `StepB2` `(8,7,128)`) | `6bb2220176` | `46,758,927` B `[meas.]` | `10,918` | `30,967,853` B `[meas.]` | `29.533` | `0.663` | `493 / 1,000` | `462,161` B | `-2.467` MiB (CLEARS!) | `Pack2752CellStepSummary.json` |
| + **`C8` `RankCertFast2752` + Rim/Outside 5 `eval%` tables** (`ac980c53d0` `-106` mods + `70e87b5b3a` `Scale{Center,Sides,One}`/`EarlyTotal`/`OutsideStoredInteriorPacked` `-222` KB raw) | `70e87b5b3a` | `46,497,216` B `[meas.]` | `10,812` | `30,830,218` B `[meas.]` | `29.402` | `0.663` | `491 / 1,000` | `467,870` B | `-2.598` MiB (CLEARS!) | `Pack2752C8RimSummary.json` |
| + **`B6-5a stage 2` (`EndExact78Closed2752` `165→2.6` KB) + `R2+` section/namespace/open merging (`pack2752` v3)** (`-163` KB raw + `-492` KB tool-only; 83-mod pure-Std Lean 4.33.1 clean build OK in 25.5s) | `912d03e34b` | `46,334,657` B `[meas.]` | `10,812` | `30,218,001` B `[meas.]` | `28.818` | `0.652` | `493 / 1,000` | `465,857` B | `-3.182` MiB (CLEARS!) | `Pack2752R2PlusSummary.json` |
| + **`PairedHigh{Mass,Terminal,Probe}` `eval%`** (`1ef2b49f16`, `-40` KB raw, bit-identical) | `1ef2b49f16` | `46,295,976` B `[meas.]` | `10,812` | `30,193,792` B `[meas.]` | `28.795` | `0.652` | `493 / 1,000` | `465,857` B | `-3.205` MiB (CLEARS!) | `Pack2752HighSummary.json` |
| + **`pack2752` v4 (`R1++` 2/3-char naming + internal NS unfreeze + safe bullet-shift indent + `R2++` pack-top abs `open`/`noncomputable` hoist)** (`-0.533` MiB tool-only; 83-mod pure-Std Lean 4.33.1 clean build OK in 24.5s) | **`1ef2b49f16`** | **`46,295,976` B `[meas.]`** | **`10,812`** | **`29,634,511` B `[meas.]`** | **`28.262`** | **`0.640`** | **`493 / 1,000`** | **`451,562` B** | **`-3.738` MiB (CLEARS!)** | `Pack2752V4Summary.json` |

---

## 2. Full-Scope Packed Size and Entry Range (Anchored on `1ef2b49f16` + `pack2752` v4)

### Method and Pack Ratios
1. **Base (`int3` + landed cuts + `CellStep` + `C8` + `Rim/Outside` + `EndExact78` + `PairedHigh` + `pack2752` v4)**: exact `tools/pack2752.py` v4 measurement on `bramcohen/neon-3-rim-outside-high` @ `1ef2b49f16` (`29,634,511` B = **`28.262` MiB**, `493 / 1,000` entries, **`0.640`** packed/raw ratio; live Lean 4.33.1 clean build verified on 83-module pure-Std packed tree in 24.5s).
2. **Existing addition branches**: exact `git ls-tree -r -l` byte sum of `src/*.lean` files added relative to `merge-base` and **not already present** in `1ef2b49f16`'s `10,819`-module closure (deduplicated across sibling branches so shared modules are counted once).
3. **Unwritten remaining glue**: explicit `[est.]` ranges from each workstream's current handoff/plan.
4. **Packed-to-raw ratio applied to additions (updated to `pack2752` v4 measured `0.640`)**:
   - **Low (`0.54`)**: table/literal-heavy additions under `R4+ + R3 Base-85 + R1++ + R2++`.
   - **Central (`0.64`)**: matches the measured `0.640` packed/raw ratio on `1ef2b49f16`.
   - **High (`0.74`)**: pure-proof modules with fewer dead declarations and no hex literals.
5. **Supersessions**: legacy modules already in `629c5ed02a` that drop out once compact replacements land (currently `543` `Late` modules = `1,646,932` B `[meas.]` in `629c5ed02a`).

### Full-Scope Ledger

| # | Component | Source / Anchor | Measured Raw Delta | Estimated Unwritten Raw | Total Raw Delta | Packed Low (`0.54`) | Packed Central (`0.64`) | Packed High (`0.74`) |
|---|---|---|---:|---:|---:|---:|---:|---:|
| 0 | **Base `int3 + cuts + C1 + C6 + B6-5d/e + B6-3 + C3 + CellStep + C8 + Rim/Outside + EndExact78 + PairedHigh` (`pack2752` v4)** | `1ef2b49f16` | `46.30` MB (`10,812` mods) `[meas.]` | `0` | `46.30` MB | **`28.26` MiB** `[meas.]` | **`28.26` MiB** `[meas.]` | **`28.26` MiB** `[meas.]` |
| 0b | **`neon-1-alias29-bytes`** (`HighSourceEncoded*`, `PairedHigh{Boundary,Starts}`, `SignLogCode2752`, `ProductScalar26_32Cuts2752Table`, `ColumnsTargets`, etc.) | `06d750d853` vs `1d02f0b2b2` (16 files) | **`-0.46` MB `[meas.]`** | `0` | **`-0.46` MB** | **`-0.24` MiB** | **`-0.28` MiB** | **`-0.33` MiB** |
| 0c | **`TrimBlockTree` fold** (`bramcohen/neon-3-trimblocktree`: 525→15 `passZip`/`answerZip` mods) | `cf50b76c7c` vs `1d02f0b2b2` (`29.169→28.272` MiB `pack2752` v4) | **`-1.38` MB (`-510` mods) `[meas.]`** | `0` | **`-1.38` MB** | **`-0.90` MiB** `[meas.]` | **`-0.90` MiB** `[meas.]` | **`-0.90` MiB** `[meas.]` |
| 1a | **`Heavy`** (`3.1–3.4`, pre-cut; `0` `SieveBins`) | `neon-1-heavy-s1b` (`70a1f40249`: `Sweep*` `4.61` MB + `S1bLoad*/FinalDate` `8.67` MB) + `Uniform2752SweepDonor.lean` | `+13.27` MB (`+1,261` mods) `[meas.]` | `+0.03..0.10` MB `[est.]` | `+13.30..13.37` MB | `+6.85` MiB | `+8.13` MiB | `+9.44` MiB |
| 1b | **`Heavy` lossless byte cut** (`neon-1-heavy-bytes`) | `959493032a` vs `70a1f40249` (`-9.59` MB branch total = `-6.13` MB on Row 1a Heavy adds + `-3.27` MB on `InteriorBandSieveBins`/`SieveMinimalTable` already excluded from Row 1a; net Heavy adds `7.14` MB, `1,264` mods) | **`-6.13` MB (`+3` mods) `[meas.]`** | `0` | **`-6.13` MB** | **`-3.16` MiB** | **`-3.74` MiB** | **`-4.33` MiB** |
| 2 | **`reader-calls`** (`M1–M5`) | `neon-2-reader-calls` (`a9b0ebcf9f`) | `+0.20` MB (`+40` mods) `[meas.]` | `0` | `+0.20` MB | `+0.10` MiB | `+0.12` MiB | `+0.14` MiB |
| 3 | **`Reader.bounds/agree`** | Dedup union of `neon-2-reader-{agree,partial,cheap-inputs}` + `neon-1-AgreeNextReady2752` (excl. `reader-calls`) + remaining glue | `+2.32` MB (`+643` mods) `[meas.]` | `+0.30..1.20` MB `[est.]` | `+2.62..3.52` MB | `+1.35` MiB | `+1.87` MiB | `+2.48` MiB |
| 4 | **`Low.joint`** | Dedup union of `carbon-2-joint-glue` + `opus-b1-joint-staged` + `neon-1-joint-prefix` (`+223` mods / `0.98` MB) + `neon-2-low-rows-terminal` extra (`+117` mods / `0.33` MB) + glue | `+1.31` MB (`+340` mods) `[meas.]` | `+0.10..0.50` MB `[est.]` | `+1.41..1.81` MB | `+0.73` MiB | `+0.98` MiB | `+1.28` MiB |
| 5 | **Compact `Low.late`** (`C4+`, net of supersession) | `neon-2-late-swap` + `astra-w23-m1-late` + `latefast-c41/c43` (`+22` mods / `0.36` MB `[meas.]`) + wiring (`+0.10..0.30` MB `[est.]`), minus `~0.80..1.40` MB superseded from `543` `Late` mods (`1.65` MB `[meas.]`) in `629c5ed02a` | `+0.36` MB add / `1.65` MB pool `[meas.]` | `-0.80..-1.40` MB net `[est.]` | `-0.94..-0.14` MB | `-0.62` MiB | `-0.35` MiB | `-0.09` MiB |
| **Total** | **Full-scope packed (post-Heavy + alias29-bytes + TrimBlockTree, measured)** | **All 5 additions + `959493032a` + `06d750d853` + `cf50b76c7c` over `1ef2b49f16`** | **`+9.49` MB net raw adds `[meas.]`** | **`-0.37..+0.40` MB net `[est.]`** | **`54.6..56.8` MB raw** | **`32.37` MiB** | **`34.09` MiB** | **`35.95` MiB** |
| **Gap** | **Remaining gap to `32.000` MiB (measured post-TrimBlockTree)** | | | | | **`+0.37` MiB** | **`+2.09` MiB** | **`+3.95` MiB** |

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

---

## 4. Ranked Full-Scope Family Inventory (`>= 0.25` MB Raw) & Lossless-Closure Verdict

Anchored on `bramcohen/neon-3-c3-alias29check` (`46692781bd`: `48.96` MB raw, `10,925` modules; note **`B6-4` `EBankDefs` is already compacted to `30` KB** by `2ca184d204` `Uniform2752ProductEdges`) plus the full-scope additions in §2.

| Rank | Family | Raw MB (Mods) | Kind | Cheapest Lossless Cut | Est. Raw Saving | Est. Packed Saving |
|---:|---|---:|---|---|---:|---:|
| 1 | **`Heavy` (`neon-1-heavy-s1b` add)** | `13.30` (`1,262`) | Literal + boilerplate | `neon-1` lossless Heavy compaction (`S1bLoad*`, `SweepDonorCert*`, `WaveBooks`) | `-7.0..-7.8` MB | **`-5.0..-5.6` MiB** |
| 2 | **`SignLog.Main`** | `6.70` (`1,357`) | Proof | `R1+` (full non-root alpha-rename + comment strip + namespace hoist) + `R4+` | — | *(in `R1+/R4+`)* |
| 3 | **`Alias29.Other`** | `4.56` (`860`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 4 | **`Uniform2754.Other`** | `4.17` (`1,403`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 5 | **`FinalPProduct.CellStep`** | `3.40` (`312`) | **Boilerplate** (`33k` `decide +kernel`) | `C1b.1` (51-lane `StepB`, `-0.78` MB) + fold `cSub_eq`/`sSub` slice boilerplate | `-2.3..-2.8` MB | **`-1.6..-2.0` MiB** |
| 6 | **`Reader.bounds/agree` (add)** | `2.62–3.52` (`653+`) | Proof + glue | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 7 | **`Uniform2752.Other`** | `3.03` (`484`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 8 | **`Short2755/Misc` (excl. Top2752/Root/Top/Trio)** | `2.92` (`700`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 9 | **`ChainDetailed/Compact`** | `2.92` (`679`) | Proof + boilerplate | Boilerplate folding + `C4+` supersession | `-0.3..-0.6` MB | **`-0.2..-0.4` MiB** |
| 10 | **`Sign.Other`** | `2.46` (`387`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 11 | **`Low.joint` (add)** | `1.41–1.81` (`345+`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 12 | **`PairedLow`** | `1.57` (`426`) | **Literal** (`771` KB hex; top 2 files `234`/`233` KB) | `eval%` synthesis or RLE+Base-85 on `PairedLowProfile*` | `-0.8..-1.1` MB | **`-0.6..-0.8` MiB** |
| 13 | **`RimArithmetic.TrimBlockTree`** | `1.44` (`525`) | **Boilerplate** (`2,714` `decide +kernel`) | Fold 525 `TrimBlock`/`TrimTree` wrappers into ~15–20 modules | `-0.8..-1.1` MB | **`-0.6..-0.8` MiB** |
| 14 | **`RimArithmetic.Other`** | `1.39` (`226`) | Mixed (`272` KB hex) | `B6-5a Stage 2` (`EndExact78Closed2752` `165→3` KB) + hex tables | `-0.25..-0.40` MB | **`-0.2..-0.3` MiB** |
| 15 | **`Uniform2754.Outside`** | `1.38` (`308`) | Mixed (`213` KB hex) | `eval%`/Base-85 on `OutsideStoredInteriorPacked`/`OverlapUnits` | `-0.25..-0.40` MB | **`-0.2..-0.3` MiB** |
| 16 | **`FinalPProduct.Core`** | `1.21` (`51`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 17 | **`Alias29.Contacts`** | `1.15` (`395`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 18 | **`Top2752`** | `1.13` (`80`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 19 | **`Verifier`** | `1.01` (`243`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 20 | **`Uniform2754.High`** | `0.98` (`289`) | Mixed (`162` KB hex) | `eval%`/Base-85 on high-table literals | `-0.15..-0.30` MB | **`-0.1..-0.2` MiB** |
| 21 | **`HT3`** | `0.84` (`173`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 22 | **`FinalPProduct.RankCert`** | `0.71` (`157`) | Boilerplate + proof | `C8` `RankCertFast2752` (`0dd3d75b97`, already pushed) | `-0.35..-0.50` MB | **`-0.25..-0.35` MiB** |
| 23 | **`PairedHigh`** | `0.67` (`370`) | Proof + boilerplate | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 24 | **`Root`** | `0.52` (`161`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 25 | **`FinalPProduct.CellDefsData`** | `0.46` (`66`) | Boilerplate | Fold `Data` / `Defs` boilerplate | `-0.10..-0.20` MB | **`-0.07..-0.14` MiB** |
| 26 | **`FinalPProduct.Scalar`** | `0.45` (`82`) | Boilerplate | Fold `ProductScalar*Cuts2752` wrappers | `-0.10..-0.20` MB | **`-0.07..-0.14` MiB** |
| 27 | **`Alias29.Check`** | `0.42` (`221`) | Boilerplate (`C3`) | Fold `Check07..28{A..G}` wrappers | `-0.10..-0.15` MB | **`-0.07..-0.11` MiB** |
| 28 | **`ShrincsGolf`** | `0.42` (`24`) | Spec/vendored | Untouched (spec) | `0` | `0` |
| 29 | **`Shrink`** | `0.41` (`106`) | Boilerplate + proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 30 | **`Top`** | `0.37` (`59`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 31 | **`Trio`** | `0.35` (`101`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 32 | **`Alias29.Pin`** | `0.33` (`143`) | Proof | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |
| 33 | **`FinalPProduct.GBank`** | `0.30` (`76`) | Boilerplate | Fold `GBankQ9..27{A,B,Guard}` slices | `-0.10..-0.15` MB | **`-0.07..-0.11` MiB** |
| 34 | **`Uniform2754.Small`** | `0.30` (`114`) | Proof + literal | `R1+` + `R4+` | — | *(in `R1+/R4+`)* |

### Verdict: Do Lossless Cuts Alone Close the `~8.2` MiB Gap (After Heavy)?
* **Gap after `neon-1`'s Heavy cut (`-5.0..-5.6` MiB packed)**: **`~8.2` MiB central** (`5.5–10.8` MiB range).
* **Structural + boilerplate + literal lossless cuts (above, excl. Heavy)**: **`-5.5` to `-7.9` MB raw → `-3.9` to `-5.6` MiB packed**.
* **`pack2752` lossless pipeline upgrades (`R1+` + `R4+`) across the `~38` MB proof-heavy corpus**:
  * `R1+` (full alpha-renaming of ALL non-root internal declarations in packed files + comment/docstring stripping + namespace/`open` hoisting + short aliases for `Short2755.Primary.RootGame.Alias29...`): **`-3.5` to `-5.5` MiB packed**.
  * `R4+` (tightening `decide_kept_decls` `57,660` + stripping `#print axioms` & unused wrappers): **`-1.0` to `-2.5` MiB packed**.
* **Total lossless cuts (post-Heavy)**: **`-8.4` to `-13.6` MiB packed** vs **`~8.2` MiB central gap**.
* **Conclusion**: **YES — lossless cuts alone close the gap (landing `~27–32` MiB central, no design trade needed)**, **IF** we execute **both** the top structural/boilerplate cuts (`CellStep`, `TrimBlockTree`, `PairedLow`, `C8`, `Rim/Outside/High`) **and** `R1+`/`R4+` in `tools/pack2752.py`. Structural cuts alone (`~-4.5` MiB) leave `~3.7` MiB over, making `R1+`/`R4+` + `CellStep` + `TrimBlockTree` + `PairedLow` the decisive lossless package.
