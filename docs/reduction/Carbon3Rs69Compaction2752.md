# `RS-69` Paper Compaction Design: `Uniform2754ChainLateProofDpSharedCheck*` & `Uniform2754RimArithmeticScaleAdaptiveCompact*`

**Author:** `carbon-3` (`worker-c3`)
**Replay Verifier:** `docs/reduction/scripts/Carbon3Rs69Compaction2752.py`

## 1. Summary & Measured Savings (`0 μG` Cost, `0` Open Hypotheses)

Every target file in `RS-69` (`24` `Uniform2754ChainLateProofDpSharedCheck32K0..39K2` + `Uniform2754ChainLateProofDpPackedCheck`, and `9` `Uniform2754RimArithmeticScaleAdaptiveCompact{500..523,900}` + `Uniform2754RimArithmeticScaleAdaptiveBuild`) is **100% reachable** from `Uniform2752CertificateReduced` + `Images2752` (`35 / 35` modules reachable, `0` new modules added so `lakefile.toml` `globs` needs no changes). All string payloads reuse `PackedCheck.d90`'s existing comma-free, hyphen-free 89-character alphabet (`ASCII 35..126` minus `'"'`, `','`, `'-'`, `'\\'`), verified to contain **`0` `--`, `/-`, `-/` substrings** and **`0` forbidden Lean tokens**.

We present two exact, 100%-measured `R4`-live stages for `SharedCheck*` (plus the `ScaleAdaptiveCompact*` `R4`-live + `maxHeartbeats 0` cleanup), because `Uniform2754ChainLateProofDpSharedRows.lean` — already designed in `carbon-3`'s `RS-38` (`5dd1a087a4`) — is the **sole importer** of all `24` `SharedCheck*` modules in the entire repository:

| Component / Stage | `R4`-Retained Modules | `R4` Raw Bytes (`Before -> After`, Delta) | Post-`pack2752` v6 `R4+R1` (`Before -> After`, Delta) | `maxHeartbeats 0` | `μG` Cost |
|---|---|---|---|---|---|
| `ScaleAdaptiveCompact*` + `Build` (`R4`-live `ready_c*` + `hb0` fix) | `10` (`10 -> 10`) | `27,172 -> 20,794 B` (**`-6,378 B` measured**; full pre-`R4` raw `148,985 -> 142,607 B`) | `22,839 -> 15,587 B` (**`-7,252 B` measured**) | **`18 -> 0`** | `0 μG` |
| `SharedCheck*` + `PackedCheck` — **Stage 1** (standalone drop-in, `0` overlap with `RS-38`) | `25` (`25 -> 25`) | `122,304 -> 90,439 B` (**`-31,865 B` measured**) | `109,274 -> 84,833 B` (**`-24,441 B` measured**) | `0 -> 0` | `0 μG` |
| `SharedCheck*` + `PackedCheck` — **Stage 2** (`RS-38`-paired cross-`k` envelope dedup + `ShareR*.ceiling*`) | `25 -> 17` (`-8` `R4` shards) | `122,304 -> 34,043 B` (**`-88,261 B` measured**) | `109,274 -> 31,827 B` (**`-77,447 B` measured**) | `0 -> 0` | `0 μG` |
| **Combined `RS-69` (Stage 1 standalone)** | **`35 -> 35`** | **`149,476 -> 111,233 B` (`-38,243 B` measured)** | **`132,113 -> 100,420 B` (`-31,693 B` measured)** | **`18 -> 0`** | **`0 μG`** |
| **Combined `RS-69` (Stage 2 paired with `RS-38`)** | **`35 -> 27`** | **`149,476 -> 54,837 B` (`-94,639 B` measured)** | **`132,113 -> 47,414 B` (`-84,699 B` measured)** | **`18 -> 0`** | **`0 μG`** |

*(Combined with `RS-38`'s measured `-58,867 B` post-`R1` `SharedRows.lean` compaction and `-13,500` to `-17,600 B` estimated on `SignLogCapNondraw2752` + `Alias29CheckFast`, unified `RS-38 + RS-69` yields **`-157,066 B` to `-161,166 B` post-v6 `R4+R1`**.)*

---

## 2. Part 1: `Uniform2754ChainLateProofDpSharedCheck32K0..39K2` (`24` Files, `119,783 B` `100%` `R4`-Live)

### 2.1 Structural Redundancy Measured Across All `447` Receipts

Across the `24` `SharedCheck{32..39}K{0..2}.lean` modules (`447` `theorem priceR<j>K<k>N<n>` declarations, `100%` retained by `decl_shake` `R4`), the replay script verifies three exact invariants on `bundle-0101e`:

1. **`447 / 447` (`100.0%`) `cap` Redundancy:** Every single `30`-character base-89 `cap` literal in `SharedCheck32K0..39K2` (`13,857 B` of raw base-89 characters) equals bit-for-bit the `ShareR<j>K<k>N<N>.ceiling<n> : ℕ` constant already imported by `Uniform2754ChainLateProofDpSharedRows.lean` and already unified at the call site `sharedCharge ... priceR<j>K<k>N<n> ShareR<j>K<k>N<N>.bound<n>`.
2. **`175 / 447` (`39.1%`) Cross-`k` `packedTest` Duplication:** In `Uniform2754ChainLateProofDpPackedCheck.lean`,
   ```lean
   def packedReceipt (j : Fin 44) (k : Fin 3) (i : Fin 28) (u h z top bot cap ticks : ℕ) :=
     packedTest j (i.val+1) u h z top bot && decide (0 < bot) &&
       decide (degreeScale k.val (j.val+1) = 1) &&
       decide (packedPrice j k i top bot * ((cap:ℚ)/2^256) ≤ (ticks:ℚ))
   ```
   the expensive `packedTest j (i.val+1) u h z top bot && decide (0 < bot)` check is **independent of `k`, `cap`, and `ticks`**. Across `k ∈ {0, 1, 2}`, the `447` rows contain only **`272` per-`j` unique `(i, u, h, z, top, bot)` envelopes** (in particular, for each `j ∈ {36, 37, 38, 39}`, `K0`, `K1`, and `K2` check the **exact same `18` envelopes** 3 separate times).
3. **`1,254` `(eval% d90 "...")` Wrapper & `447` Theorem-Header Boilerplate:** Because `PackedCheck.d90` already excludes both ASCII `44` (`','`) and `45` (`'-'`), all rows in a shard can be decoded in one `eval%` call using `','` as field delimiter and `'!'` (`ASCII 33`) as row delimiter, eliding `(u, h, z)` whenever consecutive rows share the same factor triple (`25` unique `(u, h, z)` triples across all `447` rows).

### 2.2 Stage 1 (Standalone Drop-In, `0` File Overlap with `RS-38`, `-24,441 B` Post-`R1` Measured)

To allow `RS-69` to land before or independently of `RS-38` with zero changes to `SharedRows.lean`:
- Add a depth-5 balanced binary tree `RTree` (`Lean.ToExpr RTree` via `Lean.mkRawNatLit`, `RTree.get 5 m` reducing in **`O(5)`** `whnf` steps), `decRTree`, `rowProp`, `checkRTree`, and `getRRow` to `Uniform2754ChainLateProofDpPackedCheck.lean`.
- In each `SharedCheck<j>K<k>.lean`, emit one `private abbrev T := eval% decRTree "<payload>"`, one `private theorem ok : checkRTree j k i0 n T = true := by decide +kernel` (preserving exact 24-way parallel elaboration), and `theorem priceR<j>K<k>N<n> : P idx := getRRow ok idx (by decide)`, keeping all `447` exported theorem names and definitionally identical `packedReceipt` types (`OfNat.ofNat (i0 + idx)` on `Fin 28` unifies definitionally with `(9 : Fin 28) .. (27 : Fin 28)`).

### 2.3 Stage 2 (`RS-38`-Paired Cross-`k` Envelope Deduplication, `-77,447 B` Post-`R4+R1` Measured)

When paired with `carbon-3`'s `RS-38` `SharedRows.lean` compaction (which already replaces all `447` `paidR*` declarations with `24` per-`(j, k)` lists):
- Replace `RTree` (7-tuple leaves) with `ETree` (6-tuple `(i, u, h, z, top, bot)` leaves, **dropping all `447` `cap` strings**) and `checkEnv` (`packedTest j (i + 1) u h z top bot && decide (0 < bot)`).
- Shard the `272` per-`j` unique envelopes (`≤ 18` envelopes per shard, never exceeding current per-file heartbeat/RSS load) across `16` existing `SharedCheck` modules (`32..35 K0..K2` + `36..39 K0`); `SharedRows.lean` drops imports of `SharedCheck{36..39}K{1,2}`, so `decl_shake` `R4` excludes those `8` modules cleanly with `0` `lakefile.toml` changes and **`-39.1%` fewer kernel `packedTest` evaluations**.
- In `Uniform2754ChainLateProofDpSharedCharge.lean`, add a 12-line `sharedChargeEnv` lemma taking `ok : checkEnv j n tr = true`, shard index `m : ℕ`, `ticks : ℕ`, `row : Shared (Factors.ofNum u h z) ⟨Event.width k, i.val + 1, j.val⟩ cap` (unifying `cap := ShareR*.ceiling*` automatically), and one fast scalar rational inequality `(by decide +kernel)` per row for `degreeScale k.val (j.val + 1) = 1 ∧ packedPrice j k i top bot * ((cap : ℚ) / 2^256) ≤ ticks`.

---

## 3. Part 2: `Uniform2754RimArithmeticScaleAdaptiveCompact{500..523,900}` (`-7,252 B` Post-`R4+R1` Measured, `18 -> 0` `maxHeartbeats 0`)

1. **Why `def rightNNNN` Must Remain in `src/`:** Full-repo `git grep` shows `250+` unreachable `Uniform2754RimArithmeticFusionLate34TrimBlock*` and `FusionEarly34TrimBlock900*` modules reference `rightNNNN`. Deleting `rightNNNN` in `src/` breaks full-repo `lake build`, whereas `tools/decl_shake.py` (`R4`) already strips `rTree` and all `2,714` `def rightNNNN` definitions automatically when shaking from `Uniform2752CertificateReduced` + `Images2752`.
2. **`GATE.time` (`maxHeartbeats 0`) Fix (`18 -> 0`):** Every one of the `9` `ScaleAdaptiveCompact*` files already sets `set_option maxHeartbeats 20000000` at module scope (line 6), yet wraps `private def claims` (which IS `R4`-retained!) and `private def rTree` in `set_option maxHeartbeats 0 in`. Removing those `18` `set_option maxHeartbeats 0 in` lines eliminates `9` live `R4`-retained (`18` raw) `GATE.time` violations with zero semantic change.
3. **`R4`-Live `ready_c*` / `ready_ok` Compaction:** Adding `readyChunk`, `readyTail`, and `readyStep` (with default parameter `(hle : lo ≤ hi := by decide)`) to `Uniform2754RimArithmeticScaleAdaptiveBuild.lean` shrinks all `88` `R4`-retained `private theorem ready_c*`, `9` `ready_end`, and `9` nested `ready_ok` terms from **`22,839 -> 15,587 B` (`-7,252 B` / `-31.8%` post-v6 `R4+R1` measured; `-6,378 B` raw measured)** while keeping identical 32-claim `decide +kernel` chunk granularity and `100%` unchanged `routes` / `routes_ok` exports.
