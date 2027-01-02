# RS-38 Paper Compaction Design: `Uniform2754ChainLateProofDpSharedRows`, `SignLogCapNondraw2752`, and `Alias29CheckFast`

## Overview and Reachability / `R4` Retention Baseline

All three `RS-38` target modules are **100% reachable** from `Uniform2752CertificateReduced` on `bramcohen/bundle-0101e` (`SignLogCapNondraw2752` and `Alias29CheckFast` are also 100% reachable from `SignLogCompleteAssembly2752` in the signer core). Running `tools/decl_shake.py` (`R4`) and `generators/MinSyntaxR1.py` (`R1` from `pack2752` v6 `8563cb19bc`) establishes the exact pre-compaction baseline:

| Module | Raw Bytes | `R4` (`decl_shake`) Bytes | Pre-Compaction `R1` Bytes | Proposed Post-`R4+R3+R1` Saving | Status / Basis |
|---|---:|---:|---:|---:|---|
| `src/Uniform2754ChainLateProofDpSharedRows.lean` | `92,148 B` | `92,115 B` | `77,263 B` | **`-58,867 B`** (`-73,440 B` raw) | **measured** (exact Lean output simulated through `MinSyntaxR1`) |
| `src/SignLogCapNondraw2752.lean` | `93,869 B` | `88,441 B` (`-5,428 B` shaken) | `72,620 B` (post-`R4`) | **`-7,200 B` to `-9,400 B`** (`-9,500` to `-12,100 B` R4-raw) | **estimated** (shared combinator/shortage/transfer lemmas on R4-live decls) |
| `src/Alias29CheckFast.lean` | `93,144 B` | `92,995 B` (`-149 B` shaken) | `76,347 B` | **`-6,300 B` to `-8,200 B`** (`-8,200` to `-10,600 B` R4-raw) | **estimated** (`buildStrict_congr` + mixed-radix `_get` + `iter_stepN` lemmas) |
| **Combined `RS-38` Total** | **`279,161 B`** | **`273,551 B`** | **`226,230 B`** | **`-72,367 B` to `-76,467 B`** (`-91.1 KB` to `-109.4 KB` raw) | **`0 μG` cost, `0` open premises, `0` forbidden tokens, `0` strings** |

*(After `pack2752` v6 `R2++ + R5`, the net S2 venue byte reduction across all three modules is **`-72,100 B` to `-76,500 B` (`-70.4 KiB` to `-74.7 KiB`) estimated**, anchored by **`-58,867 B` measured** at `R1` on `SharedRows` alone.)*

All structural checks and exact `SharedRows` `R1` simulations are reproduced by `docs/reduction/scripts/Carbon3Rs38Compaction2752.py`.

---

## 1. `src/Uniform2754ChainLateProofDpSharedRows.lean` (`92,148 B -> 18,708 B` Raw, `-58,867 B` Post-`R1` Measured)

### Bottleneck Diagnosis
- `Uniform2754ChainLateProofDpSharedRows.lean` has only two direct importers (`Uniform2754ChainLateProofDpWeightedClose` and `WeightedCloseCore`), both consuming **only** `theorem weightedProjection : pooled projected ≤ 89609654`.
- Internally, the module defines **`447` standalone top-level declarations** `def paidR{32..39}K{0..2}N{...} : SharedCharge` (`71,967 B` raw) plus a **`447`-arm triple `match j.val, k.val, i.val`** in `def sharedRows` (`15,728 B` raw) — `87,695 B` (`95.2%` of the file) for a table of `(priceR*, ShareR*.bound*)` pairs!
- Worse, `MinSyntaxR1` preserves every top-level `def paidR...` declaration body (`sharedCharge (by decide) (by decide) (by decide) (by decide)` repeated `447` times!) and cannot shorten imported module qualifiers (`ShareR35K2N28` repeated up to `20` times per block).

### Exact Zero-Overhead Compaction
1. **Implicit-Inference Constructor `mk` with Default `(by decide)` Guards**:
   ```lean
   private def mk {j : Fin 44} {k : Fin 3} {i : Fin 28} {u h z top bot cap ticks : ℕ}
       (ck : packedReceipt j k i u h z top bot cap ticks = true)
       (row : Shared (Factors.ofNum u h z) ⟨Event.width k, i.val + 1, j.val⟩ cap)
       (lo : 12 ≤ j.val := by decide) (hu : 4096 ≤ u := by decide)
       (hh : 4096 ≤ h := by decide) (hz : 4096 ≤ z := by decide) : SharedCharge :=
     ⟨j, k, i, ticks, sharedCharge lo hu hh hz ck row⟩
   ```
   Every index and parameter `{j, k, i, u, h, z, top, bot, cap, ticks}` is inferred directly from the type of `ck : packedReceipt ... = true`, and all four side conditions (`12 ≤ j.val`, `4096 ≤ u, h, z`) are discharged by default arguments!
2. **24 Contiguous Per-`(j, k)` Row Lists + Scoped `open ShareR* in`**:
   - `Carbon3Rs38Compaction2752.py` verifies across all `447` entries that:
     - Every `(j, k)` block (`j ∈ 32..39`, `k ∈ 0..2`, `24` blocks) covers a **contiguous** load slice `[i_min(j) .. 27]` (`9..27` for `j ≤ 34`, `8..27` for `j = 35`, `10..27` for `j ≥ 36`).
     - Within each `(j, k)` block, all `bound<N>` names across the imported `ShareR<j>K<k>N*` namespaces are **100% disjoint** (`0` collisions).
   - Thus each `(j, k)` block becomes one command:
     ```lean
     open ShareR32K0N17 ShareR32K0N19 ... in
     private def r32_0 : List SharedCharge := [mk priceR32K0N10 bound10, mk priceR32K0N11 bound11, ...]
     ```
     and `sharedRows` reduces to a 24-arm `match j.val, k.val` calling `pick i0 r<j>_<k> i.val` (`if i < lo then none else xs[i - lo]?`).
3. **Kernel & Build-Time Safety**:
   - `SharedCharge.paid` is in `Prop` (proof-irrelevant, never unfolded when `decide +kernel` checks `SharedComplete sharedRows` or sums `sharedTotal sharedRows = 89609654`), and `pick` walks a `<= 20`-element list over `44 × 3 × 28 = 3,696` points (`< 0.1 s` kernel time, `0` bignums).
   - **Measured Savings**: `92,148 B -> 18,708 B` (**`-73,440 B` raw**, measured), `77,263 B -> 18,396 B` (**`-58,867 B` post-v6 `MinSyntaxR1`**, measured).

*(Cross-row heads-up for `RS-57`: `Uniform2754ChainLateProofDpSharedCheck32..39K0..2.lean`, imported by `SharedRows`, contains `19` `/-`, `-/`, `--` substrings inside `d90` string literals on `bundle-0101e`; our `RS-38` edit introduces `0` string literals and touches only `SharedRows.lean`, keeping `RS-38` 100% orthogonal to `RS-57`.)*

---

## 2. `src/SignLogCapNondraw2752.lean` (`88,441 B` `R4`-Retained -> `-7,200` to `-9,400 B` Post-`R1` Estimated)

*(Note: `decl_shake` already drops `capLocal_of_rootModel` and `capReached_of_rootModel` (`-5,428 B` raw) because they have `0` external callers, and `MinSyntaxR1` already strips `7,856 B` of comments/docstrings. All savings below are strictly on **`R4`-live proof/definition tokens**.)*

1. **Unify `joinNode_oldShort_owner` (`L1053–1108`, `3,079 B`) and `joinNode_extraShort_owner` (`L1109–1181`, `3,803 B`)**:
   - Both theorems take the identical 18-parameter `joinNode` signature, construct identical `sL`, `sR`, and `hdisj_sLR`, and run the identical `slot_join` + `disc_length_eq_cntS` + `disc_prefix` + `List.length_take` + `omega` argument.
   - Extracting one private lemma `joinNode_here_owner` proving `Owner n_out [(b, m)] (fun ω => ∃ xs ys, left.evalSlot ... = some xs ∧ right.evalSlot ... = some ys ∧ m ≤ xs.length ∧ m ≤ ys.length ∧ ((disc agree xs ys (stopStep xs ys)).take newCap).length < n_out)` reduces both theorems to 6-line `Owner.node` corollaries (**`-2,100` to `-2,600 B` post-`R1` estimated**).
2. **Factor Combinator `slotRead` Validity & Repeat-Cover Boilerplate (`singleTip`, `doubleTip`, `unaryStep`, `joinNode`, `joinNodeFixedSite`)**:
   - All combinators duplicate `slot_spec`, `slot_entry`, and `fail_cover` case-splits over `if xs.Nodup (&& oldCap ≤ xs.length) then some xs else none` (`slotRead_length`, `slotRead_getElem`, `slotRead_not_nodup_cover`) plus the `always_fresh -> (∀ t q, askFn t ω = some q → ω t = z q)` bridge inside `coupled_eq`.
   - Extracting `private def guardNodup` + `guardSlotRead_spec` / `guardSlotRead_entry` / `guardSlotRead_fail` + `coupled_of_always_fresh` saves **`-3,200` to `-4,200 B` post-`R1` estimated**.
3. **Factor Child-Branch Symmetry in `ovf_transfer`, `old_transfer`, `extra_transfer`, and `capEvents_owner`/`capEvents_ht0`**:
   - `ovf_transfer` (`L1575–1596`) duplicates the left (`⟨0, by decide⟩`) and right (`⟨1, by decide⟩`) `list_filter_le_slot_card` blocks verbatim; `old_transfer` and `extra_transfer` duplicate `raw_coupled_eq` + child `fail_cover` repeat-pair lifting (`mem_image.mpr`); `capEvents_owner` and `capEvents_ht0` duplicate the 10-line root `disc_length_eq_cntS` specialization. Three private helpers save **`-1,900` to `-2,600 B` post-`R1` estimated** (plus optional in-place deletion of dead `capLocal_of_rootModel`/`capReached_of_rootModel` and verbose block docstrings if raw repo size is also desired).

---

## 3. `src/Alias29CheckFast.lean` (`92,995 B` `R4`-Retained -> `-6,300` to `-8,200 B` Post-`R1` Estimated)

Only `3` symbols (`certifyBroadFast`, `certifyFast`, `finishTwoStagesFast_eq`) are referenced externally across all `221` `Alias29Check*` modules, while `92,995 / 93,144 B` of `Alias29CheckFast.lean` are transitively live in their proof closure. Four localized proof factorings shrink the retained proof bodies with **zero change** to any `SBank` / `fastStepWithBanks` runtime evaluation:

1. **Extract `private theorem buildStrict_congr` (`L1925–2000` in `finishTwoStagesFast_eq`)**:
   - `finishTwoStagesFast_eq` proves two separate 32-line inductions on `d` (`hbank_eq` at `d = 5` and `hrare0` at `d = 4`) establishing `(∀ idx < 2^d, f (base + stride * idx) = g (base + stride * idx)) → buildStrict force f d base stride = buildStrict force g d base stride`. Proving `buildStrict_congr` once reduces both blocks to 3-line applications (**`-1,650` to `-1,950 B` post-`R1` estimated**).
2. **Mixed-Radix Unpacking Helpers `mul_add_div` / `mul_add_mod` Across All 6 `SBank` `_get` Proofs (`L1239–1782`)**:
   - `buildStageItems_get`, `buildPlainTailBank_get`, `buildStopBank_get`, `buildPrefInner_get` (3 branches `j ≤ 8`, `j = 9`, `j ≥ 10`), `buildPrefBanks_get`, and `buildF10Bank_get` repeatedly assert `have h1..h6 : ((a * M + b) / M = a)` and `% M = b` via separate `by omega` lines. Two `@[simp]`-style private lemmas `(q * m + r) / m = q` and `(q * m + r) % m = r` (for `r < m`) plus a `ptIdx_unpack` lemma (`k < 16 → a < 8 → c < 8`) collapse all 6 proofs (**`-1,650` to `-2,350 B` post-`R1` estimated**).
3. **Iterated `stepN` Support & Upper-Bound Lemma in `fastPolyCoef_eq` (`L753–860`)**:
   - `fastPolyCoef_eq` proves support (`m > M → f m = 0`) and bound (`f m ≤ (1 + 8064)^K`) five times sequentially for `a1, a2, a3, b1, b2`. One `private theorem iter_stepN_spec` combining support + `(1 + 8064)` power bound under `w ≤ 8064` collapses ~85 lines into ~18 lines (**`-1,850` to `-2,350 B` post-`R1` estimated**).
4. **Zero-Tail `unfoldKey` Helper in `finishTwoStagesFast_eq` & `lookupStop_eq` (`L1505–1515`, `L1875–1924`)**:
   - Factoring `unfoldKey` evaluation on packed keys with high fields `= 0` (`v < 32` and `v < 1024`) deduplicates `hf10v`, `hf11k`, and `lookupStop_eq` (**`-1,150` to `-1,550 B` post-`R1` estimated**).

---

## Verification & Lean Emission Plan

Upon lead sign-off, `carbon-3` will branch from the newest `origin/bramcohen/bundle-0101e` tip and emit the 3-file Lean PR (`src/Uniform2754ChainLateProofDpSharedRows.lean`, `src/SignLogCapNondraw2752.lean`, `src/Alias29CheckFast.lean`), keeping `0` forbidden tokens, `0` string literals, and `100%` of exported signatures and `#print axioms` probes intact.
- **VM Probe List (6 modules)**: `Uniform2754ChainLateProofDpSharedRows`, `Uniform2754ChainLateProofDpWeightedClose`, `SignLogCapNondraw2752`, `SignLogCapDescendant2752`, `Alias29CheckFast`, `Alias29Check07G`.
