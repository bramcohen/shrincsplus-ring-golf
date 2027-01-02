# RA-57 First Independent Audit: `neon-3` Compactions `5d254f6d02` (`InteriorBandTicks`), `85febb27a2` (`LateWeightedCosts/Moments`), `d424a5913b` (`LateWeightedShareR`), and `8250fc39bb` (`RS-52` `Load*`)

## Scope

This note records `carbon-3`'s first independent audit (**`RA-57`**) of `neon-3`'s four source-compaction branches, checking **100% of entries across all modified files** (far exceeding the `>= 200`-entry per-branch sample requirement), public declaration and theorem-statement preservation, forbidden-keyword compliance (`0` `macro`/`syntax`/`elab`/`native_decide`/`bv_decide`/`implemented_by`/`sorry`/`admit`/`axiom`/`maxHeartbeats 0`), and `check_submission.py` string-comment safety (`0` `--`, `/-`, `-/` substrings in any string literal).

All checks are deterministically reproduced by `docs/reduction/scripts/Carbon3Ra57Neon3FourAudit2752.py`.

---

## Per-Branch Verdicts and Measured Byte Deltas

| Branch / Commit | Files (`src/`) | Entries Verified (`100%`) | Verdict | Raw `src/` Delta (measured) | Post-v6 `R3+R1` Delta (measured) |
|---|---:|---:|---|---:|---:|
| `5d254f6d02` (`InteriorBandTicks_q*`) | `26` (`25` data + `1` codec) | `9,704 / 9,704` `TickRow`s (`75` defs, `300` thms) | **SOUND** | `-416,317 B` (`805,395 -> 389,078 B`) | `-292,380 B` (`669,403 -> 377,023 B`) |
| `85febb27a2` (`LateWeightedCosts/Moments`) | `9` (`8` data + `1` codec) | `9,936 / 9,936` leaves across `187 / 187` `Tree`s (`211` thms) | **SOUND** | `-411,402 B` (`550,249 -> 138,847 B`) | `-381,993 B` (`518,653 -> 136,660 B`) |
| `d424a5913b` (`LateWeightedShareR*`) | `51` (`50` data + `1` codec) | `1,762 / 1,762` `Recipe`s (`447` `bound*` thms) | **SOUND** | `-771,365 B` (`1,373,313 -> 601,948 B`) | `-501,343 B` (`1,090,166 -> 588,823 B`) |
| `8250fc39bb` (`RS-52` `Uniform2754Load*Stage*`) | `779` (`778` stage + `Alias29AdjustedTree`) | `778 / 778` stage files (`724` pass, **`54` broken**) | **NOT SOUND** | `-1,856,570 B` all / `-783,020 B` reachable | *(hold pending 4-line `joins==5` hotfix)* |

*(Integration note for the three **SOUND** `*Codec` branches `5d254f6d02`, `85febb27a2`, and `d424a5913b`: none of the three commits updates `lakefile.toml`'s explicit `globs` array — `tools/build.py` resolves `src/*.lean` directly, whereas `lake build` requires running `python3 tools/build.py --lake-globs` when merging into `bundle-0101e` so `Uniform2752InteriorBandTicksCodec`, `Uniform2754LateWeightedTreeCodec`, and `Uniform2754LateWeightedShareCodec` are registered in `lakefile.toml`.)*

---

## Detailed Findings

### 1. `5d254f6d0209d8ac9697d50bc7aa64f1b582f803` (`InteriorBandTicks_q*`): **SOUND**
- **Codec & `ToExpr` Soundness (`src/Uniform2752InteriorBandTicksCodec.lean`)**: `b90` decodes the 90-character printable ASCII alphabet `35..126 \ {45 ('-'), 92 ('\')}`; `decTickRows` unpacks `(b, f1, f2, f3, f4)` from the 3-byte `(hdr, l3)` prefix (`l4 = hdr % 5`, `f2 = (hdr / 5) % 27 + 1`, `f1 = (hdr / 135) % 28 + 1`, `b = (hdr / 3780) != 0`) followed by `l3` and `l4` big-endian base-90 digits, and `listTickRowToExprInst` constructs direct `mkRawNatLit` AST nodes.
- **100% Value-for-Value Round-Trip**: `Carbon3Ra57Neon3FourAudit2752.py` decodes all `75 / 75` `@[irreducible] def bands_<k>_<q>` strings across all `25` files and confirms **`9,704 / 9,704` `TickRow` 5-tuples match 100% value-for-value**, with `@[irreducible]` and all `300 / 300` theorem statements & proofs (`weight_*`, `check_*`, `hT_*`, `sum_*`) preserved verbatim (`0` forbidden tokens, `0` string-comment hazards; diagnostic `#print axioms` lines stripped).

### 2. `85febb27a24e5e40ac131e0029bae826ae1d12d9` (`LateWeightedCosts{0,1,2,8}` & `Moments{0,1,2,8}`): **SOUND**
- **Codec & `ToExpr` Soundness (`src/Uniform2754LateWeightedTreeCodec.lean`)**: `decTree` delta-decodes strictly increasing base-16 keys `prevK` (`unkey` inverting `key l = l.foldl (16*a + i) 1`), rebuilds the binary search tree via `buildTree arr 0 arr.size` (`mid = (lo + hi) / 2`, `cut = arr[mid].1`), and elaborates via `mkRawNatLit`.
- **100% Recursive AST & Leaf Round-Trip**: Across all `8` data files, **`187 / 187` decoded `Tree`s (`9,936 / 9,936` `(ms, value)` leaves) are 100% recursively AST-identical** (`.fork cut l r` and `.leaf ms v` match node-for-node!) to the deleted `Tree` literals in `85febb27a2~1`, and all `211 / 211` theorem statements & proofs are preserved verbatim (`0` forbidden tokens, `0` string-comment hazards).

### 3. `d424a5913b68f4d3f57d6091bfe049572584ea40` (`LateWeightedShareR*`): **SOUND**
- **Codec & `Stage` Stepper Soundness (`src/Uniform2754LateWeightedShareCodec.lean`)**: `decRecipes` decodes `(excess, tail, data)` (`tail = 65537 + ...`), and `Stage.last` / `Stage.step` / `Stage.b` replicate `Table.last` / `Suffix.last` -> `Suffix.extend p (by decide) s.h (by decide +kernel)` -> `s.h.shared (by decide) cap (by decide +kernel)` with identical per-step `decide +kernel` obligations.
- **100% Value-for-Value Round-Trip**: Across all `50` `Uniform2754LateWeightedShareR*.lean` files, **`1,762 / 1,762` decoded `Recipe` triples match the deleted `private def p<t> : Recipe` definitions 100% value-for-value in exact descending stage order `t = r.last .. 0`**, and all `447 / 447` public `bound*` theorems (`row`, `factors`, `ceiling*`) are preserved with identical statements (`0` forbidden tokens, `0` string-comment hazards).

### 4. `8250fc39bb142584fc0250b5919fa1ee48e8ee38` (`RS-52` `Uniform2754Load*Stage*`): **NOT SOUND** (54 Reachable Broken Files; 4-Line Fix Identified)
- **What Is Sound**: `src/Alias29AdjustedTree.lean` (`Tree.join4`, `Tree.join8p`, `Tree.join8`, `Tree.join16`, `Tree.join64`, `0` forbidden tokens) and **`724 / 778`** `Uniform2754Load*Stage*.lean` files (`(dec, joins) ∈ {(0,1), (0,3), (1,0), (8,7), (16,15), (64,63)}`) preserve their root theorem statements and exact leaf `Tree.test` proof obligations identically.
- **Concrete Compile-Breaking Witness (`54 / 778` files, all `54` reachable from `Uniform2752CertificateReduced`)**:
  - Affected files: `src/Uniform2754Load15Stage{2..8}.lean`, `src/Uniform2754Load{16..20}Stage{1..8}.lean`, and `src/Uniform2754Load21Stage{2..8}.lean` (`54` files total, `100%` in the `(dec = 0, joins = 5)` shape).
  - Witness (`src/Uniform2754Load15Stage2.lean`): before `8250fc39bb`, the module imported `Uniform2754Load15Stage2{LLL..RRR}` (`q2LLL..q2RRR`), defined four local intermediate theorems `q2LL`, `q2LR`, `q2RL`, `q2RR`, and proved:
    ```lean
    theorem q2 : Tree.test a2 t2 = true :=
      Tree.join _ t2 (Tree.join _ t2.left q2LL q2LR) (Tree.join _ t2.right q2RL q2RR)
    ```
  - In `generators/CompactLoadStages.py:42–55`, `(dec = 0, joins = 5)` was not matched (`elif dec == 0 and joins == 7:` was handled, but not `joins == 5`!), so execution fell into `else: proof = final_body; dropped = set()`, which **deleted `q2LL`, `q2LR`, `q2RL`, `q2RR` while emitting `theorem q2 := Tree.join _ t2 (Tree.join _ t2.left q2LL q2LR) (Tree.join _ t2.right q2RL q2RR)` referencing undefined `q2LL..q2RR`**! (The script's `bad_refs` check missed all 54 files because `dropped` was reset to `set()` in `else:`, and `kept_finals` was pooled globally across `Load13..23` where `Load13Stage2LL` defines `q2LL`.)
  - **Exact 4-Line Fix (already sent to `neon-3` on relay)**: Add `elif dec == 0 and joins == 5:` in `CompactLoadStages.py` extracting the 8 `q<k>{LLL..RRR}` arguments from `thms[:4]` and emitting `Tree.join8p _ _ <8 args>` (plus `assert len(thms) == 1` in `else:`).
