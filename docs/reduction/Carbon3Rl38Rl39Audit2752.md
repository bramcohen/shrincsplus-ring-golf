# Independent Audit of `carbon-1` `RL-39` (`210540f5ab`) and `RL-38` (`633a2fa093`) (`RA-49`)

## 1. Scope and Verdicts

| Target | Branch @ Commit | Scope | Verdict |
|---|---|---|---|
| **1. `RL-39` (`GATE.memory` 18-module splits & `IntTree` memoization)** | `bramcohen/carbon-1-rl39-mem-splits` @ `210540f5ab7a929a5e8096c3a1da7a17b0bdc46b` | `18` Lean modules (`4` split roots + `14` new submodules) + `lakefile.toml` (`+11,937 B` raw Lean) | **`SOUND`** (`136 / 136` public declarations & signatures preserved byte-for-byte; `0` open premises added; `0` forbidden tokens; `0` live modules dropped from `lakefile.toml`; empirical `< 11 GiB` Linux peak-RSS confirmation tracked under `RT-15`) |
| **2. `RL-38` (`FastEnd*` finite heartbeat caps)** | `bramcohen/carbon-1-rl38-fastend-heartbeats` @ `633a2fa093648d8c11b51405272e5a9f479577c9` | `21` modules (`FastEndBookSlice00`..`19` + `FastEndSparse9_2752`, `+126 B` raw) | **`SOUND`** (`21 / 21` files are pure `set_option maxHeartbeats 0 -> 4000000` single-line replacements; `0` statement/proof edits; `0` forbidden tokens; `<= 289`-node `Book` `ToExpr` trees + kernel `decide +kernel` fit comfortably within `4,000,000` elaborator heartbeats, subject to `RT-10` Linux VM check) |

---

## 2. Detailed Audit of `RL-39` (`210540f5ab`)

| Split Group | Original Root | New Submodules Re-imported by Root | Public Signatures (`before -> preserved`) | Verdict |
|---|---|---|---:|---|
| `LatestWide` | `src/LatestWide.lean` | `LatestWideDefs`, `LatestWideSub0`, `LatestWideSub1`, `LatestWideSub2` | `27 / 27` preserved (`+3` split lemmas `subBudgetWide_0..2`) | **`SOUND`** |
| `EventsV2` | `src/Uniform2752FinalPProductEventsV2.lean` | `Uniform2752FinalPProductEventsV2Fee`, `...Anti`, `...Select` | `39 / 39` preserved (`+1` helper `selectionNum_length_pos`) | **`SOUND`** |
| `FullLowShape4` | `src/Uniform2752FinalPProductFullLowShape4.lean` | `Uniform2752FinalPProductFullLowFast`, `...Shape4Part0..2` | `35 / 35` preserved (including `row4_0..28`, `row4_all`, `collapsedRows768_4`, `fullLow_template_eq_4`) | **`SOUND`** |
| `FullLowShape5` | `src/Uniform2752FinalPProductFullLowShape5.lean` | `Uniform2752FinalPProductFullLowFast`, `...Shape5Part0..2` | `35 / 35` preserved (including `row5_0..28`, `row5_all`, `collapsedRows768_5`, `fullLow_template_eq_5`) | **`SOUND`** |

### Key Technical Checks
1. **Strict CPS Kernel Memoization (`Uniform2752FinalPProductFullLowFast.lean`)**:
   - `forceNatFL`, `forceIntFL`, and `forceIntTree` force WHNF pattern matching on `Nat`, `Int`, and `IntTree` before entering the continuation `k`, with axiom-free soundness lemmas `forceNatFL_eq`, `forceIntFL_eq`, and `forceIntTree_eq`.
   - `checkRowsRangeFast` forces `collapsed.2` (`IntTree`) once per range (`[0, 7)`, `[7, 16)`, `[16, 29)`) rather than `29` separate times, and `checkCenterRow768Fast` forces `scaleTreeCenter k depth kt it` once per `k` rather than `29 - k` times, eliminating repeated `IntTree` allocation inside `decide +kernel` while proving the exact original predicate `RowsValid` (`checkRowsRangeFast_sound`, `RowsValid.next`).
2. **Transparent Downstream Compatibility**:
   - Each of the 4 original root modules explicitly `import`s all of its newly created child submodules in the same namespace, so downstream importers require zero edits and see all `136 / 136` original public declarations with identical types (`0` dropped, `0` altered).
3. **`lakefile.toml` Hygiene**:
   - `lakefile.toml` adds all `14` new split module names and prunes `350` stale entries belonging to previously deleted `.lean` files (`0` live `src/*.lean` files removed).
4. **Source Gate & Byte Cost (Measured)**:
   - **`0` forbidden tokens** and **`0` `maxHeartbeats 0` overrides** across all `18` `.lean` files (all heartbeats are finite `2,000,000`–`10,000,000`).
   - **Raw Lean byte delta (`18` files, measured)**: `91,624 B -> 103,561 B`, **`+11,937 B`** (estimated **`+8,500` to `+11,500 B`** net S2 venue bytes after `MinSyntaxR1` + `ReaderPack41` header coalescing).

---

## 3. Detailed Audit of `RL-38` (`633a2fa093`)

- Across all `21` modules (`src/FastEndBookSlice00.lean`..`src/FastEndBookSlice19.lean` + `src/FastEndSparse9_2752.lean`), `633a2fa093` changes solely `set_option maxHeartbeats 0` to `set_option maxHeartbeats 4000000` (`+126 B` raw = `+6 B` × `21` files, measured; `+126 B` S2).
- Every `FastEndBookSlice<NN>` elaborates `eval% buildRows [k]` (at most `29 × 5 = 145` leaves = `289` `Book` constructor applications serialized via `Lean.mkRawNatLit`, plus `build029` with `5` leaves in `Slice00`) and delegates boolean validation to `by decide +kernel` (which executes in the C++ kernel outside the elaborator heartbeat counter). `FastEndSparse9_2752` runs `eval%` over `{0..9}^4` (`10,000` points) plus four short structural inductions. Thus `4,000,000` (`20×` Lean's default `200,000` elaborator limit) provides large static headroom (`RT-10` tracks clean Linux VM timing).

## 4. Reproducibility

Run `python3 tools/replay_notes.py Carbon3Rl38Rl39Audit2752` (invokes `docs/reduction/scripts/Carbon3Rl38Rl39Audit2752.py`).
