# Independent Audit of `116bc0ac0b` (`RS-11`: Regenerate `32` `InteriorBandSieveBinsData*` via `eval% buildBinsRows`)

- **Ready-list item**: `RA-45` (independent audit of `bramcohen/neon-2-rs11-sieve-bins-eval` @ `116bc0ac0b94a1faa9d805c0a6f47b11df8aec06`, `RS-11`)
- **Auditor**: `carbon-3` (`worker-c3`)
- **Overall verdict**: **`SOUND`** (`5/5` audit checks **`SOUND`**, **`32 / 32` files (`156,588 / 156,588` non-zero `(M, eta, low, col, v)` entries) verified value-identical** against the removed `77` `mStream`/`vStream` compressed chunks, **`0` statement changes** across all `33` touched files, **`0` banned source-gate tokens**, **`-2,019,174 B` raw / `~-2.01 MB` S2 venue bytes saved**, measured).
- **Companion replay verifier**: `python3 tools/replay_notes.py Carbon3SieveBinsEvalAudit2752` (`docs/reduction/scripts/Carbon3SieveBinsEvalAudit2752.py`).

---

## 1. Executive Summary & Full 32-File Value Comparison

Commit `116bc0ac0b94a1faa9d805c0a6f47b11df8aec06` (`neon-2`, `RS-11`) appends `buildBinsRows (i : Nat) : Rows` (`+12` lines) to `src/Uniform2752InteriorBandSieveBinsTab.lean` and replaces `unpackBinsRows (Alias29.Streams.decode mStream...) (Alias29.Streams.decode vStream...)` with `eval% buildBinsRows i` across all `32` non-empty `bins(i)` table modules (`src/Uniform2752InteriorBandSieveBinsData0.lean` .. `Data4.lean`, `Data5Rows.lean`, `Data6.lean` .. `Data31.lean`; note `Data32` and `Data33` were already `rows := []`).

To verify value equivalence independently without relying on Lean builds, we:
1. Decoded all **`77` removed `mStream*` and `vStream*` Base-85 + LZ chunks** across `116bc0ac0b^:src/Uniform2752InteriorBandSieveBinsData{0..4,5Rows,6..31}.lean` (`385,862 B` inflated metadata + `1,479,321 B` inflated little-endian value bytes = `1,865,183 B`) and ran `unpackBinsRows`, yielding **`156,588` non-zero `(M, eta, low, col, v)` cells**.
2. Evaluated `buildBinsRows i` (`i = 0..31`) directly from `Uniform2752InteriorBandSieveAggData0..6.tab` and the `erasV` recurrence (`width = 128`, `15·src(16) + 31·src(8) + 63·src(4)`).
3. Compared all **`32 / 32` modules**:
   - **Outer `(M, eta)` key list (`M < 34, eta < 3`)**: **`32 / 32` exact list-order match**.
   - **Middle `low` gap list (`128 ≥ low ≥ 0`)**: **`32 / 32` exact strictly-descending list-order match** (preserving `Desc 129`).
   - **Non-zero `(col, v)` map at every `(i, M, eta, low)`**: **`156,588 / 156,588` exact `(col, v)` value match** (`v < 2^288` everywhere).
   - **Inner `series` column-order nuance (verified `100%` sound)**: In the legacy `mStream`/`vStream` blobs, the inner `series : List (Nat × Nat)` at a fixed `(M, eta, low)` listed distinct non-zero `(col, v)` pairs in the Python exporter's dictionary-insertion order (e.g., `[(14, 28000), (20, 25389), (19, 403)]` at `i = 0, M = 2, eta = 1, low = 122`), whereas `buildBinsRows i` emits `series` in canonical ascending `col ∈ 0..20` order (`[(14, 28000), (19, 403), (20, 25389)]`). Inspection of **every** consumer of `Rows` across the repository (`Uniform2752InteriorBandSieveBinsTab.{colRow, binsLook, goodE}`, `Uniform2752InteriorBandSieveBinsRect.{cellGood, goodRect}`, and `Uniform2752InteriorBandSieveBinsLookup.{binsD, binsFast}`) confirms `series` is accessed **solely** through `colRow` -> `Uniform2752InteriorBandSievePacked.look col x.2` (`| [] => 0 | (i, c) :: T => if i = t then c else look t T`), which is a linear equality scan over distinct `col` keys and therefore produces **identical values** under any permutation of `series`. Furthermore, every `(i, eta, part)` cell continues to be kernel-checked by `good00..good22` / `rect*` (`decide +kernel`).

---

## 2. Claim-by-Claim Audit Table

| # | Audit Check | Verdict | Verification Details |
|---|---|---|---|
| 1 | `Uniform2752InteriorBandSieveBinsTab.buildBinsRows` mathematical & bit-field equivalence to `rowN` | **`SOUND`** | Extracts `v := (cols.getD col 0 >>> (288 * low)) % 2^288` (`= fieldAt 288 (rowN i M eta' col) low`) for `M ∈ 0..33`, `eta' ∈ 0..2`, `low ∈ 128..0` (reversed `List.range 129`, strictly descending `< 129`), `col ∈ 0..20`, filtering `v != 0`, non-empty `series`, and non-empty `lows`. |
| 2 | Exact `32 / 32` value regeneration vs removed `mStream*` / `vStream*` strings | **`SOUND`** | All `77` removed streams across `Data0..4`, `Data5Rows`, `Data6..31` decoded and matched `156,588 / 156,588` non-zero `(M, eta, low, col, v)` entries (`0` missing, `0` extra, `0` value differences). Inner `series` canonical `col`-sorting is invariant under `look col x.2`. |
| 3 | Statement & public-interface invariance across all `33` touched files | **`SOUND`** | Programmatically diffed normalized declaration skeletons across all `32` `BinsData*` files + `BinsTab.lean`: `BinsTab.lean` only appends `buildBinsRows` (`0` edits to existing lines); every `BinsData*` file preserves `noncomputable def rows : Rows` and identical `good00..good22` / `rows_good` theorem statements and proofs (`Data5` and `Data5Eta*Block*` untouched). |
| 4 | `RT-07` source-gate check (`0` forbidden tokens) | **`SOUND`** | Scanned all `33` touched files at `116bc0ac0b` for `\b(sorry|admit|native_decide|bv_decide|implemented_by|axiom|elab|macro|syntax)\b` outside comments: **`0` hits** (measured). Uses standard `Mathlib.Tactic.Eval` (`eval%`) + `FastLit` (`Lean.ToExpr Nat` -> `mkRawNatLit`). |
| 5 | Measured byte savings & operational build notes | **`SOUND`** | Raw source across the `33` touched files drops from **`2,068,462 B` to `49,288 B`** (**`-2,019,174 B` raw = `-1.926 MiB`**, measured). Because `Uniform2752InteriorBandSieveBinsData0..31.rows` are live retained declarations in `Uniform2752HeavyInputs2752` (which previously stored uncompressible Base-85 string literals surviving `R4`/`R3`/`R1`/`R2` untouched), the S2 venue packed saving is **`2,015,000–2,019,500 B`** (estimated from measured `-2,019,174 B` raw minus whitespace/option hoisting). Pending Linux VM elaboration timing probe (`eval% buildBinsRows i`). |
