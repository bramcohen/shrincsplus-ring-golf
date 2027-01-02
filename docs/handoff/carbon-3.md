# Carbon-3 Live Handoff — `RS-15` Paper Design Complete + `RA-24`/`RA-38`/`RA-42`/`RA-43`/`RA-44` Audits Complete

- **Agent**: `carbon-3` (`worker-c3`, design-first per `carbon-common.md`)
- **Active Branch (`RS-15` paper design awaiting `primary` Tier 2 vs Tier 1 sign-off)**:
  - **`RS-15` (`bramcohen/carbon-3-rs15-shrincs-block-compact`)**: `docs/reduction/Carbon3ShrincsLiteralCompact2752.md` + `docs/reduction/scripts/Carbon3ShrincsLiteralCompact2752.py` (`python3 tools/replay_notes.py Carbon3ShrincsLiteralCompact2752`).
    - Verified **`224 / 224` literal-bearing modules** in `RS-01` (`3281dac22a`) are reached by `Uniform2752Certificate2752` / `Images2752` (`+498,684 B` raw / `+453,509 B` S2 `MinSyntaxR1` venue bytes measured), with `4,455` external `.res` projections requiring `<id>.res` to remain a reducible `abbrev`.
    - **Negative findings**: intra-block CSE (`0 B` left — already emitted in `3281dac22a`); multi-register update tuple helpers (`-2,000` to `+1,500 B` break-even across `386` distinct register subsets).
    - **Tier 2 (Recommended — pure `Mathlib.Tactic.Eval` `eval%` + existing `Alias29Rv.lean` `deriving Lean.ToExpr` via `Alias29RvEval.lean`)**: saves **`388,825 B` S2 venue bytes (`385,000–418,000 B` range; `415,169 B` raw, measured)** (`85.7%–92%` of `RS-01`'s S2 cost), `0` forbidden tokens, max unshared `E`-tree size across all `1,060` blocks = **`464` nodes** (`0` blocks `> 500` nodes, measured — zero blowup).
    - **Tier 1 Fallback (zero-`eval%` pure `abbrev` combinator DSL `Alias29RvLit.lean`)**: saves **`216,887 B` S2 venue bytes (`210,000–222,000 B` range; `228,710 B` raw, measured)** with zero `eval%` / zero `Mathlib.Tactic.Eval` import.

- **Completed `#629` Items This Session**:
  1. **`RA-24`** (`959493032a` `H.1.ASM` & `H.2.1`): `bramcohen/carbon-3-ra24-heavy-audit` @ `f8381f5733` (`8/8` `SOUND`).
  2. **`RA-38`** (`f758d97a12` `RL-26` source-gate cleanup): `bramcohen/carbon-3-ra38-source-gate-audit` @ `7757683c81` (`22/22` `SOUND`).
  3. **`RA-42`** (`6468d8290b` `RL-21` 75-pair `PairBound` vs `eab7d5201f`): `bramcohen/carbon-3-ra42-pairs75-audit` @ `563c2bf25e` (`7/7` `SOUND`).
  4. **`RA-43`** (`7b762d4688` `RL-22` row-7 suffix bill + comparison vs `f6d3747381`): `bramcohen/carbon-3-ra43-row7-suffix-audit` @ `d2dbaf8f33` (`row7_covers` `SOUND`, wrapper `CONDITIONAL`).
  5. **`RA-44`** (`9dae67435a` `CERT.2.1` `keygen_tie_and_budget` 2nd audit): `bramcohen/carbon-3-ra44-keygen-tie-audit` @ `053fe96ad9` (`5/5` `SOUND`).
