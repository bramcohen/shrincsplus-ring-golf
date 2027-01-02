# Independent Audit of `a91fb1afec` (`LateWeighted`), `015d75d0fd` (`RimArithmeticEndSide`), and `9322373923` (`Alias29Check07..28{B..G}`)

Auditor: `carbon-2` (`worker-c2`)
Replay script: [Carbon2LateWeightedEndSideCheckBGAudit2752.py](scripts/Carbon2LateWeightedEndSideCheckBGAudit2752.py)

## Summary Verdicts

| Commit | Branch | Scope | Verdict | Measured Raw / Post-R1 Delta (Live 2,752 Closure) |
|---|---|---|---|---|
| `a91fb1afec1c899cc867be4a0abf0f5caf9bfba1` | `bramcohen/neon-2-rs-lateweighted-ok` | `Uniform2754LateWeightedTreeCodec` + 8 `Uniform2754LateWeighted{Costs,Moments}{0,1,2,8}` files (`+32 / -398` lines) | **SOUND** | **`-23,704 B` raw / `-22,617 B` post-R1** (`9 / 9` files live in both module-import and `R4` `decl_shake.py` closures). |
| `015d75d0fd5dee8d21d657d2c429a38a655145a7` | `bramcohen/neon-2-rs-endside` | `Uniform2754RimArithmeticEndSide` (`+134 / -384` lines) | **SOUND** *(0 B post-R4 2,752 savings)* | Raw `import`-reachable (`-15,820 B` raw / `-14,039 B` standalone R1), **but `0 / 1` files survive `R4` (`decl_shake.py`)** (`0 B` post-R4 / packed 2,752 delta after `RS-10b` / `S1b`). |
| `9322373923abc7047fd9478fe78c034097daedb2` | `bramcohen/neon-2-rs-alias29check-bg` | `Alias29CheckFast` + 132 `Alias29Check{07..28}{B..G}` files (`+971 / -1584` lines) | **SOUND** | **`-36,601 B` raw / `-34,892 B` post-R1** (`133 / 133` files live in both module-import and `R4` `decl_shake.py` closures). |

---

## 1. Detailed Audit of `a91fb1afec1c899cc867be4a0abf0f5caf9bfba1` (`LateWeighted`)

- **Source-gate & packer hygiene:** 0 forbidden tokens (`sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by`, `axiom`, `elab`, `macro`, `syntax`), finite `maxHeartbeats` (`50000000`, with `Elab.async false` already present across all 8 files), and 0 hyphens inside string literals across all 9 modified files.
- **Helper & proof-tree isomorphism:**
  - `src/Uniform2754LateWeightedTreeCodec.lean` adds `theorem fk` (`(Tree.fork k l r).check p = true` from `hl` and `hr` via `(Bool.and_eq_true _ _).mpr ⟨hl, hr⟩`) and `theorem lf` (`(h : t.check p = true := by decide +kernel) : t.check p = true := h`).
  - Across all 8 `Costs{0,1,2,8}` and `Moments{0,1,2,8}` files, every public `costs{g}_{k}_ok` and `moments{g}_ok` theorem preserves its exact type statement, and every `fk` / `lf` proof term is verified 100% structurally isomorphic to the `.fork` binary tree of the corresponding `Tree` definition.
  - Peak leaf aggregation per single theorem is `25` leaves (`moments2_ok` in `Uniform2754LateWeightedMoments2.lean`, `2,000,000` heartbeats/leaf under `maxHeartbeats 50000000`) and `21` leaves (`moments8_ok`, `2,380,952` heartbeats/leaf).
- **Closure reference check:** The `187` deleted sub-leaf theorems (`cost*_*_*_ok`, `mom*_*_ok`) have **0** external or internal dangling references across all `29,992` `src/*.lean` files in the tree. All `9 / 9` modified files are live in the 2,752 `R4` closure (`-23,704 B` raw / `-22,617 B` post-R1 measured).

---

## 2. Detailed Audit of `015d75d0fd5dee8d21d657d2c429a38a655145a7` (`Uniform2754RimArithmeticEndSide`)

- **Source-gate & packer hygiene:** 0 forbidden tokens, finite `maxHeartbeats` (`8000000`), and 0 string literals.
- **Bit-exactness & typecheck soundness:**
  - Adds `private def decP (n : ℕ) : Pattern` (extracting bits `11..0` as 4 triples of `Bool`) and `private def mk (n a b c d e f : ℕ) (h : (⟨a,b,c,d,e,f⟩ : RankTwo) = rawRankTwo (decP n) := by decide +kernel) : CheckedTwo := ⟨decP n, ⟨a,b,c,d,e,f⟩, h⟩`.
  - `CheckedTwo.checked` in `src/Uniform2754RimArithmeticDefTwoCore.lean` has exact field type `value = rawRankTwo pattern`, matching `mk`'s `h` parameter direction identically.
  - All `128` `cached<N>` entries (`cached731`..`cached3583`) decode under `decP N` to the exact 12-Boolean `Pattern` list of `015d75d0fd^`, carry identical 6-tuple `RankTwo` moments, and keep `def cache (n : ℕ) : CheckedTwo` unchanged. Its sole caller (`src/Uniform2754RimArithmeticEndLaterSide.lean`, `compute cache = 0x0 := by decide +kernel`) evaluates `decP N = p` via closed `Nat.testBit` kernel primitives.
- **2,752 `R4` closure accounting note (`0 B` post-R4 packed credit):** While `Uniform2754RimArithmeticEndSide` remains in the raw module-`import` graph of `Uniform2752CertificateReduced` + `Images2752` (`import_reachable = 1`, `-15,820 B` raw / `-14,039 B` standalone R1), **declaration-level shaking (`decl_shake.py`, `R4`) prunes `Uniform2754RimArithmeticEndSide` completely (`0 / 1` surviving R4 modules)** because `RS-10b` / `S1b` removed all live declaration calls into `side02L` / `side02R` (`Uniform2754RimArithmeticEndLaterSide`). The commit is sound and safe to merge, but contributes **`0 B` post-R4** to the packed 2,752 certificate bundle and must not be credited against the 2,752 packed gap.

---

## 3. Detailed Audit of `9322373923abc7047fd9478fe78c034097daedb2` (`Alias29Check07..28{B..G}`)

- **Source-gate & packer hygiene:** 0 forbidden tokens, finite `maxHeartbeats` (`90000000`), and 0 string literals across all 133 modified files.
- **Helper & definitional equivalence check:**
  - `src/Alias29CheckFast.lean` adds `mkV`, `mkC`, `cv`, `cc`, and `finish2` inside `Alias29.Integer.CheckFast`, with 0 identifier collisions across all `156` modules referencing `CheckFast`.
  - `mkV u q d U data idx` unfolds definitionally to `Tree.read (fun k => broad u q (10 - d) k (memo U)) (fetch data idx)` and `mkC u q d U F data idx` unfolds definitionally to `Tree.read (uncached u q d U F) (fetch data idx)`, preserving exact definitional equality of `v1..v10` and `c1..c10` for all downstream `Alias29Check{07..28}{G,H,I}` consumers.
  - `cv` and `cc` forward directly to `certifyBroadFast` (`U = uniform u q d`) and `certifyFast` (`U = uniform (firstWidth u (11 - d)) q d`, `F = phase (firstWidth u (11 - d)) q d`) with `:= by decide +kernel` auto-parameters.
  - `finish2` unifies its implicit `{a b : Nat}` directly from the expected `finishAt u q 0 = A ∧ finishAt u q 16 = B` theorem statement (identical to the merged `Alias29Sections.{kg,sg,vf}` expected-type unification before auto-param synthesis) and rewrites via `← finishTwoStagesFast_eq`.
  - All `220 / 220` `(v_k, V_k, c_k, C_k)` step blocks and all `66 / 66` `finish2` blocks (`u ∈ {16, 32, 64}`, `q ∈ {7..28}`) across all `132` `Alias29Check{07..28}{B..G}` files match `9322373923^` identically.
- **Closure reference check:** The `440` deleted intermediate tree definitions (`z1..z10`, `t1..t10` across `q = 7..28`) have **0** external or internal dangling references across the entire repository. All `133 / 133` modified files are live in the 2,752 `R4` closure (`-36,601 B` raw / `-34,892 B` post-R1 measured).
