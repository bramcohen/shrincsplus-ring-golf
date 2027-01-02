# Independent Math, Codec, and Scanner Audit: `RA-53` (2nd) and `RA-64` (1st)

This note records `carbon-3`'s (`worker-c3`'s) second independent audit of **`RA-53`** (`91cd900c12`) and first independent audit of **`RA-64`** (11 commits: `eebe6c0342`, `38e26835f2`, `d4bde4c223`, `4abd56eb6b`, `9322373923`, `a91fb1afec`, `19d63ecd58`, `9d6247b13d`, `20ce27a309`, `ccd9429e26`, and `015d75d0fd`), covering `778` modified Lean files in total.

All codec bijections and representative decodes are verified by `docs/reduction/scripts/Carbon3Ra53Ra64MathAudit2752.py`.

---

## 1. Per-Commit Verdict Table

| Item | Commit | Scope (`src/` Lean files) | `leanscan` / `FORBID` / String `'-'` / Untyped `theorem` | Verdict | Finding / Action Required |
|---|---|---:|---|---|---|
| **`RA-53`** (2nd) | `91cd900c12` | `18` (`Uniform2752S1bEvalGen2752` + `17` `Uniform2752S1bLoad{29..45}Data`) | `0` flags / `0` `FORBID` / `0` strings / `0` untyped `theorem` | **`SOUND`** | All `1,125` base-9 `packedChoices`, `capsQ`, `thresholds`, and `11/11` exported decls per load match `91cd900c12~1`; all witness outputs (`slotSplits`, `fronts`, `cellDataOf`, `earlyOf`, `middleOf`) remain kernel-checked by the untouched `by decide +kernel` theorems (`front_ok`, `sel_ok`, `trans_ok`, `concrete_and_dispatch_ok`) in `Uniform2752S1bLoad{29..45}.lean`. |
| **`RA-64.1`** | `eebe6c0342` | `223` (`Uniform2754PairedLowWidthRun*` + `PairedLow{RaisedPrice,Trim,TrimEq}`) | `0` / `0` / `0` / `0` | **`SOUND`** | `mkReplay`, `ok_of`, `ok_of_wide`, `initOK`, `nextOK`, `initOKS`, `nextOKS` preserve all `237` public theorems (`ReplayBound q` / stage outputs) with `decide +kernel` slice/wide checks intact. |
| **`RA-64.2`** | `38e26835f2` | `54` (`Alias29SizeTest`, `Alias29SafetyBundle`, `22` `Alias29Check07I..28I`, `30` `Bundle*/LegacyRow*`) | `0` / `0` / `0` / `0` | **`NOT SOUND`** | **Compile-breaking tactic bug in `src/Alias29SizeTest.lean:19-22` (still unpatched on `bundle-0101e` @ `1aac672a7d`)**: `theorem szOf ... : SZ u q j k := by rwa [← hc, ← hv]` fails in Lean 4.33.1 because `rw`/`rwa` searches the un-unfolded `abbrev` head `SZ u q j k` and misses `phase u q k`. **Fix**: replace `rwa [← hc, ← hv]` with `subst c v; exact h` (`53/54` remaining files and `Alias29SafetyBundle.bundleOf` are sound). |
| **`RA-64.3`** | `d4bde4c223` | `53` (`Alias29Rv.S` + `52` `Alias29*` symbolic-IR files) | `0` / `0` / `0` / `0` | **`SOUND`** | All `14` `Alias29Rv.S` `abbrev`s (`zC`, `zR`, `zM`, `zZ`, `zV`, `zA`, `zS`, `zU`, `zL`, `zG`, `zN`, `zO`, `zX`, `zT`) are definitionally transparent; all `417` `: Result :=` annotations across the `52` `Alias29.*` modules have `open ShrincsGolfCandidate.M167_2832.Machine.Rv` in scope and **zero** parent-namespace collisions with `Alias29.U2752.Keygen.Result` or `Alias29.Images.Ring.Exit.Lookup.Result`; all `1,251` theorem headers are byte-identical. |
| **`RA-64.4`** | `4abd56eb6b` | `263` (`Uniform2754PairedHighQ*` + `Bundle*` + `4` `Duo/Mass` helpers) | `0` / `0` / `0` / `0` | **`CONDITIONAL`** | Mathematically **sound** and Rule-#5 compliant (`0` new `eval%`; only `Uniform2754PairedHighMass.lean` retains its pre-existing `eval%`; pure proof-term factoring via `qk2_of`/`twoBoundQK`, `qk3_of`/`qkc3_of`/`qw3_of`/`qw2_of`/`toC`/`stageBoundQKC`; all `294` public theorems preserved). Per Rule #5 (`PairedHigh*` memory gate), bundle retention is **conditional on `RT-17` Linux VM peak-RSS `< 11 GiB` verification**. |
| **`RA-64.5`** | `9322373923` | `133` (`Alias29CheckFast` + `132` `Alias29Check07..28{B..G}`) | `0` / `0` / `0` / `0` | **`SOUND`** | `mkV`, `mkC`, `cv`, `cc`, and `finish2` preserve `decide +kernel` defaults (`checkBroadFast`, `checkStageFast`, `finishTwoStagesFast`) and all `756` public theorems (`0` removed); `finish2` rewrites on explicit syntactic `finishAt u q 0 = a ∧ finishAt u q 16 = b` (not behind an `abbrev`). |
| **`RA-64.6`** | `a91fb1afec` | `9` (`Uniform2754LateWeightedTreeCodec` + `8` `LateWeighted{Costs,Moments}{0,1,2,8}`) | `0` / `0` / `0` (`0` hyphens in `187` strings) / `0` | **`SOUND`** | Hyphen-free Base-90 `decTree` strings (`187` trees across `8` files) are 100% unchanged; `fk` (`(Bool.and_eq_true _ _).mpr ⟨hl, hr⟩`) and `lf` (`:= by decide +kernel`) preserve all `24` public `costs*`/`moments*` and `*_ok` declarations. |
| **`RA-64.7`** | `19d63ecd58` | `14` (`7` `Uniform2754Load{15..21}Sizes`, `Uniform2754PolicyCore`, `6` `ReplayVerified/Certified`) | `0` / `0` / `0` / `0` | **`NOT SOUND`** | **Compile-breaking tactic bug across all `7` `src/Uniform2754Load{15..21}Sizes.lean` files (lines 14-16, merged into `bundle-0101e` at `da9f374f49` and STILL UNPATCHED at `1aac672a7d`!)**: each file defines `private abbrev SZ (u j k : Nat) := ...` and `private theorem szOf ... : SZ u j k := by rwa [← hc, ← hv]`, failing in Lean 4.33.1 with the exact same un-unfolded `SZ` rewrite failure as `Alias29SizeTest.szOf`. **Fix**: replace `by rwa [← hc, ← hv]` with `by subst c v; exact h` in all `7` files (`Uniform2754PolicyCore.bundleOf` and the `6` caller files are sound). |
| **`RA-64.8`** | `9d6247b13d` | `1` (`Uniform2754ChainCompactWindowBank`) | `0` / `0` / `0` (`0` hyphens in `8` strings) / `0` | **`SOUND`** | Independent Python decode of all `8` hyphen-free Base-90 zigzag-varint rows (`1,684` `(x, v)` pairs across `guard0..3` and `joint0..3` / `guard0..8`) matches `9d6247b13d~1` **100% bit-for-bit**, with all `29` Vandermonde moments $\sum_r v_r x_r^z \ge 0$ ($z = 0..28$) and `decide +kernel` `check` theorems unchanged. |
| **`RA-64.9`** | `20ce27a309` | `8` (`RS-78`: `4` `ChainRadiusProofJointCard22x{0..3}Proof` + `4` `Late22x{2,3}{Big,Small}Proof`) | `0` / `0` / `0` / `0` | **`SOUND`** | All `180` public theorems (`price*`, `valid*`) preserved; in `Card22x{0..3}Proof`, `pad b r (n + 1)` reduces definitionally to `pad b r 1` via `(n + 1 == 0) = false`, so `mkP`'s `h0 := fun _ _ => rfl` and `h1 := fun _ _ _ => rfl` hold definitionally for symbolic `L, B, b, r, n`, while `eq` retains `cases b <;> cases r <;> fin_cases n <;> apply ticketEq <;> decide +kernel`. |
| **`RA-64.10`** | `ccd9429e26` | `1` (`Alias29Sections.lean`) | `0` / `0` / `0` / `0` | **`SOUND`** | All `119` `CodeAt` public theorem statements and offsets (`36` `kg`, `56` `sg`, `27` `vf`) match `ccd9429e26~1` 100%, with tactic autoParams (`:= by rfl`, `:= by decide`, `:= by decide +kernel`) safe under R1 packing. |
| **`RA-64.11`** | `015d75d0fd` | `1` (`Uniform2754RimArithmeticEndSide.lean`) | `0` / `0` / `0` / `0` | **`SOUND`** | All `128` `cached<N>` entries decode via 12-bit MSB-first `decP n` to the exact `4 × 3` `Bool` patterns and `6`-tuples `RankTwo` of `015d75d0fd~1` (`h := by decide +kernel` retained in `mk`), and `def cache (n : ℕ) : CheckedTwo` is byte-for-byte identical. |

---

## 2. Exact Root Cause and Repair for the 8 Broken `szOf` Files on `bundle-0101e` (`1aac672a7d`)

Both `38e26835f2` (`src/Alias29SizeTest.lean`) and `19d63ecd58` (`src/Uniform2754Load{15..21}Sizes.lean`) introduced:

```lean
abbrev SZ (...) := <safeProp> (phase u q k) ∧ singleSafe q (uniform u q k)
theorem szOf {...} {c v : Nat → Nat} (hc : c = phase u q k) (hv : v = uniform u q k)
    (h : <safeProp> c ∧ singleSafe q v := by decide +kernel) : SZ ... := by
  rwa [← hc, ← hv]
```

In Lean 4.33.1, `rw` (`evalRewriteSeq`) pattern-matches `phase u q k` syntactically against the target expression **`SZ ...`** *without* delta-unfolding reducible `abbrev` heads first. Because `SZ u q j k` (resp. `SZ u j k`) contains only the atomic arguments `u, (q,) j, k` and not the subterm `phase u q k`, `rw [← hc]` aborts immediately with:

> `tactic 'rewrite' failed, did not find instance of the pattern in the target expression: phase u ... k`

**Required 8-file repair on `bundle-0101e` (`1aac672a7d`)** (`0` byte change or `-2` bytes per file, preserving `:= by decide +kernel` and every downstream `sizeAll` / `bundleOf` proof):
- Replace `rwa [← hc, ← hv]` with `subst c v; exact h` in:
  1. `src/Alias29SizeTest.lean` (`38e26835f2`; fixed on `g6m42/cert-asm` `eb732e0af4`, not yet on `bundle-0101e`)
  2. `src/Uniform2754Load15Sizes.lean` (`19d63ecd58`; currently unpatched everywhere)
  3. `src/Uniform2754Load16Sizes.lean` (`19d63ecd58`; currently unpatched everywhere)
  4. `src/Uniform2754Load17Sizes.lean` (`19d63ecd58`; currently unpatched everywhere)
  5. `src/Uniform2754Load18Sizes.lean` (`19d63ecd58`; currently unpatched everywhere)
  6. `src/Uniform2754Load19Sizes.lean` (`19d63ecd58`; currently unpatched everywhere)
  7. `src/Uniform2754Load20Sizes.lean` (`19d63ecd58`; currently unpatched everywhere)
  8. `src/Uniform2754Load21Sizes.lean` (`19d63ecd58`; currently unpatched everywhere)
