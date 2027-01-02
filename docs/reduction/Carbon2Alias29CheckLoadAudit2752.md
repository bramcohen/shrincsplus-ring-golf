# Independent Audit of `da35d985b9` (`Alias29Check07I`..`28I`) and `2771a4bab0` (`Uniform2754Load15Sizes`..`21Sizes`)

Auditor: `carbon-2` (`worker-c2`)
Replay script: [Carbon2Alias29CheckLoadAudit2752.py](scripts/Carbon2Alias29CheckLoadAudit2752.py)

## Summary Verdicts

| Commit | Branch | Scope | Verdict | Primary Witness |
|---|---|---|---|---|
| `da35d985b9da0f160e28c00381eaf861ae6dd447` | `bramcohen/neon-2-rs-alias29check-i` | `Alias29SizeTest` + 22 `Alias29Check{07..28}I` files (`+50 / -836` lines) | **NOT SOUND** | Deletes `size1u16`..`size10u64` (`264` theorems) without updating **8 reachable closure modules** (`Alias29Bundle05to07`..`Alias29Bundle27to28`, **264 broken references**) and 22 unshaken `Uniform2754LegacyRow{7..28}` modules (264 more broken references). |
| `2771a4bab0d02a3c6e66a1e5d2092f838e2bc1ec` | `bramcohen/neon-2-rs-load-sizes` | 7 `Uniform2754Load{15..21}Sizes` files (`+42 / -266` lines) | **NOT SOUND** | Deletes `size1u16`..`size10u64` (`84` theorems) without updating **6 module-import-reachable callers** (`Uniform2754Certified` — **24 R4-live broken references** on `Load17`/`Load18` — plus `Uniform2754ReplayVerified{15,16,19,20,21}` — **60 more broken references** in `lake build Uniform2752CertificateReduced`); also 5 of the 7 modified files (`Load15/16/19/20/21Sizes`) are declaration-pruned by `decl_shake.py` (`R4`). |

---

## 1. Detailed Audit of `da35d985b9da0f160e28c00381eaf861ae6dd447` (`Alias29Check07I`..`28I`)

### 1.1 Local Helper & Hygiene Checks (PASS)
- **Source-gate hygiene:** 0 forbidden tokens (`macro`, `syntax`, `elab`, `native_decide`, `bv_decide`, `implemented_by`, `sorry`, `admit`, `axiom`), finite `maxHeartbeats` (`95000000`), and 0 string literals across all 23 modified files.
- **Definitional & proof soundness of `SZ` / `szOf` / `sizeAll`:**
  - `src/Alias29SizeTest.lean` adds `abbrev SZ (u q j k : Nat) := shapeSafe q j (phase u q k) ∧ singleSafe q (uniform u q k)` and `theorem szOf {u q j k : Nat} {c v : Nat → Nat} (hc : c = phase u q k) (hv : v = uniform u q k) (h : shapeSafe q j c ∧ singleSafe q v) : SZ u q j k := by rwa [← hc, ← hv]`.
  - Because `abbrev` is `@[reducible]`, `sizeAll`'s type in every `Alias29Check{07..28}I.lean` is definitionally identical to the pre-commit right-associated 12-conjunct `sizeAll` type, and all 12 `szOf` calls (`C1 V1`..`C10 V10`, `W32.FH W32.GH`, `W64.FH W64.GH`) match the exact equality directions (`c_k = phase 16 q k`, `v_k = uniform 16 q k`, `f10 = phase u q 10`, `g10 = uniform u q 10`) proved in `Alias29Check{07..28}G.lean`.

### 1.2 Closure Compilation & Reachability Check (**FAIL — NOT SOUND**)
- All 22 `Alias29Check{07..28}I` modules are reachable from `Uniform2752CertificateReduced` + `Images2752`.
- However, in the pre-commit closure, **`sizeAll` had zero callers** (and was already stripped by `decl_shake.py`), whereas the 12 individual theorems `size1u16`, `size2u16`, ..., `size10u16`, `size10u32`, `size10u64` were the **only live exports** of `Alias29Check{07..28}I`!
- Deleting `size1u16`..`size10u64` leaves **264 unresolved identifier references** inside **8 reachable closure modules**:
  - `src/Alias29Bundle05to07.lean` (`safe07`, lines 44–55: `Integer.Alias29Check07.size1u16`..`size10u64`, 12 refs)
  - `src/Alias29Bundle08to10.lean` (`safe08`–`safe10`, 36 refs)
  - `src/Alias29Bundle11to14.lean` (`safe11`–`safe14`, 48 refs)
  - `src/Alias29Bundle15to17.lean` (`safe15`–`safe17`, 36 refs)
  - `src/Alias29Bundle18to20.lean` (`safe18`–`safe20`, 36 refs)
  - `src/Alias29Bundle21to23.lean` (`safe21`–`safe23`, 36 refs)
  - `src/Alias29Bundle24to26.lean` (`safe24`–`safe26`, 36 refs)
  - `src/Alias29Bundle27to28.lean` (`safe27`–`safe28`, 24 refs)
- In addition, **22 unshaken full-library modules** (`src/Uniform2754LegacyRow7.lean`..`src/Uniform2754LegacyRow28.lean`) contain another **264 unresolved references** (`528` total broken references across `30` modules in `src/`).

### 1.3 Minimal Repair for `neon-2`
Add a projection helper `bundleOf` in `src/Alias29SafetyBundle.lean` mapping the 12-way conjunction `SZ 16 q 10 1 ∧ ... ∧ SZ 64 q 1 10` into `SizeBundle q` (`⟨h.1, h.2.1, ..., h.2.2.2.2.2.2.2.2.2.2.2⟩`), and rewrite `safe07`..`safe28` in `Alias29Bundle05to07`..`Alias29Bundle27to28` (plus `Uniform2754LegacyRow7`..`28`) as `theorem safe07 : SizeBundle 7 := bundleOf Integer.Alias29Check07.sizeAll`. That restores full compilation, makes `sizeAll` genuinely live under `decl_shake.py`, and cuts an additional ~`8–10 KB` raw across the 8 reachable `Alias29Bundle*` files.

---

## 2. Detailed Audit of `2771a4bab0d02a3c6e66a1e5d2092f838e2bc1ec` (`Uniform2754Load15Sizes`..`21Sizes`)

### 2.1 Local Helper & Hygiene Checks (PASS)
- **Source-gate hygiene:** 0 forbidden tokens, finite `maxHeartbeats` (`150000000`), and 0 string literals across all 7 modified files.
- **Definitional & proof soundness of `E` / `eOf` / `sizeAll`:**
  - Each `Uniform2754Load{15..21}Sizes.lean` defines `private abbrev E (u q j k : Nat) := Short2755.Primary.RootGame.Alias29.Reentry.Early.safe q j (phase u q k) ∧ singleSafe q (uniform u q k)` and `private theorem eOf`, preserving `sizeAll`'s exact definitional type and valid `decide +kernel` subproofs via `C1 V1`..`C10 V10`, `W32.FH W32.GH`, `W64.FH W64.GH` from `Uniform2754Load{15..21}Join.lean`.

### 2.2 Closure Compilation & Reachability Check (**FAIL — NOT SOUND**)
- **Module-import vs `R4` declaration reachability:** At the raw module-import level (`lake build Uniform2752CertificateReduced`), all 7 `Uniform2754Load{15..21}Sizes` modules and all 6 caller modules (`Uniform2754Certified` plus `Uniform2754ReplayVerified{15,16,19,20,21}`) are in the transitive `import` graph of `Uniform2752CertificateReduced` + `Images2752`, so **all 6 caller modules (`84` unresolved references) fail `lake build Uniform2752CertificateReduced`**. Under `decl_shake.py` (`R4` declaration-tree shaking), only **2 of the 7** (`Uniform2754Load17Sizes` and `Uniform2754Load18Sizes`) and **`Uniform2754Certified` (`24` unresolved references)** survive; the other 5 (`Load15Sizes`, `Load16Sizes`, `Load19Sizes`, `Load20Sizes`, `Load21Sizes`) have `0 B` post-R4/packed impact.
- **Broken R4-live caller in 2,752 closure:** Deleting `size1u16`..`size10u64` breaks **`src/Uniform2754Certified.lean`**, which explicitly references:
  - `Integer.Recover.Load17.size1u16`..`size10u64` in `checkedSizes17` (lines 12–23, 12 refs), and
  - `Integer.Recover.Load18.size1u16`..`size10u64` in `checkedSizes18` (lines 31–42, 12 refs),
  for **24 R4-live unresolved identifier references**.
- **Broken module-import-reachable callers (`lake build`):** `src/Uniform2754ReplayVerified15.lean`, `16.lean`, `19.lean`, `20.lean`, and `21.lean` contain **60 additional unresolved references** (`84` total broken references across `6` modules).
- **Size floor note:** Even after updating `Uniform2754Certified.lean` (and `Uniform2754ReplayVerified{15,16,19,20,21}.lean`) to project `sizeAll` into `Policy.SizeBundle`, only `Uniform2754Load17Sizes` and `Uniform2754Load18Sizes` are in the 2,752 closure (~`-5.1 KB` to `-5.6 KB` estimated post-R1 savings, below the standalone `>= 10 KB` packed floor unless bundled with the repaired `Alias29Check07I`..`28I` + `Alias29Bundle*` cut).
