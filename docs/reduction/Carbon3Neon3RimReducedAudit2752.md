# Second Independent Audit of `neon-3` `RimArithmeticReduced` Compactions (`b4c6422803` and `fed2f94b24`)

## Verdict

- **`b4c64228034b2b34e8acd575b237561b50c19b64`** (`src/Uniform2754RimArithmeticReducedPackHelper.lean` + 6 `src/Uniform2754RimArithmeticReducedPacked{0..5}.lean` files): **`SOUND`**.
- **`fed2f94b2405b0a4c0167836594dadd04ede8ba5`** (`src/Uniform2754RimArithmeticReducedPackHelper.lean` + 14 `src/Uniform2754RimArithmeticReduced{Packed0..5,Rank0..3,Bank4..7}.lean` files, extending `b4c6422803` from the same parent `23bac364036feb0ddd7edc2f722462835f25f7e6`): **`SOUND`**.
- **Public Theorem / Cost Impact**: **`0` public statement changes**, **`0 μG`** mean / fee / diagonal cost delta, **`0` forbidden tokens**, **`0` string literals** (hence **`0` `check_submission.py` comment-substring hazards**), **`0` `maxHeartbeats 0`**.
- **Measured Byte Savings**:
  - `b4c6422803` (7 files vs parent `23bac36403`): **`132,420 -> 29,989 B` (`-102,431 B` raw measured)**.
  - `fed2f94b24` (15 files vs parent `23bac36403`): **`259,454 -> 64,302 B` (`-195,152 B` raw measured)** and **`218,322 -> 58,382 B` (`-159,940 B` post-v6 `R3+R1` measured)**.

This note provides the second independent audit of `b4c6422803` and `fed2f94b24` (following `neon-2`'s first audit `RA-63`), verified exhaustively across `100%` of modified files and `1,144/1,144` definitions by `docs/reduction/scripts/Carbon3Neon3RimReducedAudit2752.py`.

---

## 1. Mechanism & Type-Theoretic Soundness

In parent `23bac364036feb0ddd7edc2f722462835f25f7e6`, each of the 14 data modules (`Uniform2754RimArithmeticReducedPacked{0..5}`, `Rank{0..3}`, `Bank{4..7}`) emitted pairs of declarations inside namespace `Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced`:

```lean
def rStripe0731 : Record := ⟨frontPattern 731, 7, eval% rankRows (quickRanks (frontPattern 731)) 7⟩
def bStripe0731 : {r : Record // Good r} := ⟨rStripe0731,sound (quickRanks_eq rStripe0731.p) (by decide +kernel)⟩
```

or, for 212 entries in `Bank{5..7}`, an explicit hex-list `rows` literal:

```lean
def rBank51449 : Record := ⟨frontPattern 1449, 1, [0x7e9, 0xbbb63309a5b92c, 0x216be41fceb81, 0]⟩
def bBank51449 : {r : Record // Good r} := ⟨rBank51449,sound (quickRanks_eq rBank51449.p) (by decide +kernel)⟩
```

`neon-3` introduces `src/Uniform2754RimArithmeticReducedPackHelper.lean` (`545 B`) in the exact same namespace:

```lean
def R (p n : ℕ) : List ℕ := rankRows (quickRanks (frontPattern p)) n

def mkS (p n : ℕ) (rows : List ℕ)
    (h : test (quickRanks (frontPattern p)) ⟨frontPattern p, n, rows⟩ = true := by decide +kernel) :
    {r : Record // Good r} :=
  ⟨⟨frontPattern p, n, rows⟩, sound (quickRanks_eq (frontPattern p)) h⟩
```

and replaces each `(r<Name>, b<Name>)` pair by a single definition:
- `def b<Name> := mkS <p> <n> (eval% R <p> <n>)` (`572/572` entries in `b4c6422803`; `932/1,144` entries in `fed2f94b24`), or
- `def b<Name> := mkS <p> <n> [<exact_hex_list>]` (`212/1,144` entries in `fed2f94b24`).

### Soundness Verification Across All 1,144 Definitions

1. **Exact Public Type & Value Preservation**:
   - Every `bStripe*` and `bBank*` retains the exact subtype `{r : Record // Good r}`.
   - Because `R p n` unfolds definitionally to `rankRows (quickRanks (frontPattern p)) n`, `eval% R p n` evaluates the exact same closed `List ℕ` term during elaboration as `eval% rankRows (quickRanks (frontPattern p)) n` and splices the identical ground `List ℕ` `Expr` into `mkS`.
   - For all 212 explicit hex-list definitions in `Bank{5..7}`, `Carbon3Neon3RimReducedAudit2752.py` parses both parent and compacted list literals via `ast.literal_eval` and verifies exact string and element-by-element integer equality alongside exact `(p, n)` equality.
   - Thus, for every single one of the `1,144` definitions (`572` in `b4c6422803`, `1,144` in `fed2f94b24`), `(b<Name>).val` is definitionally equal to `⟨frontPattern p, n, rows⟩`, matching parent `r<Name>` bit-for-bit.
2. **Kernel Proof Obligation & Auto-Param Unification**:
   - In parent `23bac36403`, `sound (quickRanks_eq r<Name>.p) (by decide +kernel)` inferred `h : test (quickRanks (frontPattern p)) ⟨frontPattern p, n, rows⟩ = true` and discharged it via `by decide +kernel`.
   - In `mkS`, `p`, `n`, and the ground `List ℕ` `rows` are all explicit arguments passed *before* the auto-param `(h : test (quickRanks (frontPattern p)) ⟨frontPattern p, n, rows⟩ = true := by decide +kernel)`. Consequently, when Lean elaborates `mkS p n rows`, the type of `h` contains zero metavariables and is closed ground syntax, so `by decide +kernel` discharges the exact same boolean kernel obligation with identical `maxHeartbeats 12000000` and `maxRecDepth 18000` options preserved in every file.
3. **Zero Dangling References to Removed `rStripe*` / `rBank*` Helpers**:
   - `git grep -E 'r(Stripe|Bank)[0-9]+' fed2f94b24 -- src/` returns **`0` matches** across the entire `src/` tree (`29,986` Lean files). None of the `1,144` intermediate `rStripe*` / `rBank*` definitions were referenced outside their own pair line.
4. **Reachability & `lakefile.toml` Registration**:
   - All 14 data modules are directly imported by `src/Uniform2754RimArithmeticReducedStripeBook.lean` (`Packed0..5`) and `src/Uniform2754RimArithmeticReducedBook.lean` (`Rank0..3`, `Bank4..7`), both reachable from `Uniform2752CertificateReduced`.
   - Note on `lakefile.toml`: `b4c6422803` and `fed2f94b24` themselves only modified `src/` without adding `Uniform2754RimArithmeticReducedPackHelper` to `lakefile.toml`, so any standalone cherry-pick onto a branch with explicit module `globs` must include `Uniform2754RimArithmeticReducedPackHelper`. On `origin/bramcohen/bundle-0101e`, `Uniform2754RimArithmeticReducedPackHelper` is already merged and registered in `lakefile.toml`.

---

## 2. File-by-File Audit Summary

| Commit | Scope | Files | `b*` Defs | `eval% R` Defs | Hex-List Defs | Dangling `r*` Refs | Raw Before (B) | Raw After (B) | Raw Delta (B, measured) | Post-v6 `R3+R1` Delta (B, measured) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `b4c6422803` | `PackHelper` + `Packed0..5` | `7` | `572` | `572` | `0` | `0` (in `Packed0..5`) | `132,420` | `29,989` | **`-102,431`** | — (`fed2f94b24` supersedes) |
| `fed2f94b24` | `PackHelper` + `Packed0..5` + `Rank0..3` + `Bank4..7` | `15` | `1,144` | `932` | `212` | **`0`** (repo-wide) | `259,454` | `64,302` | **`-195,152`** | **`-159,940`** (`218,322 -> 58,382`) |

### Static Submission & Forbidden-Token Gates

Checked across all `7` files in `b4c6422803` and all `15` files in `fed2f94b24`:
- Forbidden keywords (`macro`, `macro_rules`, `syntax`, `elab`, `elab_rules`, `native_decide`, `bv_decide`, `implemented_by`, `sorry`, `admit`, `axiom`): **`0`**.
- Unbounded `set_option maxHeartbeats 0`: **`0`**.
- String literals / `check_submission.py` comment hazards (`--`, `/-`, `-/`): **`0`** (`0` string literals in all 15 files).

---

## 3. Replay Verification

Run:

```bash
python3 tools/replay_notes.py Carbon3Neon3RimReducedAudit2752
```

Expected deterministic output lines (registered in `docs/reduction/replay.toml`):

```text
AUDIT_B4C6422803_OK files=7 defs=572 eval_defs=572 hex_defs=0 raw_before=132420 raw_after=29989 raw_delta=-102431
AUDIT_FED2F94B24_OK files=15 defs=1144 eval_defs=932 hex_defs=212 dangling_r_refs=0 raw_before=259454 raw_after=64302 raw_delta=-195152
```
