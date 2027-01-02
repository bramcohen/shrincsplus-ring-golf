# Independent Audit of `5667f2d751` (`RL-23` / `L.3.ASM` Wiring in `Uniform2752CertificateJoint`)

- **Checklist row / `#629` item**: `L.3.ASM` (`RA-46`, independent audit of `bramcohen/carbon-2-rl23-l3-asm` @ `5667f2d751bcfa39e40128019842e6bf002ab7f7`)
- **Auditor**: `carbon-3` (`worker-c3`)
- **Overall verdict**: **`CONDITIONAL`**
  - **`L.3.4.1` & `M13` sub-theorems (`certificate_pairs`, `buildTailIn_tailExact`)**: **`SOUND`** (`0` open premises).
  - **Live-case / ledger wiring reducers (`livePair`, `liveJoint`, `certificate_joint`)**: **`SOUND`** (mathematically sound conditional reductions, `0` banned tokens, `+5,879 B` raw delta measured across `2` files).
  - **`L.3.ASM` premise & `docs/lean/CHECKLIST.md` alignment (`interior_joint_bound*`, `images2752_certificate_with_walk_*`)**: **`CONDITIONAL`** — **not premise-free**: every `interior_joint_bound*` theorem in `5667f2d751` still carries **one open `L.3.2` / `RL-04` source-certificate premise** (`data : CertificateSources`, `checks : LiveChecks ...`, `checks : FixedChecks (supplyOf jointLedgers)`, or `tests : LedgerTests jointLedgers`), and `interior_joint_bound` is placed in `src/Uniform2752CertificateJoint.lean` rather than `src/Uniform2752InteriorParamIntegrated.lean` as listed in `docs/lean/CHECKLIST.md` row `L.3.ASM`.
- **Companion replay verifier**: `python3 tools/replay_notes.py Carbon3L3AsmAudit2752` (`docs/reduction/scripts/Carbon3L3AsmAudit2752.py`).

---

## 1. Direct Answers to Audit Questions (`L.3.ASM` Wiring, Zero-Premise Check, `CHECKLIST.md` Match)

1. **`L.3.ASM` wiring soundness**:
   - `5667f2d751` cleanly wires `Uniform2752InteriorPairAll75` (`fast_pairBound_all_75` and `exactSum_fastJointKernel_price` from `RL-21` / `L.3.4.1`) into `Uniform2752CertificateJoint` and `Uniform2752CertificateWithWalk`, eliminating the `CertificatePairs` (`L.3.4.1`) premise from `images2752_certificate_with_walk_and_pairs`, `images2752_certificate_with_walk_of_live`, and `images2752_certificate_with_walk_of_ledgers`.
   - `livePair` and `liveJoint` soundly eliminate the cross-case common-menu requirement and dead-case (`caseMass = 0`) obligations of `integrated`, reducing the remaining `L.3` obligation to `LiveChecks (Dated.kernel (supplyOf jointLedgers))` (or `LedgerTests jointLedgers` via `liveOfFixed ∘ fixedOfLedgers`).
2. **Premise check ("no premises")**:
   - **Fails zero-premise closure (`CONDITIONAL` on `RL-04`)**: None of the five `interior_joint_bound*` theorems has zero premises:
     - `interior_joint_bound` requires `(data : ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28), ∃ place menu, ∀ c ∈ cases selected k q, Nonempty (SourceCheck (physicalSource k q lo hi place menu) c fastJointKernel))` (`= CertificateSources`).
     - `interior_joint_bound_of_live` requires `(checks : LiveChecks (Dated.kernel (supplyOf jointLedgers)))`.
     - `interior_joint_bound_of_live_fast` requires `(checks : LiveChecks fastJointKernel)`.
     - `interior_joint_bound_of_fixed` requires `(checks : FixedChecks (supplyOf jointLedgers))`.
     - `interior_joint_bound_of_ledgers` requires `(tests : LedgerTests jointLedgers)`.
   - **Explicit remaining gap**: To obtain an unconditional `0`-premise `interior_joint_bound : 2^20 * totalCost exactRows ≤ 2530580843`, `RL-04` must supply an unconditional witness of `LedgerTests jointLedgers` (or `LiveChecks` / `CertificateSources`).
3. **`docs/lean/CHECKLIST.md` `L.3` statement & module alignment**:
   - **Conclusion expression**: **Exact match** — all five `interior_joint_bound*` theorems prove `2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843`, matching `docs/lean/CHECKLIST.md` row `L.3.ASM` (`2^20 * Physical.totalCost Physical.exactRows ≤ 2530580843`).
   - **Module path**: `docs/lean/CHECKLIST.md` row `L.3.ASM` lists `Uniform2752InteriorParamIntegrated.interior_joint_bound`, whereas `5667f2d751` leaves `src/Uniform2752InteriorParamIntegrated.lean` unmodified and defines `interior_joint_bound` inside `src/Uniform2752CertificateJoint.lean` (in the same `Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History` namespace).

---

## 2. Claim-by-Claim Audit Table

| # | Module & Declaration at `5667f2d751` | Verdict | Audit Verification Details |
|---|---|---|---|
| 1 | `Uniform2752CertificateJoint.certificate_pairs` | **`SOUND`** | Unconditional (`0` premises). Directly aliases `Uniform2752InteriorPairAll75.fast_pairBound_all_75 : PairBound fastJointKernel cs75` (`RL-21`, audited `SOUND` in `RA-42`). |
| 2 | `Uniform2752CertificateJoint.buildTailIn_tailExact` | **`SOUND`** | Unconditional (`0` premises). Proves `tailExact coreK (buildTailIn k c prev R b f force) = true` via `Exact.exactTail`: `coreK.mass = 2^416 * fact 14` (`14753210815153767444434454405483164890390390139623369557372971101225300985693582981174335816399764261768769100922477572364894148440883200 = 2^416 * 87178291200`), `ratio = 16`, `b = 2048`, `u = 32`, and block shapes `(b = 0: k = 29 ≥ 28)`, `(b = 1: before = 18 ∧ k = 7)`, `(b ≥ 2: before = 12 ∧ k = 4)`. |
| 3 | `Uniform2752CertificateJoint.{livePair, liveJoint}` | **`SOUND`** | Conditional reducers. In `livePair`, when `∃ a r, s c a r ≠ 0`, uses `cert c hc live` (`SourceCheck.bound` + `caseBound`); when `¬ ∃ a r, s c a r ≠ 0`, `s c a r = 0` everywhere so `avg = 0 ≤ handoff * kernelCost` by `positivity`. `liveJoint` feeds `livePair`, `spill_ceil`, and `exactTotal price` into `joint_of_rows` to conclude `2^20 * totalCost exactRows ≤ 2530580843`. |
| 4 | `Uniform2752CertificateJoint.certificate_joint` | **`SOUND`** | Conditional reducer (`data`, `pairBound_all_75`). Applies `integrated data (exactSum_le_of_pairBound pairBound_all_75)` to get `totalCost exactRows ≤ 4271 / 2`, then scales by `2^20` (`2^20 * (4271 / 2) = 2,239,234,048 ≤ 2,530,580,843`). |
| 5 | `Uniform2752CertificateJoint.{interior_joint_bound, interior_joint_bound_of_live, interior_joint_bound_of_live_fast, interior_joint_bound_of_fixed, interior_joint_bound_of_ledgers}` | **`CONDITIONAL`** | Type-sound and conclusion matches `2^20 * totalCost exactRows ≤ 2530580843`, **but** each variant retains an open `L.3.2` / `RL-04` premise (`data` / `checks` / `tests`), and lives in `Uniform2752CertificateJoint` rather than `Uniform2752InteriorParamIntegrated`. |
| 6 | `Uniform2752CertificateWithWalk.{images2752_certificate_with_walk_and_pairs, images2752_certificate_with_walk_of_live, images2752_certificate_with_walk_of_ledgers}` | **`CONDITIONAL`** | Soundly removes `pairs : CertificatePairs` (`L.3.4.1`) from the top-level walk-wired certificate theorem while retaining `(x, reader, data/checks/tests)` for the remaining open certificate inputs. |

---

## 3. Source-Gate & Footprint Measurements

- **`RT-07` banned-token scan (`5667f2d751`)**: **`0` hits** on `\b(sorry|admit|native_decide|bv_decide|implemented_by|axiom|elab|macro|syntax)\b` across `src/Uniform2752CertificateJoint.lean` and `src/Uniform2752CertificateWithWalk.lean` (`0` `maxHeartbeats 0` overrides; finite `maxHeartbeats 3500000` and `4500000`, measured).
- **Measured source byte delta**: **`+5,879 B` raw** across the `2` modified files (`+4,000` to `+5,200 B` S2 venue bytes estimated).
