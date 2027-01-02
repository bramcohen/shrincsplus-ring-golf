# Independent Audit of `7b762d4688` (`RL-22` / `R.13.3` Row-7 Suffix Bill) & Comparison with `f6d3747381`

- **Checklist row / `#629` item**: `R.13.3` (`RA-43`, independent audit of `bramcohen/neon-1-rl22-suffix-bill` @ `7b762d4688e88ad8d8a003464035cbdb61e089d9`, plus direct comparison against `bramcohen/carbon-3-rl22-suffix-bill` @ `f6d3747381003bd7cda0908fa7d219a7aa93a53c`)
- **Auditor**: `carbon-3` (`worker-c3`)
- **Overall verdict**:
  - **Proved lemmas (`liveKind_ticks_eq_one`, `liveKind_fee_le_floorQ`, `rowFee_r6Row_le_card_floorQ`, `row7_proposed_ticks_le_one`, `row7_proposed_fee_eq`, `row7_proposed_free_eq`, `row7_covers`, `usable_tag_of_fresh_some`, `η_off_of_usable`)**: **`SOUND`** (`0` banned source-gate tokens, `29,759 B` raw measured on `src/ReaderRow7Suffix2752.lean`, finite `maxHeartbeats 3200000`).
  - **Top-level `R.13.3` wrapper (`remainingReaderHypotheses_of_row7_winner` covering `h_usable_tag`, `h_η_off`, `h_suffix_fee`, `h_suffix_hit`)**: **`CONDITIONAL`** (`SOUND` as a conditional reduction; leaves **four non-desk open premises** on the downstream caller: `h_fresh_some`, `h_η_usable`, `h_step_count`, `h_vis_mark`, in addition to the uniform row-7 desk parameters `L`, `hbid`, `hcap`).
- **Companion replay verifier**: `python3 tools/replay_notes.py Carbon3Row7SuffixAudit2752` (`docs/reduction/scripts/Carbon3Row7SuffixAudit2752.py`).

---

## 1. Direct Comparison: `neon-1` (`7b762d4688`) vs `carbon-3` (`f6d3747381`)

| Dimension | `neon-1` (`7b762d4688`: `src/ReaderRow7Suffix2752.lean`) | `carbon-3` (`f6d3747381`: `Carbon3SuffixBillRepair2752.md`) | Which is further along? |
|---|---|---|---|
| **Lean transcription** | **Written in Lean** (`539` lines, `29,759 B` raw on `bundle-0101e`, imports `ReaderInstalledSuffixBill2752`, `0` banned tokens). | Paper design + executable replay script (`Carbon3SuffixBillRepair2752.py`), ready for Lean transcription. | **`neon-1` (`7b762d4688`)** is further along in Lean code. |
| **Field 1: `h_usable_tag` (`D8`)** | **Conditional** on open premise `h_fresh_some : ∀ e, V.fresh' e = true → (V.tagRow_fresh e).isSome = true` (`usable_tag_of_fresh_some`). | **Unconditional (`0` premises)**: proves `h_fresh_some` from existing `S.freshRowCount` (`ev_const` + `tag_total`), `countDead` + `matchedPerm2752_spec`, and `Finset.eq_of_subset_of_card_le` with `S.hdead`. | **`carbon-3` (`f6d3747381`)** closes `h_fresh_some` completely. |
| **Field 2: `h_η_off` (`D1a`)** | **Conditional** on `h_fresh_some` AND open premise `h_η_usable : ∀ ω a' s', ¬ V.B.usable ω → ¬ η_ev ω a' s'` (`η_off_of_usable`). | **Unconditional (`0` premises)**: clamps `η := usableEta S.B.usable η_ev` (`S.B.usable ω ∧ η_ev ω a' s'`) internally; `usableEta` equals `η_ev` on `{ω // S.B.usable ω}` by `propext`, leaving `h_machine` unchanged. | **`carbon-3` (`f6d3747381`)** eliminates `h_η_usable` completely. |
| **Field 3: `h_suffix_fee` (`D1b`)** | Proves `rowFee ≤ |r6ActiveSet| * floorQ` and `|row7FeeSet| * floorQ ≤ s.rateSum`, leaving **`h_step_count : |r6ActiveSet| ≤ |row7FeeSet|`** open. | Also proves **unconditionally** that every non-`none` `r6Kind` arm (`First`, `Star`, `HitMid`, `DeepEvent`, `HitDQ`, `HitUp` via `actualUpper` + `Physical.upper_low`) is unframed & uncached on the installed trace (`r6ActiveSet ⊆ installedChargedAsks`), and bridges installed -> posterior cache misses via `PhysicalTag.at_suffix` + `ReaderService.cache_short`. | **`carbon-3` (`f6d3747381`)** reduces `h_step_count` further on the installed side; `neon-1` already has `row7_covers` in Lean. |
| **Field 4: `h_suffix_hit` (`D1c`)** | Proves `row7_covers` (`hmark → s.marked g u` via `PhysicalTag.covers`, `usesAt ≤ 1` -> `Fin.elim0` for `link`/`saved`/`once`, and `hcap`), leaving **`h_vis_mark`** open for `R.12.ASM` / `R.13.ASM`. | Identical mathematical reduction (`posterior_marked_of_visibleTarget` leaving `h_vis_mark` / `h_target` for the concrete desk `L`). | **Tied mathematically; `neon-1` (`7b762d4688`)** has it written in Lean. |

**Recommendation**: Keep **`neon-1`'s `7b762d4688` (`src/ReaderRow7Suffix2752.lean`)** on `bundle-0101e` as the Lean base module, and add `carbon-3`'s unconditional `fresh_some_of_spec` (`0` premises), `usableEta` clamping (`0` premises), and `r6ActiveSet_subset_installedFeeSet` (`0` premises) as small companion lemmas when `RL-33` (`R.13.ASM`) discharges `remainingReaderHypotheses_of_row7_winner`.

---

## 2. Claim-by-Claim Audit of `7b762d4688` (`src/ReaderRow7Suffix2752.lean`)

| # | Declaration(s) in `src/ReaderRow7Suffix2752.lean` | Field(s) | Verdict | Audit Verification Details |
|---|---|---|---|---|
| 1 | `liveKind_ticks_eq_one`, `liveKind_fee_le_floorQ`, `row{0,6,7,11}_{fee,ticks}_eq_*`, `rowFee_r6Row_le_card_floorQ` | `h_suffix_fee` (LHS upper bound) | **`SOUND`** | Unconditional. `cases k <;> decide +kernel` verifies `(actionTable2752 k.row).k = 1` across all `LiveKind` constructors; `(actionTable2752_valid k.row).2.1` yields `fee ≤ 1 * floorQ = floorQ`. When `r6Kind = none`, `r6Row = 0` with `fee = 0`, giving `rowFee (r6Row B GD ω) (Q - 6) ≤ |r6ActiveSet B GD ω| * floorQ`. |
| 2 | `row7_proposed_ticks_le_one`, `row7_proposed_fee_eq`, `row7_proposed_free_eq` | `h_suffix_fee`, `h_suffix_hit` (stepwise desk algebra) | **`SOUND`** | Unconditional given `hbid : ∀ es r, desk.bid es r = ⟨7, true, (· ∈ L es r)⟩`. Verified against `Uniform2752ReaderService.{proposed, seedBid, Desk.quote}` across all `Snapshot` constructors (`none` -> row `11`, `k = 0, fee = 0`; `.done`/`.sign` -> row `0`, `k = 1, fee = 0`; `.ask` framed or cached -> row `0`, `k = 1, fee = 0`; `.ask` unframed padding or uncached `Form` -> row `6`, `k = 1, fee = floorQ`; `.ask` unframed non-padding uncached `¬ Form` -> row `7`, `k = 1, fee = floorQ`, target `(· ∈ L ((Panel.strip es).map unpackEntry) r)`). |
| 3 | `row7_covers` | `h_suffix_fee`, `h_suffix_hit` (`PhysicalTag.covers` specialization) | **`SOUND`** | Verified against `Uniform2752ReaderCoverage.PhysicalTag.covers` and `Uniform2752ReaderInputs2752.TagLeafProjection.{desk, leaf, panels}`. Because `row7_proposed_ticks_le_one` gives `p.usesAt pg a g u c n ≤ 1` (`usesAt - 1 = 0`), `Fin.elim0` discharges `link`, `saved`, and `once` with zero multi-tick bookkeeping. `panels_cls D T proj.leaf b` supplies `p.cls = fun _ => seedBid (proj.desk b).quote` definitionally. `hcap` bounds `|univ.filter bd.target| = |L b key.1 key.2| ≤ 2^256 * physicalCap 7`. |
| 4 | `usable_tag_of_fresh_some` | `h_usable_tag` | **`CONDITIONAL`** (`SOUND` under `h_fresh_some`) | Assuming `h_fresh_some : ∀ e, S.fresh' e = true → (S.tagRow_fresh e).isSome = true`, rewrites `hu : S.B.usable i.1` via `matchedPerm2752_spec.2` and `oldEligible` to `S.fresh' (matchedPerm2752 ... (gridRow ... i.1)) = true`, contradicting `gridTag ... i = none`. **Open gap**: `h_fresh_some` is left as a hypothesis instead of discharged from `S.freshRowCount` + `countDead` + `S.hdead`. |
| 5 | `η_off_of_usable` | `h_η_off` | **`CONDITIONAL`** (`SOUND` under `h_fresh_some`, `h_η_usable`) | Composes `usable_tag_of_fresh_some` with `h_η_usable : ∀ ω a' s', ¬ S.B.usable ω → ¬ η_ev ω a' s'`. **Open gap**: both `h_fresh_some` and `h_η_usable` remain hypotheses (eliminable via `fresh_some_of_spec` + `usableEta`). |
| 6 | `remainingReaderHypotheses_of_row7_winner` | All 4 `R.13.3` fields (`h_usable_tag`, `h_η_off`, `h_suffix_fee`, `h_suffix_hit`) | **`CONDITIONAL`** (`SOUND` reduction) | Verified 1-to-1 binder alignment against `ReaderInstalledSuffixBill2752.remainingReaderHypotheses_of_winner` (`4 ≤ Q - 2` follows from `low : 380724 ≤ Q`). **Explicit remaining open hypotheses for `R.12.ASM` / `R.13.ASM`**: uniform row-7 desk `(L, hbid, hcap)` plus `h_fresh_some`, `h_η_usable`, `h_step_count` (`|r6ActiveSet| ≤ |row7FeeSet|`), and `h_vis_mark`. |

---

## 3. Source-Gate & Footprint Measurements

- **`RT-07` banned-token scan (`src/ReaderRow7Suffix2752.lean` at `7b762d4688`)**: **`0` hits** on `\b(sorry|admit|native_decide|bv_decide|implemented_by|axiom|elab|macro|syntax)\b` (measured).
- **Heartbeat hygiene**: Uses finite `set_option maxHeartbeats 3200000` (`0` `maxHeartbeats 0` sites; measured).
- **Measured source size**: `src/ReaderRow7Suffix2752.lean` adds **`29,759 B` raw** (`539` lines; `~6–8 KB` compressed estimate). Commit `7b762d4688` properly aligned the `open` namespaces with `ReaderInstalledSuffixBill2752.lean`; pending Linux VM module probe `ReaderRow7Suffix2752`.
