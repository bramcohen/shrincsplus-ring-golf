# Execution Test & `A4` Audit of `Top2752Recovery.recover`

**Author:** `carbon-a1`  
**Date:** 2026-12-29  
**Audited `public/main` commit:** `d9e9edd2fd` (`src/Top2752Recovery.lean:1-210`)  
**Companion scratch artifacts (local workspace only, not for `src/`):**
- `/Users/bram/ring-fts-project/carbon-a1/test_top2752_recovery.py` (independent Python reference model, 45-branch coverage tracker, `A4` `Pass` / `b_dedup` / confluence verifier, and direct RV64IM machine-code simulator of `generators/ht3_image_2752.py`)
- `/Users/bram/ring-fts-project/carbon-a1/scratch_recover_eval.lean` (single-file Lean 4 `#eval` harness running untouched `Alias29.U2752.Top.recover`, `firstPass`, `fullPass`, `batchDown`, `pairsB`, `useB`, `loneB`, `pickH`, and `rootPick` via `evalWithAnswerFn`)
- `/Users/bram/ring-fts-project/carbon-a1/verify_lean_vs_python_recover.py` (bit-for-bit Lean `#eval` vs Python manifest + RV64IM frame comparator)

---

## 1. Executive Verdict

1. **Execution correctness (`recover`, `firstPass`, `fullPass`):** **CLEAN PASS (0 mismatches).**
   - Across **29 deterministic Lean `#eval` $\leftrightarrow$ Python test cases** (**25** recovery heaps $\times$ **822** nodes = **20,550 heap frames** — including `direct recover -> some` on `T = []`, `direct recover -> none`, `firstPass = .retry` on twins $\to$ `recover = some`, `firstPass = .retry` on empty root $\to$ `recover = some`, and `firstPass = .retry` $\to$ `recover = none` — plus **4** `firstPass = .picked` runs), untouched Lean `#eval` of `src/Top2752Recovery.lean` (`elapsed = 470.9s` on 1 thread) agrees **100% bit-for-bit** with the independent Python model on:
     - every node's complete and extended entry list `es : List Ent` (`v : BitVec 129`, `li : Nat`, `ri : Nat`),
     - every node's first-pass/continuation boundary `done : Nat`,
     - every node's **pre-filter `out : List Nat`** (`r.2` of `useB` at joins `2..411`, `List.range es.length` at tips `412..823`),
     - every node's **post-filter `use : List Nat`** (`loneB`), and
     - the entire recursive `Option (Tree × Tree)` output of `recover` / `fullPass`.
   - In addition, an extended **49-case** Python suite (`pool ∈ {1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 0}`, **41** recovery heaps = **33,702 heap frames**, including full `7,183+` root-child capacity where `|(H 2).es|` reaches `7,220` via fresh `useB` hashes) verified `Tree.Valid`, `A4` `Pass` / `b_dedup`, and `recover` confluence with **0 failures**.
   - Direct RV64IM machine-code simulation of the assembled `generators/ht3_image_2752.py` HT3 routine (`_ports`, `_frames`, `_read`, `_tip`, `_pair`, `_batch(a, True)`, `_offer`) also matches **100% bit-for-bit** across all **822** frames (`START..END` values and `(L, R)` slot pointers, `COMPLETE`, pre-filter `[OUT, USED)` at label `filter`, post-filter `[OUT, USED)`, and narrowed 128-bit output registers `x10, x12..x13, x15..x16`) on all tested modes (`picked`, `retry -> none`, empty-root `retry -> some`, and twin-induced `retry -> some`).
2. **Branch coverage:** **45 / 45 syntactic branches** of `src/Top2752Recovery.lean` reached with hit count $> 0$ (plus direct `#eval` verification of `pickH`'s spare `fuel = 0` arm `pickH H 0 2 0`; see §3).
3. **`A4` (`KeyEvidence` / `Plan.lost_bound` / `src/Uniform2752TopPairs.lean`) compatibility:**
   - **`recover` itself needs zero code changes.**
   - `Pass.out` (`r.2` of `useB`) is dropped by `NodeB` (just as RV64IM `filter` compacts `[OUT, USED)` in place) and is recovered as a pure trace witness in `onMiss` with `N := Node` (`BitVec 129`, **not** `Ent`). On that raw witness `b_raw`, `loneP = stored use` and `out.map source = clipped` (`Pass.records`) hold across all **33,702** tested frames.
   - **Critical `A4` subtlety caught & solved (§4.2):** Raw `b_raw` (`nodes := (H j).es.map Ent.v`) **violates `Placement.slot : (b j).Pos ↪ γ`** (`src/Uniform2752TopPairs.lean:38`) whenever a child has a 129-bit twin, because `firstPass`/`moreB` hashes two distinct child index pairs `(li₁, ri)` and `(li₂, ri)` with identical `Node` values at the **exact same random-oracle query** `joinQuery j v₀ w₀` (observed concretely in **11,589 join frames** in our test suite!). **Fix (`b_dedup`, zero changes to `Top2752Recovery.lean` or `Uniform2752TopPairs.lean`):** deduplicate `(H j).es` by oracle query (keeping first occurrence $\psi_j$). We prove in §4.2 — and verify across all **33,702** frames — that $\psi_j$ is injective on `pre_out`, makes every stored coordinate strictly distinct ($\le 2\,\mathrm{capAt}(j)$ per child, $\le 4\,(\mathrm{spec}\ i).\mathrm{child}$ per join), and preserves `loneP` and `out.map source = clipped` identically.
   - **Confluence / prefix-independence (§4.3):** For `Draw (D sk → BitVec 256) i` (`src/Uniform2752KeyFailure.lean:51`), `loc`, `left`, and `right` must depend only on `Prefix` (not on the low 120 bits at $D_{2j, 2j+1}$). We prove and empirically verify on **32 / 32** `firstPass -> retry` runs that `recover T x` is **confluent**: its finished heap (`es`, `done`, `pre_out`, `use`) and `rootPick` equal those of clean bottom-up `recover T initHalf`, so the query lists and `out` sets of `b_dedup (2*j)` and `b_dedup (2*j+1)` depend solely on $D_{\text{leaves}} \cup D_{\ge 4j}$ (disjoint from $D_{2j, 2j+1}$).

---

## 2. Test Suite Breakdown (29 Lean `#eval` $\leftrightarrow$ Python Synced Cases + Extended 49-Case Python & RV64IM Runs)

Both `/Users/bram/ring-fts-project/carbon-a1/test_top2752_recovery.py` and `/Users/bram/ring-fts-project/carbon-a1/scratch_recover_eval.lean` share the exact same SplitMix64 512-bit $\to$ 256-bit deterministic oracle `makeOracle(seed, pool, constWord, mode)` and terminal-triple generator `makeTriples(seed, count)`, and fold a 64-bit SplitMix rolling digest over every field of all 822 nodes (`j`, `|es|`, every `(e.v, e.li, e.ri)`, `done`, `|pre_out|`, every `idx ∈ pre_out`, `|use|`, every `idx ∈ use`) and every node of the final `Option (Tree × Tree)`.

| Category (29-Case Lean `#eval` $\leftrightarrow$ Python Manifest) | Cases | Purpose & Edge Cases Forced | Outcome Breakdown |
|---|---:|---|---|
| **Empty & universal-twin `recover`** (`T = []`, `x = initHalf`) | 3 | Empty terminal triple list (`T.getD` default `0`), empty initial heap (`pool = 64` miss, `const_word = 0x12345` universal 5-way leaf twins $\to$ `use = []`, and `fast_win` `seed = 501` $\to$ valid `some (Tree × Tree)`) | `1` direct `recover -> some`, `2` direct `recover -> none` |
| **Mismatched `Shape`/`St` (`flatten` wildcard)** | 1 | `x = ⟨.tip [], .tip [], 0, []⟩` against `rootShapes = (.join 2 …, .join 3 …)` exercising `flatten \| _, _, H => H` (`line 54`) | `1` direct `recover -> none` |
| **One-node synthetic `Half` states** | 5 | Partial shallow leaf `j = 412` (`|es| = 2`, `tipsB` hashes 3 remaining); full deep leaf `j = 512` (`|es| = 5`, `tipsB` 0 remaining); join `j = 256` with saved `q = [(0,0), (99,99)]` (saved-queue pop + out-of-bounds `atE`); asymmetric leaf `j = 512` (`L.done = 6, R.done = 5` at `j = 256`); pre-capped join `j = 257` (`|es| = 13 = capAt 257`, immediate `moreB` cap exit) | `5` direct `recover -> none` |
| **Tight `moreB` `fuel = 0` (`j = 64`)** | 1 | `mode = "fuel0_j64"` puts 2 non-zero residues (`1,2` and `3,4 mod 16`) in slots `0..1` of joins `128, 129` and residue `0 mod 16` in slots `2..13` ($12 \times 12 = 144 = \mathrm{capAt}\ 64$), so `moreB` at `j = 64` takes all $28 + 144 = 172 = \mathrm{capAt}\ 64 + L.\mathrm{done} + R.\mathrm{done}$ steps and hits `\| 0, es, _, _ => pure es` (`line 72`) | `1` direct `recover -> none` |
| **Tiny/medium pool `fullPass` tables** (`pool ∈ {1,2,4,8,16,32,64}` $\times 2$ seeds) | 14 | Extreme and moderate 129-bit twin rates ($1/\text{pool}$), forcing heavy child-twin filtering, `useB` reuse from `F`, `useB` fresh hashing past `done`, `loneB` twin collisions both within `out` and against discarded non-`out` entries of `F`, and duplicate oracle queries in `F` | `2` `firstPass = .picked` (`pool = 1`), `12` `retry -> none` |
| **Winning `recover` & uniform `fullPass` tables** (`fast_win`, `pool = 0`, `root_mod_miss`) | 5 | `fast_win` `s=501` (**empty-root pass 1 $\to$ `recover` returns valid `some (a, b)`**); `fast_win` `s=502` (**twins on pass 1 $\to$ `recover` returns valid `some (a, b)`**); `pool = 0` `s=1, 2` (`firstPass = .picked`); `root_mod_miss` `s=7777` (empty-root pass 1 $\to$ `recover = none`) | `2` `firstPass = .picked`, `2` `retry -> some (Tree × Tree)`, `1` `retry -> none` |
| **Lean `#eval` $\leftrightarrow$ Python Total** | **29** | **20,550 recovery heap frames + 7 valid 822-node `Tree` pairs checked in Lean `#eval`** (plus **20** additional `pool ∈ {1..512}` high-cap cases = **33,702** frames in Python) | **4 `picked`, 3 `recover/retry -> some`, 22 `recover/retry -> none`** |

---

## 3. Syntactic Branch Coverage of `src/Top2752Recovery.lean`

Every `match` arm and `if` branch in `src/Top2752Recovery.lean` (lines 48–149) was instrumented in `test_top2752_recovery.py` and executed identically in the 29-case `scratch_recover_eval.lean` Lean `#eval` batch:

| Function & Line | Branch Key | 29-Case Lean `#eval` Hits | 49-Case Extended Hits | Notes |
|---|---|---:|---:|---|
| `setH` (`line 48`) | `setH_hit` (`i = j`) | 40,278 | 66,582 | Read/updated at every node `2..823` |
| `setH` (`line 48`) | `setH_miss` (`i ≠ j`) | 19,728 | 32,880 | Non-target heap lookups |
| `flatten` (`line 52`) | `flatten_tip_empty` (`.tip []`) | 7,985 | 11,933 | Unvisited leaves from `firstPass` or `initHalf` |
| `flatten` (`line 52`) | `flatten_tip_partial` (`1 ≤ \|es\| < 5`) | 1,901 | 4,545 | Partially drawn leaves from `firstPass` |
| `flatten` (`line 52`) | `flatten_tip_full` (`\|es\| ≥ 5`) | 2 | 2 | Fully drawn leaf (`j = 512`) & 6-entry synthetic leaf |
| `flatten` (`line 53`) | `flatten_join_empty_q` (`q = []`) | 8,713 | 13,675 | Joins with empty saved partner queue |
| `flatten` (`line 53`) | `flatten_join_nonempty_q` (`q ≠ []`) | 1,127 | 2,725 | Joins suspended mid-queue in `firstPass` |
| `flatten` (`line 54`) | `flatten_wildcard_mismatch` (`\| _, _, H`) | 2 | 2 | `syn_mismatched_st_wildcard` |
| `atE` (`line 56`) | `atE_in_bounds` (`i < es.length`) | 32,021,062 | 53,793,905 | Normal entry lookups |
| `atE` (`line 56`) | `atE_out_of_bounds` (`es.length ≤ i`) | 2 | 2 | `syn_one_node_saved_q_oob_256` (`(99, 99)`) |
| `tipsB` (`line 64`) | `tipsB_zero_remaining` (`5 - \|es\| = 0`) | 2 | 2 | Full tips entering `batchNode` with `0` nonces left |
| `tipsB` (`line 65`) | `tipsB_nonzero_remaining` (`m + 1`) | 10,298 | 16,890 | Tips hashing remaining nonces up to 5 |
| `moreB` (`line 72`) | `moreB_fuel_zero` (`\| 0, es, _, _`) | 1 | 1 | **Tight!** Reached at `j = 64` (`172 = 28 + 144` steps) |
| `moreB` (`line 74`) | `moreB_hit_cap` (`n ≤ es.length`) | 9,946 | 16,300 | Join reaches `capAt j` with `fuel > 0` |
| `moreB` (`line 76`) | `moreB_pop_saved_firstpass_q` (`p :: q'`) | 2,075 | 4,890 | Draining leftover `firstPass` queue `q` |
| `moreB` (`line 76`) | `moreB_pop_new_q` (`p :: q'`) | 866,469 | 1,448,420 | Draining newly queued `newP` pairs |
| `moreB` / `newP` (`line 79`) | `moreB_step_even` (`s % 2 = 0`) | 199,078 | 310,997 | Left-child draw step in `moreB` |
| `moreB` / `newP` (`line 79`) | `moreB_step_odd` (`s % 2 = 1`) | 198,848 | 311,541 | Right-child draw step in `moreB` |
| `moreB` / `newP` (`line 79`) | `moreB_asymmetric_child_none` (`X[s/2]? = none`) | 16,169 | 26,204 | Asymmetric completed child lengths (`L.done ≠ R.done`) |
| `moreB` (`line 80`) | `moreB_exhaust_children_below_cap` (`s ≥ \|X\|+\|Y\|`) | 303 | 509 | Children exhausted before `capAt j` |
| `pairsB` (`line 85`) | `pairsB_empty_side` (`L = []` or `R = []`) | 3,177 | 5,157 | All child entries twin-eliminated |
| `pairsB` (`line 85`) | `pairsB_agree_true` (`agree j = true`) | 568,794 | 532,023 | Matching residue mod `modulus j` |
| `pairsB` (`line 85`) | `pairsB_agree_false` (`agree j = false`) | 11,157,432 | 3,011,084 | Non-matching residue (`j < 103`) |
| `batchNode` (`line 114`) | `pairsB_take_cap_truncated` (`\|pairsB\| > capAt j`) | 3,863 | 6,133 | `take (capAt j)` truncates excess usable pairs |
| `useB` (`line 91`) | `useB_empty_ps` (`\| [], es, out`) | 3,328 | 5,394 | Empty usable pair list (plus terminal base of all joins) |
| `useB` (`line 94`) | `useB_reuse_from_F` (`findIdx? = some i`) | 91,777 | 151,942 | Reusing entry from `F` with matching `(li, ri)` |
| `useB` (`line 95`) | `useB_fresh_hash` (`findIdx? = none`) | 153,328 | 235,272 | Fresh hash appended past `done = F.length` (**6,690** frames) |
| `loneB` (`line 102`) | `loneB_leaf_kept` (`count == 1` at tip) | 36,385 | 59,050 | Unique 129-bit leaf node retained |
| `loneB` (`line 102`) | `loneB_leaf_twin_filtered` (`count > 1` at tip) | 15,116 | 25,411 | Duplicate 129-bit leaf node removed |
| `loneB` (`line 102`) | `loneB_join_kept` (`count == 1` at join) | 141,114 | 138,702 | Unique 129-bit join node retained |
| `loneB` (`line 102`) | `loneB_join_twin_both_in_out` | 87,340 | 194,518 | Filtered due to collision with another `out` entry |
| `loneB` (`line 102`) | `loneB_join_twin_with_non_out_F` | 75,618 | 157,455 | Filtered due to collision with a non-`out` entry in `F` |
| `loneB` / `moreB` | `loneB_join_dup_query_in_F` | 6,710 | 11,589 | Join frames where child twins caused duplicate queries in `F` |
| `batchNode` (`line 106`) | `batchNode_leaf_412_823` (`412 ≤ j`) | 10,300 | 16,892 | Leaf recovery frames (`25 × 412`) |
| `batchNode` (`line 109`) | `batchNode_join_2_411` (`j < 412`) | 10,250 | 16,810 | Join recovery frames (`25 × 410`) |
| `batchDown` (`line 120`) | `batchDown_zero` (`\| 0, H`) | 25 | 41 | Base case after frame `2` |
| `batchDown` (`line 121`) | `batchDown_succ` (`\| n + 1, H`) | 20,550 | 33,702 | Recursive steps `823 → 2` (`25 × 822`) |
| `pickH` (`line 129`) | `pickH_shallow_leaf_412_511` (`412 ≤ j < 512`) | 300 | 200 | Shallow leaves in recovered valid trees (`f = 2`) |
| `pickH` (`line 129`) | `pickH_deep_leaf_512_823` (`512 ≤ j < 824`) | 936 | 624 | Deep leaves in recovered valid trees (`f = 1`) |
| `pickH` (`line 130`) | `pickH_join_step` (`j < 412`) | 1,230 | 820 | Internal tree reconstruction (`3 × 410` joins) |
| `rootPick` (`line 136`) | `rootPick_some` (`head? = some p`) | 3 | 2 | Valid root pair recovered mod $2^{19}$ |
| `rootPick` (`line 136`) | `rootPick_none` (`head? = none`) | 22 | 39 | No root pair after recovery |
| `fullPass` (`line 148`) | `fullPass_first_picked` (`.picked a b`) | 4 | 8 | Pass-1 immediate return |
| `fullPass` (`line 149`) | `fullPass_retry_on_twins` (`.retry x`, `h.q ≠ []`) | 1 | 2 | Pass-1 found root match but tree had twins $\to$ `recover` |
| `fullPass` (`line 149`) | `fullPass_retry_on_empty_root` (`.retry x`, `h.q = []`) | 14 | 30 | Pass-1 found no root match $\to$ `recover` |

*Note on `pickH` fuel (`line 127`):* `rootPick` calls `pickH H 9 2 p.1` and `pickH H 9 3 p.2`. Because nodes `2` and `3` sit at depth $1$ and the deepest leaves `512..823` sit at depth $9$ ($8$ edges below nodes `2`/`3`), `pickH` reaches shallow leaves `412..511` with fuel `f = 2` and deep leaves `512..823` with fuel `f = 1`, always exiting via `| f + 1, j, i => if 412 ≤ j then .low …` (1 unit of spare fuel, matching `shape 9 2` in `Top2752Scan.lean:67`). The defensive `| 0, j, i => .low …` arm is directly tested in `scratch_recover_eval.lean` via `pickH H 0 2 0`. By contrast, `moreB`'s fuel `capAt j + L.done + R.done` (`line 113`) has **zero** spare fuel and reaches `fuel = 0` (`line 72`) whenever the `capAt j`-th match occurs on the final half-step `s = L.done + R.done - 1` (`syn_fuel_zero_j64`).

---

## 4. `A4` (`KeyEvidence` / `Plan.lost_bound` / `Uniform2752TopPairs`) Mathematical Audit

In `src/Uniform2752KeyFailure.lean:46-58` (`evidence_direct`), `A4` discharges the shared keygen failure bound $\Pr[\text{lost}] \le 717 / 2^{142}$ via `Plan.lost_bound` (`src/Uniform2752TopKey.lean:77-93`), which requires at each `sk`:
- a finite domain `D : Finset Query` covering `footprint (liftM (d.lost sk))`,
- `x : ∀ i : Site, Draw (D → BitVec 256) i`, and
- `onMiss : ∀ g, evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none → EmptyRoot x g`.

`src/Uniform2752TopPairs.lean:177-183` provides `Pass.emptyRoot` to prove `EmptyRoot x g` from a `Batch N` family `b : ℕ → Batch N`. Checking `Top2752Recovery.recover` against every premise of `Pass.emptyRoot` yields four exact findings:

### 4.1 `Pass.out` Provenance, `N := Node`, `loneP = stored use`, and `out.map source = clipped` (Proved & Verified)

1. **`Pass.out` provenance:** `NodeB` (`src/Top2752Recovery.lean:38-44`) stores `es`, `s`, `q`, `done`, and `use`, discarding `r.2 : List Nat` (the pre-filter `out` of `useB` at `line 114`) once `use := loneB r.1 r.2` is computed. Because `b : ℕ → Batch Node` only appears inside the proof of `onMiss` (`Pass.emptyRoot`), **`NodeB` and `recover` do not need to store `r.2`**. Since `F = (H j).es.take (H j).done` is a prefix of `(H j).es`, `r.2` is deterministically recovered from `(h, H)` at every join `2 ≤ j < 412` as:
   $$\mathrm{preOut}(h, H, j) := \bigl(\mathrm{evalWithAnswerFn}\ h\ (\mathrm{useB}\ j\ L.\mathrm{es}\ R.\mathrm{es}\ F\ ((\mathrm{pairsB}\ j\ L.\mathrm{es}\ R.\mathrm{es}\ L.\mathrm{use}\ R.\mathrm{use}).\mathrm{take}\ (\mathrm{capAt}\ j))\ F\ [])\bigr).2,$$
   and `[0, 1, 2, 3, 4]` at every leaf `412 ≤ j < 824` (`(H j).es.length = 5` whenever initial `|(A j).es| ≤ 5`, which holds by `Top2752ScanValid.St.Wf` / `Top2752ScanBlocks.St.Capped`).
2. **`N` in `Batch N` MUST be `Node` (`BitVec 129`), not `Ent`:** `Batch.loneP` (`src/Uniform2752TopPairs.lean:22-23`) filters `b.out` by `b.nodes.count (b.nodes.get j) == 1`. In `Top2752Recovery.lean:101-102`, `loneB` counts occurrences of **`Ent.v : Node`** in `es.map Ent.v` (ignoring `(li, ri)`). Choosing `N := Node` makes `Batch.loneP` match `loneB` definitionally.
3. **`Pass.leaves`, `loneP = stored use`, and `Pass.records` (`out.map source = clipped`):** Setting `labels i (nd : Node) := ⟨nd.toNat % 2^120 % (spec i).modulus, …⟩`, `agree j x y` (`src/Top2752Scan.lean:88-89`) tests equality of `labels ⟨j - 1, _⟩`. By straightforward induction on `useB`:
   - every `k ∈ r.2` satisfies `k < r.1.length` and `(r.1[k].li, r.1[k].ri)` equals the corresponding element of `(pairsB j L.es R.es L.use R.use).take (capAt j)` (whether `F.findIdx?` returned `some i` in `F` or appended a fresh entry at `es.length`),
   - therefore `(b_raw j).loneP.map Fin.val = (H j).use` and `(b_raw j).out.map (b_raw j).source = clipped (labels i) (spec i).target (b_raw (2*j)) (b_raw (2*j+1))`.

### 4.2 Critical Obstruction on Raw `b_raw` (`Placement.slot` Injectivity) & Exact Query-Deduplicated Fix `b_dedup` (Proved & Verified)

1. **Why raw `b_raw` fails `Placement.slot`:**
   In `Pass.emptyRoot`, `fits i` requires exhibiting `Aligned (draw i) g (labels i) (b (2*j)) (b (2*j+1))` whenever `(spec i).child ≤ (b (2*j)).out.length` and `(spec i).child ≤ (b (2*j+1)).out.length`. Inside `Aligned`, `left : Placement (b (2*j)) project (x.field g) …` requires an **injective embedding** (`src/Uniform2752TopPairs.lean:38-41`):
   $$\mathrm{slot} : (b\ (2j)).\mathrm{Pos} \hookrightarrow \mathrm{Fin}\ x.k, \qquad \mathrm{loc}\ p : \mathrm{Fin}\ x.k \hookrightarrow \mathrm{Fin}\ x.\mathrm{addresses},$$
   meaning **every position in `(b (2*j)).nodes` — including positions outside `out` — must read a distinct random-oracle query in `D`**!
   On `b_raw`, `(H c).es` includes **all** of `F` (from `firstPass` and `moreB`). Whenever child `2c` has a 129-bit twin `(H (2c)).es[u₁].v = (H (2c)).es[u₂].v = v₀` ($u₁ \ne u₂$) that agrees with `(H (2c+1)).es[w].v = w₀` at `c` (for example, at `c = 103..411` where `modulus c = 1`, *every* leaf twin immediately triggers this!), `moreB` at `c` hashes both `(u₁, w)` and `(u₂, w)` via **`joinQuery c v₀ w₀` — the exact same `Query`!** Meanwhile `c` can still have $\ge \mathrm{capAt}\ c$ non-twin pairs in `out` (e.g. $3 \times 5 = 15 \ge 14$ at $c = 206$), so the precondition `(spec i).child ≤ (b c).out.length` at `c`'s parent **is satisfied**, and `Placement.slot` on `b_raw c` is **impossible** (two positions in `(b_raw c).nodes` ask the identical oracle query). Across our 41 recovery runs, **11,589 of 16,810 join frames** had duplicate oracle queries in `(H c).es`!

2. **Exact Fix (`b_dedup`) — No Edit to `Top2752Recovery.lean` or `Uniform2752TopPairs.lean`:**
   For each node `c ∈ 2..823`, define `b_dedup c : Batch Node` bottom-up:
   - **Leaves (`412 ≤ c < 824`):** `(b_dedup c).nodes := (H c).es.map Ent.v` (length $5$; the $5$ queries `tipQuery c n triple` for $n \in \{0..4\}$ are already pairwise distinct because `step = n < 5 < 128` sits in bits `33..39` of `packHdr0`), `out := List.finRange 5`, `source := fun _ => (0, 0)`, and $\psi_c : \mathrm{Fin}\ 5 \to \mathrm{Fin}\ 5 := \mathrm{id}$.
   - **Joins (`2 ≤ c < 412`):** For each entry $e_k = (v_k, \mathrm{li}_k, \mathrm{ri}_k)$ of `(H c).es`, let its query be $q_k := \mathrm{joinQuery}\ c\ (\mathrm{atE}\ L.\mathrm{es}\ \mathrm{li}_k)\ (\mathrm{atE}\ R.\mathrm{es}\ \mathrm{ri}_k)$. Let $Q_c = [q^{(0)}, \dots, q^{(m-1)}]$ be `([q_0, …, q_{|(H c).es|-1}]).eraseDup` (first-occurrence order), and let $\psi_c(k) \in \mathrm{Fin}\ m$ be the unique index with $q^{(\psi_c(k))} = q_k$. Since every entry in `(H c).es` satisfies $v_k = \mathrm{merkleNodeOf}(h(q_k))$, any two entries with $q_k = q_{k'}$ have $v_k = v_{k'}$. Define:
     - `(b_dedup c).nodes[p] := merkleNodeOf (h q^{(p)})` (so `(b_dedup c).nodes[ψ_c(k)] = e_k.v`),
     - `(b_dedup c).out := (preOut h H c).map ψ_c`,
     - `(b_dedup c).source p :=` if $p = \psi_c(k)$ for (the unique) $k \in \mathrm{preOut}(h, H, c)$ then $(\psi_{2c}(\mathrm{li}_k).1, \psi_{2c+1}(\mathrm{ri}_k).1)$, else $(0, 0)$.

3. **Proof that `b_dedup` satisfies `Pass`, `loneP` bijection, `Placement.slot` injectivity, and `Draw.maximum`:**
   - **Injectivity of `joinQuery c` on `Node × Node`:** In `joinQuery c a b` (`src/Top2752Scan.lean:85-86`), words `2..3` encode `a.extractLsb' 0 128`, words `4..5` encode `b.extractLsb' 0 128`, and `hiMask` (bits `40..41` of word `0`) encodes `nodeHiBit a + 2 * nodeHiBit b` (`src/Alias29TreeHash.lean:26`). Hence `joinQuery c a₁ b₁ = joinQuery c a₂ b₂ ↔ (a₁ = a₂ ∧ b₂ = b₁)` for **all** `a₁, a₂, b₁, b₂ : BitVec 129`.
   - **Singleton query class of every `k ∈ preOut(h, H, c)`:** Every $k \in \mathrm{preOut}(h, H, c)$ comes from a distinct pair $(x, y) \in (\mathrm{pairsB}\ c\ L.\mathrm{es}\ R.\mathrm{es}\ L.\mathrm{use}\ R.\mathrm{use}).\mathrm{take}(\mathrm{capAt}\ c)$ with $(\mathrm{li}_k, \mathrm{ri}_k) = (x, y)$. Because $x \in L.\mathrm{use} = \mathrm{loneB}\ L.\mathrm{es}\ \dots$ and $y \in R.\mathrm{use} = \mathrm{loneB}\ R.\mathrm{es}\ \dots$, `atE L.es x` occurs **at index $x$ and nowhere else** in `L.es`, and `atE R.es y` occurs **at index $y$ and nowhere else** in `R.es` (noting also `0 ≤ x < |L.es|`, `0 ≤ y < |R.es|`, and every entry in `(H c).es` produced from a real run has `li < |L.es|` and `ri < |R.es|`). By injectivity of `joinQuery c`, any $k' < |(H c).es|$ with $q_{k'} = q_k$ must have $(\mathrm{li}_{k'}, \mathrm{ri}_{k'}) = (x, y)$. Moreover, `(x, y)` can appear at most once in `(H c).es`: in `F`, `newP` generates pairwise distinct index pairs `(li, ri)`, and in `useB`, `F.findIdx?` reuses the entry in `F` if `(x, y)` was already in `F` and appends `(x, y)` at most once (since `pairsB` over `Nodup` lists `L.use`, `R.use` is `Nodup`) if absent from `F`! Therefore **$q_{k'} = q_k \iff k' = k$**!
   - **Immediate consequences:**
     1. $\psi_c$ is **injective** on `preOut(h, H, c)` (so `source` is well-defined on `(b_dedup c).out` and `|(b_dedup c).out| = |preOut(h, H, c)|`).
     2. **`loneP` equivalence (`k ∈ (H c).use ↔ ψ_c(k) ∈ (b_dedup c).loneP`):** For $k \in \mathrm{preOut}(h, H, c)$ with value $v = e_k.v$:
        - If $v$ occurs once in `(H c).es`, then since every entry of `(b_dedup c).nodes` equals $e_{k'}.v$ for some $k'$, and $q_{k'} \ne q_k$ for all $k' \ne k$, `(b_dedup c).nodes` has $v$ only at $\psi_c(k)$.
        - Conversely, if $v$ occurs at some $k' \ne k$ in `(H c).es`, then $q_{k'} \ne q_k$ (by singleton query class of $k$!), so $\psi_c(k') \ne \psi_c(k)$ is a **distinct** position in `(b_dedup c).nodes` with value $e_{k'}.v = v$, making `(b_dedup c).nodes.count v ≥ 2`!
     3. **`Pass.records` and root miss:** By bottom-up induction, `(b_dedup c).loneP = (H c).use.map ψ_c`, so `(b_dedup c).out.map (b_dedup c).source = clipped (labels i) (spec i).target (b_dedup (2*c)) (b_dedup (2*c+1))`, and `(pairsP (labels 0) (b_dedup 2) (b_dedup 3)).head? = none ↔ rootPick H = none`.
     4. **Strict query distinctness & `Draw.maximum`:** By construction `Q_c` is `Nodup`, so `p ↦ Q_c[p]` is an **injective** map `(b_dedup c).Pos ↪ D_c`, `D_{2j}` and `D_{2j+1}` are disjoint (`nodeOf` returns `some (2*j)` vs `some (2*j+1)`), and `|(b_dedup c).nodes| ≤ |(H c).es| ≤ 2 * capAt c = 2 * (spec i).child` (`Top2752ScanBlocks.batchNode_blocks`), so `|(b_dedup (2*j)).nodes| + |(b_dedup (2*j+1)).nodes| ≤ 4 * (spec i).child`.
   - **Empirical verification:** Checked across all **41** recovery runs (**33,702** frames) in `check_a4_pass_invariants`; **0** failures.

### 4.3 Confluence / Prefix-Independence for `Draw (D sk → BitVec 256) i` (Proved & Verified)

In `src/Uniform2752KeyFailure.lean:51`, `Draw (D sk → BitVec 256) i` requires `split : (D sk → BitVec 256) ≃ Prefix × (Fin addresses → Fin N)` such that `loc`, `left`, and `right` depend **only on `Prefix`**. Taking `N := 2^120` (`wide : 2^119 ≤ 2^120`) and `addresses := |D_{2j} ∪ D_{2j+1}|` (where $D_c := \{q \in D\ \mathit{sk} \mid \mathrm{nodeOf}\ q = \mathrm{some}\ c\}$), each 256-bit oracle answer on $D_{2j} \cup D_{2j+1}$ splits via `BitVec 256 ≃ Fin (2^136) × Fin (2^120)`, placing the high 136 bits on $D_{2j} \cup D_{2j+1}$ and all 256 bits outside $D_{2j} \cup D_{2j+1}$ into `Prefix`, and the low 120 bits on $D_{2j} \cup D_{2j+1}$ into `Fin addresses → Fin (2^120)`.

Why do the query lists $Q_{2j}, Q_{2j+1}$ and `out` sets of `b_dedup (2*j)` and `b_dedup (2*j+1)` depend **only on `Prefix`** (in fact, only on $D_{\text{leaves}} \cup D_{\ge 4j}$, with zero dependence on $D_{2j} \cup D_{2j+1}$), even though `firstPass` stopped at a state `x` that *did* inspect $D_{2j} \cup D_{2j+1}$?

**Theorem (Confluence of `recover` from any `firstPass` state):** *For every `h : Hash` and `T`, if `evalWithAnswerFn h (firstPass T) = .retry x`, let `H := evalWithAnswerFn h (batchDown T 822 (retryHeap x))` and `H_clean := evalWithAnswerFn h (batchDown T 822 (fun _ => emptyNode))`. Then for every `2 ≤ c < 824`, `(H c).es = (H_clean c).es`, `(H c).done = (H_clean c).done`, `preOut h H c = preOut h H_clean c`, and `(H c).use = (H_clean c).use`.*

*Proof sketch:* By strong bottom-up induction on `c` from `823` down to `2`:
- **Tips (`412 ≤ c < 824`):** `firstPass` hashes nonces `0 .. |(A c).es| - 1` with `|(A c).es| ≤ 5`, and `tipsB` appends nonces `|(A c).es| .. 4`, yielding the exact 5-element list `[tipP T c 0, …, tipP T c 4]` of `H_clean c`.
- **Joins (`2 ≤ c < 412`):** By IH, `X := (H (2*c)).es.take (H (2*c)).done` and `Y := (H (2*c+1)).es.take (H (2*c+1)).done` equal the clean complete lists `X_clean, Y_clean`, and `(A (2*c)).es <+: X`, `(A (2*c+1)).es <+: Y` (`Top2752ScanFlatten.Descending`). During `firstPass`, `fillP` at `c` only increments `s` from `t` to `t + 1` when child `2*c` (even `t`) or `2*c + 1` (odd `t`) returns `true` (`src/Top2752Scan.lean:191-198`), at which point the child prefix lengths are `(t + 2)/2` and `(t + 1)/2`; when a child returns `false`, `fillP` leaves `es, s, q` unchanged. By `Top2752ScanFlatten.newP_extend` (`src/Top2752ScanFlatten.lean:33-53`), every `newP` list generated at `c` during `firstPass` equals `newP c X Y t`, so `(A c).es.map (li, ri) ++ (A c).q` is a prefix of `((List.range (A c).s).flatMap (newP c X Y))` with `|(A c).es| ≤ capAt c` and `(A c).s ≤ |X| + |Y|`. Continuing `moreB` from `((A c).es, (A c).s, (A c).q)` therefore produces the exact same complete list `F` as running `moreB` from `([], 0, [])` in `H_clean c`, and `useB` / `loneB` are deterministic functions of `(h, L, R, F)`. $\square$

*Empirical verification:* Asserted on all **32 / 32** `firstPass -> retry` cases (`confluence_checked: 32`); the full 822-node heap digests of `H` and `H_clean` matched **100%**.

### 4.4 Value Bounds (`InMerkle`), Root Agreement, and `Tree.Valid`

- **Already proved on `main`:**
  - `Top2752Recovery.rootPick_agree` / `fullPass_agree` (`src/Top2752Recovery.lean:169-192`): root agreement $\bmod\ 2^{19}$.
  - `Top2752Narrow.recover_small` / `fullPass_small` / `root_narrow` (`src/Top2752Narrow.lean:155-196`): both output nodes satisfy `InMerkle` ($< 131 \cdot 2^{120} < 2^{128}$), so `KeygenTie.narrow` loses no bits.
  - `Top2752ScanBlocks.fullPass_blocks` / `scanFull_blocks` (`src/Top2752ScanBlocks.lean`): block cap $\le 117,080$.
- **Not yet proved on `main` (verified empirically on all 10/10 output pairs):**
  - `Tree.Valid` (`src/Top2752ScanValid.lean:33-39`) is currently proved only for `firstPass` (`firstPass_valid`), not for `recover`. Note that neither `KeygenTie.Tie` (`Top.root scanFull` projects `.pair`) nor `A4` (`Plan.lost` tests `isNone`) uses `Tree.Valid`; if the signer's retained-top path proof (`Top.cached scanFull`) inspects the recovered `Tree` witnesses, `recover_valid` follows directly by adding `PairOk j` + `merkleNodeOf` invariants to `batchNode` alongside `Top2752Narrow.batchNode_small`.
