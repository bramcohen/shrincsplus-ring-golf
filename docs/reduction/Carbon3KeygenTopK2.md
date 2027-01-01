# `CERT.3.2.K2` (Stage 1): Top/HT3 Phase and `mark` Depend on `g` Only Through Keygen Reads (`kread`)

**Branch:** `bramcohen/carbon-3-cert-k2` (Stage 1 only, per lead request)
**Context:** `origin/bramcohen/opus-d1-moment-tail` (`src/SignLogCapMomentTraceData2752.lean`, keyed `transcript` revealing `kread` with `tree` and `mark` built from `keyView`), `src/SignLogCapLocalWitness2752.lean`, `src/Top2752KeygenTie.lean`, `src/Top2752KeygenTieFull.lean`, `src/SignLogA5Actual2752.lean`, `src/SignLogA5SignFull2752.lean`, and `src/SignLogHT3LeafReturned2752.lean`.
**Census rows:** `7.8.3` (`.1`, `.2`), `7.8.5.6`, `7.8.5.6.1`, `7.8.5.6.5.1.1`, `7.8.5.6.5.1.2`.

---

## 1. Verdict

**YES — 100% TRUE.**

1. **Exact query inclusion (`calls (topCall sk m) ⊆ kread`)**:
   In `images2752`, `.sign`'s top/HT3 phase from `z := initialState sub .sign (sk, m)` (`pc = 0x1000`) through `Signer.Entry.treeState z` (`pc = 0x5808`) to the top return `returnedPC` (`pc = 0x1010`, `BootProof.topCall sk m`) issues **the exact same ordered query list** `Uniform2752.Asked.calls h (Top.root Top.scanFull sk)` as the tree-search phase of `images2752.run .keygen sk` (`Top.leaves sk` followed by `fullPass (triples ls) = scanFull.run (triples ls)`, including both `firstPass` and `recover` on `.retry x`), and **never reads `m` in any oracle query**:
   $$\texttt{Asked.calls } h\; (\texttt{BootProof.topCall } sk\; m) \;=\; \texttt{Asked.calls } h\; (\texttt{Top.root Top.scanFull } sk) \;\subseteq\; \texttt{kread}(sk, h),$$
   where `kread(sk, h) := Asked.calls h (Riscv.execute (images2752.image .keygen) CYCLE_LIMIT (initialState images2752 .keygen sk))` differs from `calls h (Top.root scanFull sk)` only by `.keygen`'s `3` trailing `Keygen.RootPackets` (`Pk.root`) calls at `0x1020` (`HT3RootFixedEnd2752.keygen_fixed`).
2. **Exact boundary pin (`0x1010` vs `0x1154`)**:
   The **first** query in `.sign` outside `kread` is `SaltWire.seed z` at `pc = 0x1154..0x11a0` (`SignLogCapSeed2752.seed_run`), which executes **strictly after** `topCall sk m` has already returned `(tree, mark)` at `pc = 0x1010`. Hence neither `tree` nor `mark` (nor `PackedTopBack z tree mark`) touches `SaltWire.seed z` or any other non-`kread` coordinate.
3. **Why the §7.7 `Witness` / parts (`SignLogCapLocalWitness2752.Witness`) hold with `tree₀ m (keyView g)` and `mark₀ (keyView g)` at every table `g`**:
   - On every `keyView` fiber `kv` (provided `kread ⊆ D`), `tree₀ m kv` (`pc = 0x1010`, depending on `m` only because memory bytes `[48..79]` hold `m` untouched from `initialState`, and depending on `g` **only** through `kv`) and `mark₀ kv` (independent of `m` too, depending **only** on `sk` and `kv`) are fixed across all `g` with `keyView g = kv`.
   - All three conjuncts of `LogCap.Witness (hashOf (m, g)) (sk, m)` (`SignLogCapLocalWitness2752.lean:38`) — `FixedSegment image h (PackedTopBack z (tree₀ m kv) (mark₀ kv)) (treeState z) 609051 4408522852`, `CountedSupply z (tree₀ m kv) h (mark₀ kv) i j l`, and `OwnerWithDecode z (tree₀ m kv) h (mark₀ kv) i j` — hold at **every** table `g` with `keyView g = kv` (both on a top hit `x10 ≠ 0` and on a top miss `x10 = 0`, where `PackedTopBack` holds vacuously via `SignLogCapTopBack2752.top_zero`).

---

## 2. Proof Approach Against Existing `main` / `opus-d1-moment-tail` Modules

### Step 1 — Define `kread`, `keyView`, `hOfKeyView`, `tree₀`, and `mark₀`

Assume `D : Finset Query` covers keygen for `sk` (`hcov_key : ∀ g : D → BitVec 256, ∀ q ∈ kread sk (extend D ∅ g), q ∈ D`, already guaranteed when `D` includes `footprint (liftM (KeygenTie.plan.tree sk))` + the 3 `Pk.root` footprint queries, or the finite union of keygen `Asked.calls`). Define:
- `kread (sk : SecretKey) (h : Hash) : List Query := Uniform2752.Asked.calls h (Riscv.execute (images2752.image .keygen) CYCLE_LIMIT (initialState images2752 .keygen sk))`
- `keyView (sk : SecretKey) (g : D → BitVec 256) : D → Option (BitVec 256) := fun q => if (q : Query) ∈ kread sk (extend D ∅ g) then some (g q) else none`
- `hOfKeyView (kv : D → Option (BitVec 256)) : Hash := extend D ∅ (fun q => (kv q).getD 0)`
- `tree₀ (sk : SecretKey) (m : Message) (kv : D → Option (BitVec 256)) : MachineState := (evalWithAnswerFn (hOfKeyView kv) (BootProof.topCall sk m)).1`
- `mark₀ (sk : SecretKey) (kv : D → Option (BitVec 256)) : Mark := match evalWithAnswerFn (hOfKeyView kv) (Top.root Top.scanFull sk) with | some p => Signer.TopTokens.mark p | none => default`

### Step 2 — Prove `calls h (Top.root scanFull sk) ⊆ kread sk h` and `calls h (topCall sk m) = calls h (Top.root scanFull sk)`

1. **Keygen inclusion (`root_calls_sub_kread`)**:
   In `Top2752KeygenTieFull.lean:61` (`tie sk`, `tie_fits sk`) and `Top2752KeygenTie.lean:133–164` (`scan_part`, `path_of_tie`), the keygen run decomposes into:
   - `12` quiet entry steps (`Keygen.Invocation`, `calls = []`),
   - `SimRun` of `Top.leaves sk` (`leaves_tie sk`),
   - `SimRun` of `Option.map narrow <$> (Option.map scanFull.pair <$> scanFull.run (triples ls))` (`scan_part (tie sk)`), whose underlying oracle computation is `Top.root Top.scanFull sk` (`compBlocks_map` / `calls_map` leave `Asked.calls` unchanged), and
   - `Keygen.RootPackets.run` + `evaluated_halt_success` (`HT3RootFixedEnd2752.keygen_fixed`), reaching `.success` before `(budgetOf (tie sk)).bound < CYCLE_LIMIT`.
   By `Signer.HT3Marks.Ordered.simCalls` (`SignLogA5SimClose2752.lean:58`) and `Asked.calls_bind`, `kread sk h = Asked.calls h (Top.root Top.scanFull sk) ++ tail_pk_calls`, so `Asked.calls h (Top.root Top.scanFull sk) ⊆ kread sk h`.
2. **Signer top-phase equality (`topCall_calls_eq_root`)**:
   - From `z := initialState sub .sign (sk, m)` (`0x1000`) to `Signer.Entry.treeState z` (`0x5808`), `BootProof.enter_quiet sk m` (`SignLogIndexedBootProof2752.lean:38`) takes `4` quiet steps (`0` queries).
   - From `treeState z` (`0x5808`) to `returnedPC` (`0x1010`), `BootProof.beforeTip` (`SignLogA5Actual2752.lean:27`) + `Top.Mem.sign_full` (`SignLogA5SignFull2752.lean:45`) + `HT3Clear.silentSim` (`SignLogA5SimClose2752.lean:39`) give an `ExecSim` between `topCall sk m` and `Top.leaves sk >>= fun ls => fullPass (triples ls)` (`= Top.root Top.scanFull sk` up to pure post-map).
   - Applying `Signer.HT3Marks.Ordered.simCalls` gives `Asked.calls h (BootProof.topCall sk m) = Asked.calls h (Top.root Top.scanFull sk) ⊆ kread sk h`.
3. **Invariance across `keyView` (`topCall_eq_of_keyView`, `root_eq_of_keyView`)**:
   For any `g` with `kv := keyView sk g`, `extend D ∅ g` agrees with `hOfKeyView kv` on every `q ∈ kread sk (extend D ∅ g)` (since `hcov_key` puts `q ∈ D` and `kv ⟨q, hq⟩ = some (g ⟨q, hq⟩)`), hence on `Asked.calls (extend D ∅ g) (Top.root Top.scanFull sk)` and `Asked.calls (extend D ∅ g) (BootProof.topCall sk m)`. By `Uniform2752.Asked.eval_on_calls` (`Uniform2752AskedReads.lean`):
   $$\begin{aligned}
   \bigl(\texttt{evalWithAnswerFn } (\texttt{hashOf } (m, g))\; (\texttt{BootProof.topCall } sk\; m)\bigr).1 &= \texttt{tree}_0\; sk\; m\; kv, \\
   \texttt{evalWithAnswerFn } (\texttt{hashOf } (m, g))\; (\texttt{Top.root Top.scanFull } sk) &= \texttt{evalWithAnswerFn } (\texttt{hOfKeyView } kv)\; (\texttt{Top.root Top.scanFull } sk).
   \end{aligned}$$

### Step 3 — Instantiate §7.7 `Witness` at `(tree₀ sk m kv, mark₀ sk kv)` for Every `g`

Fix `g : D → BitVec 256`, let `h := hashOf (m, g)`, `z := initialState sub .sign (sk, m)`, and `kv := keyView sk g`:
1. **Top `FixedSegment` (`PackedTopBack z (tree₀ sk m kv) (mark₀ sk kv)`)**:
   Take the §7.7 top price segment `price h : FixedSegment image h post (Signer.Entry.treeState z) 609051 4408522852` with `∀ v, post v → v.pc = 0x1010` (`SignLogIndexedPrice2752.lean:25`). Because `0x1010` is excluded from `HT3Clear.restricted` (`cutSite` in `SignLogA5SimClose2752.lean:28`), any state `v` with `post v` reached along `h` from `treeState z` equals `(evalWithAnswerFn h (BootProof.topCall sk m)).1 = tree₀ sk m kv`!
   - **If `evalWithAnswerFn (hOfKeyView kv) (Top.root Top.scanFull sk) = some p`**: by Step 2(3), `evalWithAnswerFn h (Top.root Top.scanFull sk) = some p` and `mark₀ sk kv = Signer.TopTokens.mark p`. Then `BootProof.returned_of_price` + `top_of_front` (`SignLogHT3LeafReturned2752.lean:21, 34`) + `BootProof.packed_of_top_back` (`SignLogIndexedBootReturned2752.lean:21`) prove `PackedTopBack z (tree₀ sk m kv) (mark₀ sk kv) (tree₀ sk m kv)`.
   - **If `evalWithAnswerFn (hOfKeyView kv) (Top.root Top.scanFull sk) = none`**: by `sign_full` / `HT3RootFixedEnd2752.signer_fixed`, `(tree₀ sk m kv).getReg .x10 = 0`, so `SignLogCapTopBack2752.top_zero` (`pc = 0x1010`, `x10 = 0`) + vacuous `.pack` immediately prove `PackedTopBack z (tree₀ sk m kv) (mark₀ sk kv) (tree₀ sk m kv)`!
   Strengthening `post` along the unique reached endpoint `v = tree₀ sk m kv` yields `FixedSegment image h (PackedTopBack z (tree₀ sk m kv) (mark₀ sk kv)) (Signer.Entry.treeState z) 609051 4408522852`.
2. **Paid row supplies (`CountedSupply` and `OwnerWithDecode`)**:
   Both `CountedSupply z tree h mark i j l` (`SignLogCapCountedAssembly2752.lean:21–26`) and `OwnerWithDecode z tree h mark i j` (`SignLogCapPaidWitness2752.lean:45`) are universally quantified over `(tree, mark)` with `ScanAt z tree h mark fs i j old` as an input premise (reading the saved HT3 path and tokens out of `old`'s `Carry` record). Specializing them to `tree := tree₀ sk m kv` and `mark := mark₀ sk kv` holds immediately for every `g`!

### Step 4 — Clean Bonus for `CERT.3.2.2` (`fee0` / `live0`) and `CERT.3.2.3–7` (`SaltWire.seed`)

- On any `keyView` class `kv`:
  * If `x10 = 0` at `tree₀ sk m kv`, `top_exit` (`SignLogCapEntry2752.lean:33`) jumps in `2` ordinary steps (`0` blocks) to `0x136c` and halts (`live0 = none`, `fee0` constant on `kv`).
  * If `x10 ≠ 0` at `tree₀ sk m kv`, `selected` (`SignLogCapSelected2752.lean:28` + `SignLogCapSeed2752.lean:30`) executes `SaveTop` + `Counts` + `NarrowRun` (`0` blocks), issues **1** block (`SaltWire.seed z`), and reaches `Ready z (tree₀ sk m kv) h (mark₀ sk kv) 0 0` at `0x1238` **for every 256-bit reply `h (SaltWire.seed z)`** (`live0 = some 0`, and `fee0 = blocks(topCall) + 1` is **also constant on `kv`**!).
- For every live cut `i ≥ 0`, `cutTime 0 ≤ cutTime i`, so `SaltWire.seed z ∈ readAt 0 (m, g) ⊆ readAt i (m, g)` is **already revealed** in `transcript i (m, g)` (fixing `scanQuery i` on every keyed transcript class `(keyView, transcript i)`).

---

## 3. Cost Estimates (`CERT.3.2.K2`)

- **Signer / Verifier RISC-V binary size delta**: `0` bytes (`[0, 0]`, `measured`).
- **Lean formalization cost on top of `opus-d1-moment-tail`**: `1` small bridge module (or section in `SignLogCapMomentTraceData2752.lean` / `SignLogCapMomentKeyed2752.lean`), **`75–120` LoC (`estimated`)**, **`15–30 s` VM build time (`estimated`)**.
