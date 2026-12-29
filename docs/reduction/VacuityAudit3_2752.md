# Vacuity audit: keygen off lost, tight scan fuel, and reader marginals at 2,752

Audit against `main` at `789f65824b68508b9e6c66cb2f6fd52143cb30a8`. Each
audited declaration is checked for:

1. **Joint satisfiability of hypotheses** (no `False`-producing premise, no
   mutually inconsistent binders, no empty quantification or summation domain),
   with an explicit concrete instance;
2. **Non-triviality of conclusion** (strictly positive or non-tautological on
   concrete witnesses, not a degenerate `0 ≤ 0` or `0 = 0`);
3. **Downstream fit and open physical premises** (whether the proved conclusion
   and its unfolded definitions match the exact type and mathematical quantity
   required by downstream consumers on the 2,752 security and completeness
   routes, which premises remain unproved physical inputs, and why each open
   physical premise is satisfiable).

## Summary verdict

| # | Declaration | File and commit | Verdict |
|---|---|---|---|
| 1a | `keygen_total_of_tie` | `src/Top2752KeygenOffLost.lean` (a worker branch, `e1bff0badf234d2764fd51c61918a610fd9f9ccf`) | **PASS** (flagging `first_retry_field` / `first_tie` block bound; see §1.3) |
| 1b | `keygen_off_lost` | `src/Top2752KeygenOffLost.lean` (a worker branch, `e1bff0badf234d2764fd51c61918a610fd9f9ccf`) | **PASS** (flagging `first_retry_field` / `first_tie` block bound; see §1.3) |
| 2a | `Uniform2752.Machine.installedWin_permuted` | `src/ReaderPermuted2752.lean` (`bramcohen/w10-issue-machine`, `145c97e3fcf8270e0288cfd456d2ed37d2c324ed`) | **PASS** |
| 2b | `Uniform2752.Machine.readerSource_price` | `src/ReaderSourcePrice2752.lean` (`bramcohen/w10-issue-machine`, `145c97e3fcf8270e0288cfd456d2ed37d2c324ed`) | **PASS** |
| 2c | `Uniform2752.Machine.reindexed_source_price` | `src/ReaderUsable2752.lean` (`bramcohen/w10-issue-machine`, `145c97e3fcf8270e0288cfd456d2ed37d2c324ed`) | **PASS** |
| 2d | `Uniform2752.Machine.reader_unusable_mass` | `src/ReaderUsable2752.lean` (`bramcohen/w10-issue-machine`, `145c97e3fcf8270e0288cfd456d2ed37d2c324ed`) | **PASS** |

---

## 1. Keygen totality and keygen off lost (`e1bff0badf234d2764fd51c61918a610fd9f9ccf`) with tight scan fuel (`6a9035c9d2f85ccc0d4096e8d6d029aab0a0c046`)

`keygen_total_of_tie` and `keygen_off_lost` live in
`src/Top2752KeygenOffLost.lean:22, 30` (`e1bff0badf234d2764fd51c61918a610fd9f9ccf`)
in namespace
`Short2755.Primary.RootGame.Alias29.Images.KeygenTie`.

```lean
theorem keygen_total_of_tie
    (T : ∀ sk : SecretKey, Tie sk)
    (hm : ∀ sk, (T sk).mL + (T sk).mP + (T sk).mK + (T sk).mR ≤
      130 * ((T sk).BL + (T sk).BP + (T sk).BR) +
        ((T sk).XL + (T sk).XP + (T sk).XR + (T sk).XK))
    (fits : ∀ sk, (budgetOf (T sk)).bound < CYCLE_LIMIT) :
    ∀ (h : Hash) (sk : SecretKey),
      ∃ pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk

theorem keygen_off_lost
    (T : ∀ sk : SecretKey, Tie sk)
    (hm : ∀ sk, (T sk).mL + (T sk).mP + (T sk).mK + (T sk).mR ≤
      130 * ((T sk).BL + (T sk).BP + (T sk).BR) +
        ((T sk).XL + (T sk).XP + (T sk).XR + (T sk).XK))
    (fits : ∀ sk, (budgetOf (T sk)).bound < CYCLE_LIMIT)
    (lost : SecretKey → OracleComp oracleSpec Bool) :
    ∀ (h : Hash) (sk : SecretKey),
      evalWithAnswerFn h (lost sk) = false →
      ∃ pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk
```

### 1.1 Does `keygen_total_of_tie` quietly assume something false about HT3 misses?

No. Unconditional totality of `images2752.run .keygen sk` on every hash `h` and
every secret key `sk` is a genuine property of the 2,752 RV64 keygen image
`Keygen.Image2752.image` (`src/KeygenImage2752.lean`, 2,856 bytes), not a
hidden miss-freedom hypothesis:

* `KeygenTie.plan` (`src/Top2752KeygenTie.lean:99`) defines
  `tree := fun sk => Option.map narrow <$> Top.root scanFull sk`,
  `fallback := (0#128, 0#128)`, and `root := Alias29.Images.Pk.root`.
* When both HT3 passes fail (`Top.root scanFull sk` evaluates to `none`, the
  key-loss event `plan.lost sk = true`), `TopCall.Terminal 0x1148 z none`
  (`src/TopReturn2752.lean:160`) places the machine at the miss exit
  `z.pc = 0x1148 + 0x5e0 = 0x1728` with `x2 = dataBase - 300`, `x20 = 0x1020`,
  and `x19 = 16`.
* At `0x1728`, `TopCall.keygen_miss` (`src/TopReturn2752.lean:212`) proves
  against the actual RV64 code of `Keygen.Image2752.image` that the binary
  executes `zeroPair` (`5` instructions zeroing all four 64-bit limbs at
  `0x1020..0x1038`), restores stack/registers (`2` instructions to `0x1160`),
  runs the three final Blake3 root calls (`Pk.root (0, 0)`), writes the
  resulting 16-byte fallback public key to output memory `0..15`, and halts
  cleanly (`ADDI x5, x0, 1; ADDI x10, x0, 0; ECALL`, `exit = .success`).
* Thus `images2752.run .keygen sk` produces `some pk` even when `lost sk = true`
  (where the signer will later refuse or fail to match). `keygen_off_lost`
  weakens `keygen_total_of_tie` by ignoring `evalWithAnswerFn h (lost sk) = false`
  so that it can be paired with the **nontrivial** key-loss predicate
  `lost := KeygenTie.plan.lost` (`Pr[= true | lost sk] ≤ 717 / 2^142`) required
  on the signer side (`CompletenessOffLost2752.lean` and
  `ReaderPermuted2752.lean`). (By contrast, the companion helper
  `key_never : ∀ sk, Pr[= true | pure false] ≤ 717 / 2^142` in
  `Top2752KeygenOffLost.lean:45` instantiates `lost := fun _ => pure false`,
  which cannot be shared with the signer because the signer cannot sign lost
  keys.)

### 1.2 Is `Tie sk` inhabitable for every `sk : SecretKey`?

Yes. `Tie sk` (`src/Top2752KeygenTie.lean:104`) asks for two state predicates
`Seek : List Triple → MachineState → Prop` and
`Pass : List Triple → Top.Out → BitVec 64 → MachineState → Prop`, eight
natural-number budget fields `(mL, BL, XL, mP, BP, XP, mK, XK, mR, BR, XR)`, and
four simulation fields (`leaves`, `first`, `picked`, `retry`). Choosing,
uniformly for every `sk : SecretKey`,

* `Seek := Alias29.U2752.Top.Mem.retrySeek` (`src/Top2752ScanRetry.lean:51`),
  which is definitionally equal (`rfl`) to `initialSeek`
  (`src/Top2752InitialSeek.lean:64`):
  `seekAt ls z ∧ z.getReg .x28 = addr 823 ∧ ∀ i, 1 ≤ i → i < 824 → OutputStart z i`;
* `Pass := Alias29.U2752.Top.Mem.tiePass`
  (`src/Top2752ScanRetryField.lean:42`, at
  `6a9035c9d2f85ccc0d4096e8d6d029aab0a0c046`):
  `retryPass T o w z ∧ FirstIndices o`,

all four simulation fields are jointly satisfiable for every `sk : SecretKey`:

1. **`leaves` (open Lean conversion from fixed-hash `Runs` to branchwise `SimRun`; mathematically inhabited for all `sk`).**
   * *No over-quantification in `u` and `t`:* The binders
     `∀ u t, Keygen.Invocation Keygen.Image2752.image 300 sk s₀ u → TopCall.Leaves 0x1148 u t → …`
     constrain `t` completely for the leaf phase (`src/KeygenEntry2752.lean:132`,
     `src/TopCall2752.lean:45`): `t.pc = 0x1148 + 0x5fc = 0x1744`,
     `t.getReg .x1 = 0x1158`, `t.getReg .x3 = 0xb2000`,
     `t.getMem 0xb2000 = 0x1020`, `t.getMem 0xb2008 = 0`,
     `t.getReg .x11 = 0`, `t.getMem 24 ++ t.getMem 16 = Tree.seed128 sk`,
     `t.getReg .x2 = dataBase - 300`, `ImageLoaded`, `DataInit`, and zeroed BSS
     on `[0x1020, 0x3b6000)`.
   * *Branchwise realizability by deterministic `h : Hash`:* Every one of the
     `380,723` oracle queries in `Top.leaves sk` (`src/Top2752Leaves.lean`)
     carries a distinct query header (`wirePrfHt 3 0 g j (seed128 sk)` across
     `0 ≤ g ≤ 34`, `0 ≤ j ≤ size g`, followed by `wireF` and `wireFold` at
     distinct `(lf, chain, step)` triples). Because no query is ever asked twice
     along any execution path of `Top.leaves sk`, every branch in the
     `SimRun` tree of `Top.leaves sk` is realized by a single deterministic
     answer function `h : Hash`.
   * *Pointwise machine truth already proved on `main`:* For every `h : Hash`
     and `sk : SecretKey`, `HT3Triple.keygen` (`src/HT3KeygenTriples2752.lean:34`)
     proves that from any `(u, t)` satisfying `inv` and `lv`,
     `Keygen.Image2752.image` runs in `29,215,287` leaf steps, `380,723`
     compression blocks, and `87,035,316` cycles (`aux = 37,541,326` beyond
     `130 * 380,723`) to `pc = 0x1158` with all `412` memory triples matching
     `Top.triples (evalWithAnswerFn h (Top.leaves sk))`. Then `leaves_seek`
     (`src/Top2752InitialSeek.lean:111`) appends the `0`-block packet/frame
     setup (`≤ 60,924` cycles) to reach `initialSeek ls z` (`= retrySeek ls z`)
     within `mL = 29,276,211`, `BL = 380,723`, and `XL = 37,602,250` (and hence
     also within the looser `XL = 87,096,240` of
     [KeygenFuel2752](KeygenFuel2752.md)).
2. **`first` (inhabited for all `sk`, with `BP = 59,570` from `first_priced`).**
   From `retrySeek ls z`, `first_priced` (`src/Top2752ScanRoot.lean:321`, on
   `main`) proves `SimRun Keygen.Image2752.image z (firstPass (triples ls)) rootBound`
   with `c.steps ≤ rootBound = 2,027,799,506`, **`c.blocks ≤ 59,570`**, and
   `c.cycles ≤ 130 * c.blocks + 4 * rootBound` (`XP = 8,111,198,024`), with
   post-state `RootOut (triples ls) o w z'`. Applying `RootOut.retryAt`
   (`src/Top2752ScanRetry.lean:77`) and `firstPass_indices`
   (`src/Top2752ScanIndices.lean`) establishes `tiePass (triples ls) o w z'`.
3. **`picked` (proved in Lean for all `sk`).**
   `picked_tie` (`src/Top2752ScanRetryField.lean:52` at
   `6a9035c9d2f85ccc0d4096e8d6d029aab0a0c046`) proves the Pass-1 hit exit with
   `mK = 0`, `XK = 0`.
4. **`retry` (proved in Lean for all `sk`).**
   `retry_tie` (`src/Top2752ScanRetryField.lean:74` at
   `6a9035c9d2f85ccc0d4096e8d6d029aab0a0c046`), built on `use_tight`
   (`src/Top2752ScanUseTight.lean:128`), `join_batch2`
   (`src/Top2752ScanJoinTight.lean:94`), `RetryAt.down`
   (`src/Top2752ScanDown.lean:288`), and `root_pick`
   (`src/Top2752ScanRootPick.lean:288`), proves the entire Pass-2 downward scan
   and root selection with `mR = retrySteps = 6,913,970,738`,
   `BR = retryBlocks = 117,080`, and `XR = 4 * retrySteps = 27,655,882,952`.

### 1.3 Cycle-fit premise `(budgetOf (T sk)).bound < CYCLE_LIMIT` and block-bound check

By `budgetOf` (`src/Top2752KeygenTie.lean:141`) and `Budget.bound`
(`src/Keygen2752.lean:65–67`),

```text
budgetOf T   = { setup := 12,
                 treeBlocks := BL + BP + BR,
                 treeAux := XL + XP + XR + XK,
                 finish := 104 }
(budgetOf T).bound = 130 * (BL + BP + BR + 3) + (12 + (XL + XP + XR + XK) + 104 + 1)
                   = 130 * (BL + BP + BR) + (XL + XP + XR + XK) + 507,
CYCLE_LIMIT        = 2^36 = 68,719,476,736.
```

Exact evaluation of the Lean step and block definitions gives:

| Configuration | `mL + mP + mK + mR` | `BL + BP + BR` | `XL + XP + XR + XK` | `(budgetOf T).bound` | `< 2^36`? |
|---|---:|---:|---:|---:|---|
| Old Pass-2 loop (`joinSteps`, `src/Top2752ScanJoinBatch.lean:100`, charging `turnB P = 28·cap P + 74` on all `L·(R+1)` grid pairs), even with `BP = 59,570`, `BR = 117,080` | `971,222,894,609` | `557,373` | `3,884,861,569,832` | `3,884,934,028,829` (`56.53 × 2^36`; `~1,890 × 2^36` if `BR = mR`) | **FAIL** |
| Tight Pass-2 (`retry_tie` on `6a9035c9d2`, `joinSteps2`) + **unpatched `first_tie`** (`BP = rootBound = 2,027,799,506`) | `8,971,046,455` | `2,028,297,309` | `35,854,177,216` | `299,532,827,893` (`4.36 × 2^36`) | **FAIL** |
| **Tight Pass-2 (`retry_tie` on `6a9035c9d2`) + `first_priced` (`BP = 59,570`) + `XL = 87,096,240`** ([KeygenFuel2752](KeygenFuel2752.md)) | **`8,971,046,455`** | **`557,373`** | **`35,854,177,216`** | **`35,926,636,213`** (`52.28%` of `2^36`; spare **`32,792,840,523`**) | **PASS** |
| **Tight Pass-2 (`retry_tie` on `6a9035c9d2`) + `first_priced` (`BP = 59,570`) + `XL = 37,602,250`** (`leaves_seek`, `src/Top2752InitialSeek.lean:111`) | **`8,971,046,455`** | **`557,373`** | **`35,804,683,226`** | **`35,877,142,223`** (`52.21%` of `2^36`; spare **`32,842,334,513`**) | **PASS** |

* **Why `Top2752ScanUseTight` fixes Pass 2.** In `src/Top2752ScanUseTight.lean:128`
  and `src/Top2752ScanJoinTight.lean:39` (`6a9035c9d2f85ccc0d4096e8d6d029aab0a0c046`),
  `joinSteps2 P = 9 + 8 * cap (2*P) * (cap (2*P+1) + 1) + cap P * hitB P`
  charges `8` steps per inner comparison turn and `hitB P = 21 * cap P + 74`
  only once per emitted slot (`cap P`), reducing `retrySteps` from
  `969,165,818,892` to `6,913,970,738` (`45,204` steps above the paper estimate
  `6,913,925,534` in [KeygenFuel2752](KeygenFuel2752.md) because `8 * L * (R + 1)`
  charges `8` instead of `6` on the `L` row-end exits across `P = 2..411`,
  `2 * ∑_{P=2}^{411} cap(2P) = 45,204`).
* **Check of `hm`:** With `(mL, mP, mK, mR) = (29,276,211, 2,027,799,506, 0, 6,913,970,738)`,
  `mL + mP + mK + mR = 8,971,046,455 ≤ 35,926,635,706 = 130 * 557,373 + 35,854,177,216`
  (and `≤ 35,877,141,716` with `XL = 37,602,250`), so `hm` holds with over
  `26.9` billion steps of slack.
* **Required 1-line repair in `first_retry_field` before wiring `Tie.first`:**
  In `src/Top2752ScanRetry.lean:103–109` (on `main`), `first_retry_field` calls
  `first_run` (`c.blocks ≤ rootBound = 2,027,799,506`) instead of `first_priced`
  (`src/Top2752ScanRoot.lean:321`, `c.blocks ≤ 59,570`), and `first_tie`
  (`src/Top2752ScanRetryField.lean:45` on `6a9035c9d2`) inherits
  `c.blocks ≤ rootBound`. Because `130 * 2,027,799,506 = 263,613,935,780 > 2^36`,
  instantiating `Tie.first` directly with `first_tie` at `BP = rootBound` would
  make `fits` **false** (`299.5` billion cycles vs `68.7` billion limit).
  Replacing `first_run` by `first_priced` in `first_retry_field` (same
  hypotheses, projecting `hb : c.blocks ≤ 59570`) restores `BP = 59,570` and
  makes `fits` hold with `32.79` billion cycles to spare.

### 1.4 Non-triviality and downstream fit

* **Non-triviality.** For any concrete `h : Hash` (e.g. `fun _ => 0#256`) and
  `sk : SecretKey` (e.g. `0#256`), `(evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk`
  asserts that deterministic RV64 execution of `Keygen.Image2752.image` from
  `initialState` terminates with `exit = .success` in strictly fewer than
  `2^36` steps and outputs `16` bytes (a statement that is `False` for an empty
  or faulting image or under an insufficient step budget).
* **Downstream fit.**
  * `keygen_off_lost T hm fits lost` has the exact type
    `∀ (h : Hash) (sk : SecretKey), evalWithAnswerFn h (lost sk) = false → ∃ pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk`
    required by `key` in `images2752.completeness_off_lost` and
    `images2752.completeness_off_lost_sum` (`src/CompletenessOffLost2752.lean:160, 187`,
    deliverable **K → C**).
  * `keygen_total_of_tie T hm fits` matches the `key_total` hypothesis of
    `completeness_of_lost_key_run` (`src/Uniform2754CompletenessLostKeyRun.lean:123`),
    while `keyEvidenceOfTie` (`src/Top2752KeygenEvidence.lean:32`) supplies full
    `KeyEvidence images2752` (output value `plan.out` plus cycle bound) once
    `plan.lost_bound` is attached.

---

## 2. Reader marginals note and machine-to-grid Lean (`145c97e3fcf8270e0288cfd456d2ed37d2c324ed`)

All four audited declarations on branch `bramcohen/w10-issue-machine`
(`145c97e3fcf8270e0288cfd456d2ed37d2c324ed`, accompanied by
`docs/reduction/ReaderMarginals2752.md`,
`docs/reduction/ReaderIssueMachine2752.md`, and
`docs/reduction/ReaderReplica2752.md`) live in namespace
`Uniform2752.Machine`.

### 2.1 Audited statements, concrete instances, and non-triviality

#### 2a. `installedWin_permuted` (`src/ReaderPermuted2752.lean:38`)

```lean
theorem installedWin_permuted (s : Submission) (adv : Adversary s.sizes) (Q : ℕ)
    (σ : SecretKey → BitVec 128)
    (lost : SecretKey → OracleComp oracleSpec Bool)
    (key : ∀ sk, Pr[= true | withRandomOracle (lost sk)] ≤ 717 / 2 ^ 142)
    (tail : ∀ sk m,
      Pr[fun p => p.1 = false ∧ p.2.output = none |
        withRandomOracle (lossAndSign s lost sk m)] ≤ 1 / 2 ^ 395)
    (D : Finset Query) (ok : domain (machinePrograms s) adv ⊆ D)
    (sites : ∀ sk i, request (σ sk) i ∈ D)
    (coverLost : ∀ sk, ∀ q ∈ footprint (lost sk), q ∈ D)
    (covers : ∀ sk m, ∀ q ∈ footprint (lossAndSign s lost sk m), q ∈ D)
    (r : Replica (readerBaseDraw s adv D))
    (e : ReaderPopulation r.I → ReaderPopulation r.I) (inj : Function.Injective e) :
    Pr[fun o => o.won && decide (o.calls ≤ Q) | s.securityExperiment adv] ≤
      FAILURE + ENNReal.ofReal (ReaderTop.biasFactor : ℝ) *
        ((∑ z : ReaderPopulation r.I,
          ENNReal.ofReal
            ((ReaderTop.readerIndicator s adv Q lost D
              (readerInitial s adv D r (e z)) : ℚ) : ℝ)) /
          (Fintype.card (ReaderPopulation r.I) : ℝ≥0∞))
```

* **Concrete closed instance and joint satisfiability.**
  * Let `halt0 : ProgramImage := { code := [0x00100293#32, 0x00000073#32], data := [] }`
    (`ADDI x5, x0, 1; ECALL`, halting in `2` steps with `exit = .success` and `0`
    oracle calls), and let `s₁ : Submission` use `halt0` for `keygen`, `sign`,
    and `verify` with `sizes := { publicKey := 16, signature := 1 }`.
  * Let `adv : Adversary s₁.sizes` ask `0` signing queries and return forgery
    `(0#256, 0#8)`, set `Q := 1`, `σ := fun _ => 0#128`,
    `lost := fun _ => pure false`, and
    `D := domain (machinePrograms s₁) adv ∪ Finset.univ.image (request 0#128)`.
  * `ok` and `sites` hold by finite-union construction; `footprint (pure false) = ∅`
    gives `coverLost`; `halt0` makes `0` hash queries so
    `footprint (lossAndSign s₁ lost sk m) = ∅`, giving `covers`.
  * `key` holds (`0 ≤ 717 / 2^142`), and `tail` holds because `(s₁.run .sign _).output = some _`
    on every hash (`0 ≤ 1 / 2^395`).
  * Let `r := Classical.choice (replica_exists (readerBaseDraw s₁ adv D))`
    (`src/ReaderReplica2752.lean:31`; `readerBaseDraw` has positive finite
    dyadic weights, so `r.I` is `Nonempty`), `e := id`, and
    `inj := Function.injective_id`.
* **Non-triviality.** On `(s₁, adv)` above, `verify` accepts `(0#256, 0#8)` in
  `0 ≤ 1` calls on every key and coin tape, so the left-hand side equals `1`
  (`0 < 1`), `readerIndicator` evaluates to `1` on every member of the non-empty
  `ReaderPopulation r.I`, and the conclusion reads
  `1 ≤ 1 / 2^128 + (1 + 1 / 2^80) * 1` (neither `0 ≤ 0` nor dividing by `0`,
  since `|ReaderPopulation r.I| = |r.I| · 2^256 ≥ 2^256`).

#### 2b. `readerSource_price` (`src/ReaderSourcePrice2752.lean:39`) and 2c. `reindexed_source_price` (`src/ReaderUsable2752.lean:22`)

```lean
theorem readerSource_price (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    (r : Replica (readerBaseDraw s adv D))
    (charge : ReaderPopulation r.I → ℚ) (nn : ∀ z, 0 ≤ charge z)
    (amount : RawTable × Seed D → ℝ≥0∞)
    (price : ∀ k : RawTable × Seed D,
      (∑ i ∈ Finset.univ.filter (fun z => (sourceReplica s adv D r).out z = k),
        ENNReal.ofReal (charge i : ℝ)) ≤
      ((Finset.univ.filter (fun z => (sourceReplica s adv D r).out z = k)).card : ℝ≥0∞) *
        amount k) :
    ((∑ z : ReaderPopulation r.I, ENNReal.ofReal (charge z : ℝ)) /
      (Fintype.card (ReaderPopulation r.I) : ℝ≥0∞)) ≤
    expectedValue (avgKeys nu (original D)) amount

theorem reindexed_source_price {K Ω : Type} [Fintype Ω] [Nonempty Ω]
    (p : ProbComp K) (r : Replica p)
    (e : ReaderPopulation Ω ≃ r.I)
    (charge : ReaderPopulation Ω → ℚ) (nn : ∀ z, 0 ≤ charge z)
    (amount : K → ℝ≥0∞)
    (price : ∀ k : K,
      (∑ i ∈ Finset.univ.filter (fun z => r.out (e z) = k),
        ENNReal.ofReal (charge i : ℝ)) ≤
      ((Finset.univ.filter (fun z => r.out (e z) = k)).card : ℝ≥0∞) * amount k) :
    ((∑ z : ReaderPopulation Ω, ENNReal.ofReal (charge z : ℝ)) /
      (Fintype.card (ReaderPopulation Ω) : ℝ≥0∞)) ≤
    expectedValue p amount
```

* **Concrete instance and non-triviality.**
  * For `readerSource_price` (and `reindexed_source_price` with `Ω := r.I`,
    `p := avgKeys nu (original D)`, `r' := sourceReplica s₁ adv D r`,
    `e := Equiv.refl (ReaderPopulation r.I)`), take `(s₁, adv, D, r)` as in 2a,
    `amount := fun _ => 1`, and the non-constant copy charge
    `charge (ω, a, b) := if a.getLsbD 0 then (3 / 2 : ℚ) else (1 / 2 : ℚ)`
    (`nn` holds since `1 / 2 ≥ 0`). For every fixed `k = (ρ, sd)` and every
    `ω ∈ r.I` with `(r.out ω).1 = ρ` and `(r.out ω).2.2 = sd.val`, there are
    `2^128` mask pairs `(a, b)` with `readerKey a b = b ^^^ a = sd.key`
    (`b = sd.key ^^^ a`), split evenly into `2^127` pairs with
    `a.getLsbD 0 = true` and `2^127` pairs with `a.getLsbD 0 = false`. Thus the
    fibre sum of `charge` equals `(fibre k).card * 1` (`price` holds with
    equality even though `charge` varies across copies in the same key fibre,
    and `0 ≤ 0 * 1` on empty fibres).
  * Both sides evaluate to `1` (`0 < 1 ≤ 1`), confirming that `readerSource_price`
    and `reindexed_source_price` average heterogeneous copy charges across key
    fibres rather than requiring `charge` to factor through `k`.

#### 2d. `reader_unusable_mass` (`src/ReaderUsable2752.lean:37`)

```lean
theorem reader_unusable_mass {K Ω : Type} [Fintype Ω] [Nonempty Ω]
    (p : ProbComp K) (r : Replica p)
    (e : ReaderPopulation Ω ≃ r.I)
    (bad : K → Failures) (law : Laws p bad)
    (Us : Ω → Prop) [DecidablePred Us]
    (factor : ∀ z : ReaderPopulation Ω, usable (bad (r.out (e z))) ↔ Us z.1) :
    ∃ ε : ℚ, (0 ≤ ε ∧ ε ≤ 1 / 2 ^ 160) ∧
      (Fintype.card {ω : Ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω
```

* **Concrete closed instance with strictly positive `ε` (`0 < ε ≤ 1 / 2^160`).**
  * Take `Ω := Fin (2^204)` (`Nonempty`), `K := Ω`,
    `p := ($ᵗ Ω : ProbComp Ω)` (uniform draw on `Ω`),
    `r : Replica p := { I := ReaderPopulation Ω, out := Prod.fst, uniform := … }`
    (every `ω ∈ Ω` has `2^256` copies `(ω, a, b)` out of `2^204 · 2^256`), and
    `e := Equiv.refl (ReaderPopulation Ω)`.
  * Define `bad ω : Failures := if ω.val = 0 then ⟨∅, ∅, ∅, Finset.univ⟩ else ⟨∅, ∅, ∅, ∅⟩`
    and `Us ω : Prop := ω.val ≠ 0`.
  * `law : Laws p bad` (`src/MomentKeyMass.lean:45`): for `h0, h1, h2, h4, h5`,
    the target subset sizes `110, 58, 3, 121, 13` are all `≥ 1` while the failure
    sets are `∅`, so `Pr[s ⊆ ∅ | p] = 0` and `0 * d^k ≤ 1`; for `h3` (`k = 1`,
    `d = 2^34 - 1`) and `h6` (`k = 6`, `d = 2^34 - 1`), any `s ⊆ Finset.univ` of
    size `1` or `6` has `s ⊆ (bad ω).top ↔ ω.val = 0`, whose probability under
    `$ᵗ (Fin (2^204))` is `1 / 2^204`, and
    `(1 / 2^204) * (2^34 - 1)^k < (1 / 2^204) * (2^34)^6 = 1`.
  * `factor`: `usable (bad (r.out (e (ω, a, b)))) ↔ (bad ω).top.card ≤ 5 ↔ ω.val ≠ 0 ↔ Us ω`
    (since `|(Finset.univ : Finset (Fin 412))| = 412 > 5`).
  * **Non-triviality:** `reader_unusable_mass` produces the unique witness
    `ε = 1 / 2^204`, satisfying `0 < 1 / 2^204 ≤ 1 / 2^160` and
    `|{ω // ¬ Us ω}| = 1 = (1 / 2^204) * 2^204`.

---

### 2.2 Separation of proved infrastructure from unproved physical inputs (and satisfiability of each)

Across the 14 Lean modules on `bramcohen/w10-issue-machine` and §4 of
`docs/reduction/ReaderMarginals2752.md`, the following pieces are **already
proved in Lean** with no remaining physical assumptions:

* `reader_issue_budget : 717 / 2^142 + 2^256 * (1 / 2^395) ≤ FAILURE`
  (`src/ReaderPermuted2752.lean:28`);
* `replica_exists` (`src/ReaderReplica2752.lean:31`), `readerInitial_law`
  (`src/ReaderInitialLaw2752.lean:87`), `sourceReplica` and
  `readerSource_amount` (`src/ReaderSourceLaw2752.lean:45, 70`), and
  `Replica.represents` (`src/ReaderReplicaLeaves2752.lean:29`, discharging the
  `Leaves.Represents` hypothesis of `Uniform2752ReaderPreparation.lean`);
* `readerExchange_injective N n S` (`src/ReaderExchangeLaw2752.lean:39`) for any
  fibrewise `Adaptive` schedule `S`;
* `keptWin_facts` (`src/ReaderKeptFacts2752.lean:45`), which extracts
  `lost sk = false`, `∀ m, (sign (sk, m)).isSome = true`, `∃ pk, keygen sk = some pk`,
  and `readerClosed` on the kept player event **without** requiring
  `s.Completeness` as a premise of `images2752.Security`.

For the target instantiation `s := images2752`, **seven physical inputs** remain
unproved across `installedWin_permuted`, `reindexed_source_price`,
`reader_unusable_mass`, and their `ReaderMarginals2752.md §4` bridge to
`installedPath2752_gates`. Every one of the seven is satisfiable:

| # | Unproved physical premise | Deliverable | Why it is satisfiable for `images2752` |
|---|---|---|---|
| 1 | Common finite query universe `D : Finset Query` satisfying `ok`, `sites`, `coverLost`, `covers` (plus `runDomain2752 adv ⊆ D` and service query sites) | **R1 / R8** | `SecretKey`, `Message`, and HT3 packet indices `(Fin 35 × ℕ)` up to `size g` are finite, every RV64 program runs with fuel `CYCLE_LIMIT = 2^36`, and the game horizon is `LIFETIME = 2^40`. Taking `D` as the finite `biUnion` of `domain (machinePrograms images2752) adv`, `request (seed128 sk) i`, `footprint (lost sk)`, `footprint (lossAndSign images2752 lost sk m)`, `runDomain2752 adv`, and the bounded service query classes satisfies all inclusions simultaneously. |
| 2 | Coefficient seed map `σ : SecretKey → BitVec 128` aligned with keygen/signer leaf PRF queries | **R1 / R7** | Set `σ := Alias29.Images.Tree.seed128` (`sk.extractLsb' 128 128`), already proved to match the machine seed words in `TopCall.Leaves.seed` (`src/TopCall2752.lean:51`). |
| 3 | `key : ∀ sk, Pr[= true | withRandomOracle (lost sk)] ≤ 717 / 2^142` for `lost := KeygenTie.plan.lost` | **K** | `Top.root scanFull sk` returns `none` only when neither HT3 pass finds a non-twinned root pair, which implies `EmptyRoot x g` on the independent site draws; `Plan.lost_bound` (`src/Keygen2752.lean`) + `Uniform2752.Top.empty_bound` (`src/Uniform2752TopEmpty.lean`) bound that probability by `717 / 2^142` once pre-filter `out` indices are preserved through `batchNode`. |
| 4 | `tail : ∀ sk m, Pr[p.1 = false ∧ p.2.output = none | withRandomOracle (lossAndSign images2752 lost sk m)] ≤ 1 / 2^395` for the **same** `lost` | **S** | `lossAndSign` (`src/KeyAndIssues2752.lean:36`) is `rfl`-equal to `CostBound.joint` and `withKeyEvent` in `JointSeamAvg.tail_all` (`src/SignerJointSeam2752.lean:109`). Inhabiting `JointSeamAvg.Family images2752 lost Out` (26 fresh retry visits on the `2^25` salt tape off `lost`, `FreshRetry.ceiling ≤ 1 / 2^395`, [GiveUpReach2752](GiveUpReach2752.md)) discharges `tail` directly. |
| 5 | Physical presentation of base replica `r : Replica (readerBaseDraw images2752 adv D)` over `Ω`, adaptive four-family schedule `S`, destination injection `e_dst : ReaderPopulation Ω → ReaderPopulation Ω` (`inj`), and pointwise dominance `readerIndicator … (e_dst z) ≤ ind (Keep z.1 z.2.1 z.2.2)` | **R4 / R7 / R8** (`ReaderMarginals2752.md §§2, 4`) | Every preparation kernel in [ReaderMixture2752](ReaderMixture2752.md) §§2–3 (triangular chain placement, upper cylinder completion, deep representative lift `(r/B)·(1/r) = 1/B`, owner rebase, and `raw_ev` selector/option expansion) has rational dyadic/layout weights preserving the uniform `2^(-256|D|)` assignment marginal at each `(sk, ρ)`, so `replica_exists` + `Replica.pad` realize `Ω` with preparation fibres `ReaderFibres N n` (`N = Q - 6`). Composing `readerExchange_injective` for the adaptive four-family schedule (`CoupledSchema`, `ReaderGateOff2752`) with the injective physical coordinate placement yields `e_dst`, and `keptWin_facts` supplies the trajectory properties driving `Keep`. |
| 6 | Row moment laws `law : Laws (avgKeys nu (original D)) bad`, source placement equivalence `e_src : ReaderPopulation Ω ≃ (sourceReplica images2752 adv D r).I`, and exterior usability factorization `factor : ∀ z, usable (bad (r_src.out (e_src z))) ↔ Us z.1` | **R1–R3 / R4 / R8** (`ReaderMarginals2752.md §§2–4`) | Inhabiting the four row structures `Ut, Us, Ub, Uo` (`UpperFacts` / `OwnerFacts`, deliverables **R1–R3**) produces `law` via `law_of_facts` (`src/Uniform2752MaskFirstFacts.lean:241`). **Crucial satisfiability check on `factor`:** `e_src` cannot be `Equiv.refl`, because `bad (ρ, readerKey a b, z)` depends on `sk = readerKey a b` (which selects the PRF chain queries and owner mask). However, for every fixed `(ρ, sk)`, the map `π_{ρ,sk}` between key-addressed physical coordinates (`seed128 sk` triangular packets and `sk`-rebased owner coordinates) and canonical key-independent normalized block coordinates ([ReaderMixture2752](ReaderMixture2752.md) §2) is a bijection on `↥D → BitVec 256` such that `bad (ρ, sk, π_{ρ,sk}(z₀))` depends **only** on `(ρ, z₀)` (stored in `ω ∈ Ω`), not on `sk`. Consequently `|{z | usable (bad (ρ, sk, z))}|` is invariant across all `sk : SecretKey`, and reindexing `ω`'s assignment component by `π_{ρ, readerKey a b}` yields a genuine equivalence `e_src` satisfying `factor`. |
| 7 | Nonnegative source copy charge `charge : ReaderPopulation Ω → ℚ` (`nn`) and per-key inequality `price` against `amount : RawTable × Seed D → ℝ≥0∞` (`Tags.amount` satisfying `Comparison` **R6**) | **R6 / R10 / R11** (`ReaderMarginals2752.md §§3–4`) | Set `charge (ω, a, b) := if Us ω then 4 * floorQ + T ω a b + ind (η ω a b) else 1` (with `0 ≤ T` on `Us`, so `nn` holds) and `amount := Tags.amount` (`src/Uniform2752ReaderPreparation.lean:141`: `1` on unusable keys, `ξ_k`-weighted `tables` expectation `a_b` at lifetime `2^40` on usable keys). On unusable `k`, `factor` forces `¬ Us z.1` on every copy in `fibre k`, so `charge z = 1 = amount k` (`card * 1 ≤ card * 1`, and `0 ≤ 0` on empty fibres). On usable supported `k`, `Tags.rect` and terminal replay ([ReaderService2752](ReaderService2752.md) §5, [ReaderPreparation2752](ReaderPreparation2752.md) eq. (3)) equate the conditional fibre average of `4·floorQ + T + ind η` to `amount k`. |

---

### 2.3 Downstream fit across the R7 → R8 → R10 → R11 seam

All definitions across the machine-to-grid-to-preparation seam align without
type mismatches:

1. **Key and mask XOR convention (`rfl` match):**
   `readerKey a s := s ^^^ a` (`src/ReaderInitialLaw2752.lean:20`) is
   definitionally equal (`rfl`) to `Seed.key a s := s ^^^ a`
   (`src/Uniform2752PlayerPathReal.lean:187`), used throughout
   `ReaderPath2752.lean` and `ReaderGrid2752.lean`.
2. **Indicator range and unusable-mass hypotheses of `installedPath2752`:**
   * `ReaderTop.readerIndicator_le_one` (`src/ReaderDestination2752.lean:33`)
     gives `readerIndicator … ≤ 1` directly (`x1` of `installedPath2752`).
   * `reader_unusable_mass` outputs
     `(Fintype.card {ω : Ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω` with
     `0 ≤ ε ∧ ε ≤ 1 / 2^160`, matching `hε : (Fintype.card {ω : Ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω`
     of `Seed.installedPath2752` (`src/ReaderPath2752.lean:174`) verbatim while
     supplying the `ε ≤ 2^-160` bound needed for the top scalar inequality.
3. **Closing `Reader2752.top` (`src/Uniform2752SecurityImages2752.lean:94`):**
   * Dividing `installedPath2752_gates` (`src/ReaderGrid2752.lean:226`) by
     `W = |ReaderPopulation Ω| = |Ω| · 2^256 > 0` (`[Nonempty Ω]`) bounds the
     destination indicator average by
     `ε + E[T + ind η] + launchDelta ε + 6 * N * floorQ^2`
     (`floorQ = 1 / 2^128`, `N = Q - 6`).
   * With `charge (ω, a, b) := if Us ω then 4 * floorQ + T ω a b + ind (η ω a b) else 1`
     (taking `T = 0` and `η = False` off `Us`),
     `(∑ z, charge z) / W = ε + 4 * floorQ * (1 - ε) + E[T + ind η]`.
   * For `0 ≤ ε ≤ 1 / 2^160` and `Q - 2 ≤ 2^127` (`6 * N * floorQ ≤ 3`), the
     elementary rational inequality of [ReaderTop2752](ReaderTop2752.md) §5 gives
     `FAILURE + biasFactor * (ε + E[T + ind η] + launchDelta ε + 6 * N * floorQ^2) ≤ biasFactor * (ε + 4 * floorQ * (1 - ε) + E[T + ind η])`.
   * Chaining `installedWin_permuted`, `installedPath2752_gates`, that scalar
     step, and `reindexed_source_price` yields
     `Pr[o.won && decide (o.calls ≤ Q) | images2752.securityExperiment adv] ≤ ENNReal.ofReal (biasFactor : ℝ) * expectedValue (avgKeys nu (original D)) amount`,
     which is definitionally (`rfl`, via `win` in
     `src/Uniform2754SecurityClose.lean:69`) the `top` field of `Reader2752`
     consumed by `SecurityClose2752.security_images2752`
     (`src/SecurityClose2752.lean:162`).
