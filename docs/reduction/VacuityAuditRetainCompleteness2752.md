# Vacuity audit: retain fee contraction and completeness off lost at 2,752

Audit against `main` at `aa9ce068e09303d119dd41bf9f31c7adeb2aab24`. Each
audited declaration is checked for:

1. **Joint satisfiability of hypotheses** (no `False`-producing premise, no
   mutually inconsistent binders, no empty quantification or summation domain),
   with an explicit concrete instance;
2. **Non-triviality of conclusion** (strictly positive or non-tautological on
   concrete witnesses, not a degenerate `0 ≤ 0` or `0 = 0`);
3. **Downstream fit** (whether the proved conclusion matches the exact type and
   mathematical quantity required by its downstream consumer on the 2,752
   security and certificate routes).

## Summary verdict

| # | Declaration | File and commit | Verdict |
|---|---|---|---|
| 1a | `Retain2752.response_fee` | `src/Uniform2752RetainFee.lean` (`0e7b0c82806bc55fe90bf6ac8a3652f904ed7dcf`) | **PASS** |
| 1b | `Retain2752.grouped_le_groupedC` | `src/Uniform2752RetainContract.lean` (`0e7b0c82806bc55fe90bf6ac8a3652f904ed7dcf`) | **PASS** |
| 1c | `Retain2752.groupedRow_le` | `src/Uniform2752RetainContract.lean` (`0e7b0c82806bc55fe90bf6ac8a3652f904ed7dcf`) | **PASS** |
| 2a | `ShrincsGolf.Submission.completeness_off_lost_sum` | `src/CompletenessOffLost2752.lean` (`bramcohen/w10-off-lost`, `e1b36d577e721506c0cc4f196248f107b1329b26`) | **PASS** |
| 2b | `ShrincsGolf.Submission.completeness_off_lost` | `src/CompletenessOffLost2752.lean` (`bramcohen/w10-off-lost`, `e1b36d577e721506c0cc4f196248f107b1329b26`) | **PASS** |

---

## 1. Retain fee and coarse contraction (`0e7b0c82806bc55fe90bf6ac8a3652f904ed7dcf`)

All three declarations live in namespace
`Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752`.

### 1a. `response_fee` (`src/Uniform2752RetainFee.lean:68`)

```lean
theorem response_fee (q : ℕ) (d : Fin 4) (m v : Mask) (K j b c p l : ℕ) :
    response q d m v K j b c p l =
      ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
        ((K-j).descFactorial s : ℚ) * fee q d m v K (j+b) s p y *
          thermal q K j b c p l s y
```

* **Hypotheses and domains.** There are zero propositional hypotheses—only ten
  universally quantified data arguments over inhabited types (`ℕ`, `Fin 4`,
  `Mask = Finset (Fin 4)`). Every summation domain in the statement and inside
  `fee` is non-empty for all arguments: `range (K - j + 1)` has size
  `K - j + 1 ≥ 1`, `range (q + 1)` has size `q + 1 ≥ 1`, and
  `([.short, .early, .late] : List Region).toFinset` has size `3`.
* **Concrete instance and non-triviality.** Take `q = 7`, `d = (0 : Fin 4)`,
  `m = ({0} : Mask)`, `v = (∅ : Mask)`, `K = 5`, `j = 5`, `b = 0`, `c = 6`,
  `p = 2`, `l = 0`.
  * `K - j = 0`, so `s = 0` and `(K - j).descFactorial 0 = 1`.
  * Since `6 ≤ c`, `ChainRim.price 6 = pulse0`, so
    `thermal 7 5 5 0 6 2 0 0 y` equals `1` at `y = 0` and `0` for `y > 0`
    (`Temperature.saturated`).
  * At `reg = .short`, `r = 0`, `(q + 1) * p + 0 = 16`:
    `(sharedRaw.expand.T 7 0 5 ∅ .short 0 0).coeff 0 = 1`, while
    `(sharedRaw.expand.P 7 0 5 {0} .short 0).coeff 16 = (frontRow 7 0 5 {0} false 2 0 : ℚ) / factor 2 0 = 106385472126087367374143488 / factor 2 0 > 0`.
  * All remaining summands are nonnegative (`sharedP_nonneg`, `sharedT_nonneg`,
    `thermal_nonneg`), so both sides evaluate to `fee 7 0 {0} ∅ 5 5 0 2 0 > 0`.
    Thus removing the outer `max 0` of `response` is genuinely justified by
    coefficient and sleeper nonnegativity rather than vanishing.
* **Downstream fit.** Directly consumed by `response_le_responseC`
  (`src/Uniform2752RetainContract.lean:71`) and matches the cell-fee
  decomposition of [RetainGrouped2752](RetainGrouped2752.md) ("Contracting the
  price"), keeping `2048^-p` in `grouped` / `groupedC`.

### 1b. `grouped_le_groupedC` (`src/Uniform2752RetainContract.lean:108`)

```lean
theorem grouped_le_groupedC (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (s : Marked) : grouped q d A D s ≤ groupedC q d A D s
```

* **Hypotheses and domains.** Zero propositional hypotheses; five data binders
  over inhabited types. For every `d : Fin 4`, `Bands.first d` (nonempty masks
  with least set bit `d`) is non-empty, of size `8, 4, 2, 1` for
  `d = 0, 1, 2, 3`. No `Sound s q` or `Accounts` premise is needed because
  `peak` starts from `max 0 (f 0) ≥ 0` (`peak_nonneg`), and `hm : m ∈ first d`
  is supplied by the outer sum over `first d`.
* **Concrete instance and non-triviality.** Take `q = 7`, `d = (0 : Fin 4)`,
  `A := fun _ _ _ _ _ _ _ => 1`, `D := fun _ _ _ _ _ => 1`, and
  `s := ⟨⟨5, 0, 0, 0⟩, 0, 0, 0⟩` (so `k = 5, i = 0, N = 2`, satisfying
  `Sound s 7`).
  * At `r = 2, n = 0, a = 0, b = 0` (`K = 5, p = 2, l = 0`) and `j = 5, c = 6, v = ∅`:
    for `m = {0} ∈ first 0`, `response 7 0 {0} ∅ 5 5 0 6 2 0 > 0` as in 1a, so
    `0 < grouped 7 0 A D s`.
  * For `m = {0, 1} ∈ first 0` at the same `(K, j, b, c, p, l) = (5, 5, 0, 6, 2, 0)`,
    `5 ≤ K` and `h = j + b = 5 ≤ 7` activate the coarse branch `feeC = feeMax`:
    `frontRow 7 0 5 {0, 1} false 2 0 = 0`, whereas `frontMax 7 0 5 .short 0 16 ≥ frontRow 7 0 5 {0} false 2 0 / factor 2 0 > 0`.
    Hence `response 7 0 {0, 1} ∅ 5 5 0 6 2 0 < responseC 7 0 {0, 1} ∅ 5 5 0 6 2 0`,
    and since all other terms satisfy `≤` with nonnegative weights (`picks ≥ 0`,
    `choose ≥ 0`, `peak ≥ 0`), `0 < grouped 7 0 A D s < groupedC 7 0 A D s`
    holds with strict inequality.
  * The installed instance used downstream is `q = t.val + 1` (`3 ≤ q ≤ 28`),
    `A := lanes shelf (2^500) (Event.width k)`, and
    `D := finalLane HistU16B8N1.catalogue (2^500)` on states `s` reachable from
    `⟨⟨i, 0, 0, 0⟩, 0, 0, 0⟩` (`1 ≤ i ≤ q`) in 7 `pairedStep` transitions.
* **Downstream fit.** Exact pointwise hypothesis `(fun s _ => grouped_le_groupedC (t.val+1) d _ _ s)`
  required by `prefix_mono` inside `groupedRow_le`
  (`src/Uniform2752RetainContract.lean:189`).

### 1c. `groupedRow_le` (`src/Uniform2752RetainContract.lean:172`)

```lean
theorem groupedRow_le (t : Fin 28) (lo : 3 ≤ t.val+1) : groupedRow t ≤ contractedRow t
```

* **Hypotheses and joint satisfiability.** One index `t : Fin 28` and one guard
  `lo : 3 ≤ t.val + 1`, jointly satisfied by all 26 active loads
  `t ∈ {⟨2, _⟩, …, ⟨27, _⟩}` (`q = t.val + 1 ∈ {3, …, 28}`). Inside the proof,
  `Accounts` is discharged unconditionally by
  `ledger allRanks HistU16B8N1.checked (0 < 2^500) (Event.width k) (t.val + 1) (by omega)`
  with no external hypothesis.
* **Concrete instance and non-triviality.** Take `t = ⟨6, by decide⟩` (`q = 7`,
  `3 ≤ 7`), or any `t = ⟨q - 1, _⟩` for `3 ≤ q ≤ 28`. On the upstream modules at
  the same commit (`Uniform2752RetainCellPrice.jointCellBound` and
  `Uniform2752RetainBridge.joint_of_cells`), `zRow t ≤ groupedRow t` is now
  unconditional for `3 ≤ t.val + 1`, and `zRow t > 0` at every active load
  (summing to `≈ 918.183 µG` across `q = 3..28`, [RetainDelta2752](RetainDelta2752.md)),
  giving `0 < zRow t ≤ groupedRow t ≤ contractedRow t`.
* **Downstream fit and numerical compatibility notes.**
  1. **Unconditional bridge from `zRow t`.** Chaining
     `joint_of_cells t lo (fun k d => jointCellBound k (t.val + 1) d)` with
     `groupedRow_le t lo` gives `zRow t ≤ contractedRow t` for all `3 ≤ t.val + 1`
     with zero open premises.
  2. **Comparison of `contractedRow t` against `B(q)` of [RetainGrouped2752](RetainGrouped2752.md).**
     Relative to `B(q)` (`q = t.val + 1`), `contractedRow t`:
     * keeps per-width scan rates `current (Event.width k) b` in steps `b = 2..6`
       rather than relaxing to `max_u current u b = current 16 b` (`≤`, tighter);
     * maximizes `frontMax q d` over `m ∈ first d` rather than over all 15
       nonempty masks (`≤`, tighter; `rearMax` is already `d`-independent because
       `sharedRaw.expand.T` ignores `d`, and `lateClass v (limitOf q h')`
       matches `capKey(h')` for all `h' ≤ q`);
     * sums `(q + 1) * p + y` over `y ∈ range (q + 1)`: on every reachable cell
       of `groupedC` from a `Sound s q` state, `K + b + p ≤ q`, so `h = j + b ≤ q`
       (activating `feeMax` whenever `5 ≤ K ∨ 6 ≤ h`) and `s + p ≤ q` (so base
       `q + 1` has no carry and terms with `y > s + p` vanish identically);
     * in `billC`, writes the `c ≥ 6` pulse terms as
       `∑_{c=6}^{j+b} peak (fun t => D v j b t c) b * responseC …` (sum of
       `t`-maxima) rather than `peak (fun t => ∑_{c=6}^{j+b} D v j b t c) b * responseC …`
       (maximum of `c`-sums, as phrased in `RetainGrouped2752.md`). Although
       `∑ max ≤ max ∑` does not hold for general nonnegative arrays, an
       exhaustive check of the installed last book
       `D = finalLane HistU16B8N1.catalogue (2^500)` (`Uniform2754WorkerThreeMenuRank.all_ranks(28)`)
       across all `0 ≤ j + b ≤ 28` and all 16 masks `v` confirms **0
       discrepancies**: the sum of `t`-maxima equals the `t`-maximum of the sum
       at every `(j, b, v)`. Consequently `contractedRow (q - 1) ≤ B(q)` holds
       at every `q = 3..28`; the downstream evaluator for deliverable **Z**
       ([LeanRemaining2752](LeanRemaining2752.md)) should simply compute the
       pulse bucket of `contractedRow` directly from `∑_{c=6}^h peak (fun t => D v j b t c) b`
       (or verify that finite equality on `D`).
  3. **Cap table update.** `Uniform2752RetainJointDefs.JointRows` still carries
     the uncontracted `918.182972 µG` (`2^71`-scaled) `zCap` list from
     [RetainJointPort2752](RetainJointPort2752.md). Because
     `∑_{q=3}^{28} contractedRow (q - 1) ≈ 1029.936 µG > 918.183 µG`, closing
     deliverable **Z** through `contractedRow` uses the revised per-load caps
     (`≤ 1029.946 µG` direct, `F = 1136 ≤ 1432` in `hM1_of_fold`), as already
     specified in `LeanRemaining2752.md` rows Z, W, and M.

---

## 2. Completeness outside the shared loss event (`e1b36d577e721506c0cc4f196248f107b1329b26`)

Both declarations live in `src/CompletenessOffLost2752.lean` (branch
`bramcohen/w10-off-lost`) in namespace `ShrincsGolf.Submission`.

### 2a. `completeness_off_lost_sum` (`src/CompletenessOffLost2752.lean:11`)

```lean
theorem completeness_off_lost_sum (s : Submission)
    (lost : SecretKey → OracleComp HashSpec Bool) (eK eT : ENNReal)
    (keygen : ∀ (h : Hash) (sk : SecretKey), evalWithAnswerFn h (lost sk) = false → ∃ pk,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk)
    (verify_sign : ∀ (h : Hash) (sk : SecretKey) (m : Message) pk sig,
      evalWithAnswerFn h (lost sk) = false →
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (s.run .sign (sk, m))).output = some sig →
      (evalWithAnswerFn h (s.run .verify (m, pk, sig))).output.isSome = true)
    (key : ∀ sk : SecretKey,
      Pr[fun b : Bool => b = true | withRandomOracle (lost sk)] ≤ eK)
    (tail : ∀ sk : SecretKey, ∑ m : Message,
      Pr[fun p => p.1 = false ∧ p.2.output = none | withRandomOracle (do
        let l ← lost sk
        let r ← s.run .sign (sk, m)
        pure (l, r))] ≤ eT)
    (budget : eK + eT ≤ FAILURE) : s.Completeness
```

* **Hypotheses and joint satisfiability.** Compared to
  `completeness_of_lost_key_run_sum` (`src/Uniform2754CompletenessLostKeyRun.lean:12`),
  `keygen` and `verify_sign` are guarded by
  `evalWithAnswerFn h (lost sk) = false`; `key`, `tail`, and `budget` are
  unchanged. All domains (`SecretKey = BitVec 256`, `Message = BitVec 256` of
  cardinality `2^256`, `Option Message` of cardinality `2^256 + 1`, and the
  finite query footprint `D : Finset Query`) are non-empty.
* **Concrete closed instance (exercising the `off_lost` relaxation).**
  * Let `q₀ : Query := ⟨0, 0#512⟩` and
    `lost₀ : SecretKey → OracleComp HashSpec Bool := fun _ => (fun w => w == 0#256) <$> HashSpec.query q₀`.
  * Let `halt0 : Riscv.Image := { code := [0x00100293#32, 0x00000073#32], data := [] }`
    (`ADDI x5, x0, 1; ECALL`, which halts in 2 cycles with `x5 = 1, x10 = 0`,
    `exit = .success`).
  * Let `s₁ : Submission` have disjoint 8-byte-aligned buffers (`sizes := ⟨0⟩`,
    `layout := ⟨0, 32, 64, 80⟩`), `s₁.image .sign := halt0`,
    `s₁.image .verify := halt0`, and `s₁.image .keygen` executing one 64-byte
    `HASH` syscall on `q₀` (`x5 = 0, x10 = 0, x11 = 64, x12 = 128`), halting with
    `exit = .success` when the 256-bit digest is nonzero and executing `EBREAK`
    (`exit = .failure`, `output = none`) when the digest is `0#256`.
  * Set `eK := 1 / 2^256` and `eT := 0`:
    * `keygen`: whenever `evalWithAnswerFn h (lost₀ sk) = false`, `h q₀ ≠ 0#256`,
      so `(evalWithAnswerFn h (s₁.run .keygen sk)).output = some (readBuffer …)`.
      (Notably, unconditional `keygen` is *false* on hashes with `h q₀ = 0#256`,
      showing that the relaxed hypothesis is strictly weaker than
      `completeness_of_lost_key_run_sum`.)
    * `verify_sign`: `s₁.run .verify` always halts with `.success`, so
      `.output.isSome = true`.
    * `key`: `Pr[= true | withRandomOracle (lost₀ sk)] = 1 / 2^256 ≤ eK`.
    * `tail`: `s₁.run .sign (sk, m)` always returns `some 0#0 ≠ none`, so every
      summand is `0` and `∑ m, 0 = 0 ≤ eT`.
    * `budget`: `1 / 2^256 + 0 ≤ 1 / 2^128 = FAILURE`.
  * **Intended target instance:** `s := Alias29.U2752.images2752`, `lost` the
    shared HT3 keygen loss event with `eK := 717 / 2^142`, and
    `eT := 1 / 2^139` (`budget : 717 / 2^142 + 1 / 2^139 = 725 / 2^142 ≤ 16384 / 2^142 = FAILURE`).
* **Non-triviality of conclusion.** `s.Completeness` asserts
  `∀ sk, 1 - 1/2^128 ≤ Pr[= true | withRandomOracle (s.everyMessageSucceeds sk)]`.
  This is non-tautological over `Submission` (for an empty-code submission
  `code := []`, `fetch = none` gives `exit = .failure` and success probability
  `0 < 1 - 1/2^128`, so `Completeness` is false; on `s₁` above, the probability
  is `1 - 1/2^256 ≥ 1 - 1/2^128`).
* **Downstream fit.** Produces the exact `ShrincsGolf.Submission.Completeness s`
  proposition required by:
  * `ShrincsGolf.Submission.not_all_le_failure` (`src/HonestOracleEagerComplement.lean:19`)
    and `Uniform2752.Machine.notAll_mean` (`src/Uniform2754IssueLogContinuation.lean:56`)
    for the all-message failure deletion step in [ReaderTop2752 §1](ReaderTop2752.md)
    (deliverable **C → R8**);
  * the `completeness` field of `ShrincsGolf.Certificate`
    (`src/ShrincsGolf/Statements.lean:71`).

### 2b. `completeness_off_lost` (`src/CompletenessOffLost2752.lean:87`)

```lean
theorem completeness_off_lost (s : Submission)
    (lost : SecretKey → OracleComp HashSpec Bool) (eK eT : ENNReal)
    (keygen : ∀ (h : Hash) (sk : SecretKey), evalWithAnswerFn h (lost sk) = false → ∃ pk,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk)
    (verify_sign : ∀ (h : Hash) (sk : SecretKey) (m : Message) pk sig,
      evalWithAnswerFn h (lost sk) = false →
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (s.run .sign (sk, m))).output = some sig →
      (evalWithAnswerFn h (s.run .verify (m, pk, sig))).output.isSome = true)
    (key : ∀ sk : SecretKey,
      Pr[fun b : Bool => b = true | withRandomOracle (lost sk)] ≤ eK)
    (tail : ∀ (sk : SecretKey) (m : Message),
      Pr[fun p => p.1 = false ∧ p.2.output = none | withRandomOracle (do
        let l ← lost sk
        let r ← s.run .sign (sk, m)
        pure (l, r))] ≤ eT)
    (budget : eK + (2 : ENNReal) ^ 256 * eT ≤ FAILURE) : s.Completeness
```

* **Hypotheses and joint satisfiability.** Specializes `completeness_off_lost_sum`
  to a uniform per-message bound `eT`, multiplying by
  `Fintype.card Message = 2^256`.
  * **Closed concrete instance (with both `eK > 0` and `eT > 0`):** Modify `s₁`
    above so `s₁.image .sign` makes two 64-byte `HASH` calls on distinct
    message-tagged blocks `(m, 1)` and `(m, 2)` and fails (`EBREAK`) iff both
    256-bit answers equal `0#256`, halting with `.success` otherwise. With
    `lost₀` as in 2a, `eK := 1 / 2^256 > 0`, and `eT := 1 / 2^512 > 0`, every
    hypothesis holds (`budget : 1 / 2^256 + 2^256 * (1 / 2^512) = 1 / 2^255 ≤ 1 / 2^128 = FAILURE`),
    while unconditional `keygen` remains false on `h q₀ = 0#256`.
  * **Intended target instance (`images2752`):** `s := Alias29.U2752.images2752`,
    `eK := 717 / 2^142`, `eT := 1 / 2^395`, where
    `717 / 2^142 + 2^256 * (1 / 2^395) = 725 / 2^142 ≤ FAILURE`
    (`Alias29.U2752.key_direct` and `ShrincsGolf.Submission.frames_only_budget`).
* **Non-triviality and definitional seam check.**
  * Conclusion `s.Completeness` is non-trivial as in 2a.
  * The joint computation `(do let l ← lost sk; let r ← s.run .sign (sk, m); pure (l, r))`
    in `tail` is definitionally equal (`rfl`) to
    `Alias29.Contest.CostBound.joint (lost sk) (s.run .sign (sk, m))`
    (`src/HonestSignCutoff.lean:52`) and to
    `Alias29.Contest.withKeyEvent (lost sk) (s.run .sign (sk, m))`
    (`src/HonestPointwise.lean:16`). Thus
    `Uniform2752.GiveUp.JointSeamAvg.tail_all`
    (`src/Uniform2752JointSeamAvg.lean:69`) matches the `tail` binder directly
    with no adapter lemma.
* **Downstream fit.** Discharges deliverable **C** (`images2752.Completeness`)
  for `images2752.Security` without waiting on the compression-moment and
  full-termination witnesses (`KeyEvidence`, `SignEvidence`, `AverageEvidence`)
  required only by the outer `Certificate`.
