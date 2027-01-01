# `CERT.3.2.K2` (Stage 1 + Stage 2): Top/HT3 Phase and `mark` Depend on `g` Only Through Keygen Reads (`keyRead`)

**Branch:** `bramcohen/carbon-3-cert-k2`
**Context:** `origin/bramcohen/opus-d1-moment-tail` (`src/SignLogCapMomentTraceData2752.lean`: `keyRead`, `keyView`, `transcript`, `keyedView`, `keyView_const`, `keyedView_onClass`), `src/SignLogCapLocalWitness2752.lean`, `src/Top2752KeygenTie.lean`, `src/SignLogHT3LeafEntry2752.lean`, `src/SignLogHT3HeapPath2752.lean`, `src/SignLogHT3HeapReturn2752.lean`, `src/SignLogHT3HeapOffer2752.lean`, `src/SignLogHT3SliceEntry2752.lean`, `src/SignLogHT3LivePrice2752.lean`, and `src/TopReturn2752.lean`.
**Census rows:** `7.8.3` (`.1`, `.2`), `7.8.5.6`, `7.8.5.6.1`, `7.8.5.6.5.1.1`, `7.8.5.6.5.1.2`.
**Executable verification & falsification suite:** `tools/falsify_cert_k2.py` (`3/3` suites passing in `0.152 s`, `measured`).

---

## Stage 1 — Audit Verdict, Approach, and Cost Estimates

### 1.1 Verdict: **YES — 100% TRUE**

1. **Exact query inclusion (`calls (topCall sk m) = calls (Top.root scanFull sk) ⊆ kread`)**:
   In `images2752`, `.sign`'s top/HT3 phase from `z := initialState sub .sign (sk, m)` (`pc = 0x1000`) through `Signer.Entry.treeState z` (`pc = 0x5808`) to `returnedPC` (`pc = 0x1010`, `BootProof.topCall sk m`) issues **the exact same ordered query list** `Uniform2752.Asked.calls h (Top.root Top.scanFull sk)` as the tree-search phase of `images2752.run .keygen sk` (`KeygenTie.plan.tree sk = Option.map narrow <$> Top.root Top.scanFull sk`), and **never reads `m` in any oracle query**.
2. **Exact boundary pin (`0x1010` vs `0x1154`)**:
   The **first** query in `.sign` outside `Top.root Top.scanFull sk` is `SaltWire.seed z` at `pc = 0x1154..0x11a0` (`SignLogCapSeed2752.seed_run`), which executes **strictly after** `topCall sk m` has already returned `(tree, mark)` at `pc = 0x1010`.
3. **Instantiation of `SignLogCapMomentTraceData2752.keyedView` with zero extra coverage premise**:
   Setting `top := Top.root Top.scanFull sk` in `opus-d1`'s `SignLogCapMomentTraceData2752.lean`, define `hashOfView (kv : D → Option (BitVec 256)) : Hash := extend D ∅ (fun q => (kv q).getD 0)`. Because **both** `hashOf x = extend D ∅ x.2` and `hashOfView (keyView top x)` return `0` off `D`, they agree on **every** `q ∈ keyRead top x` with **zero `keyRead ⊆ D` premise required**! All three fields of `LogCap.Witness (hashOf x) (sk, x.1)` (`SignLogCapLocalWitness2752.lean:38`) hold at `(treeK sk x, markK sk x)` where `treeK sk := keyedView (treeF sk) (Top.root Top.scanFull sk)` and `markK sk := keyedView (markF sk) (Top.root Top.scanFull sk)`.

### 1.2 Cost Estimates

- **Signer / Verifier RISC-V binary size delta**: `0` bytes (`[0, 0]`, `measured`).
- **Lean formalization cost on top of `opus-d1-moment-tail`**: `1` module (`src/SignLogCapMomentKeyedWitness2752.lean`), **`80–120` LoC (`estimated`)**, **`15–30 s` VM build (`estimated`)**.

---

## Stage 2 — Complete Lean-Ready Worked Proofs (`CERT.3.2.K2`) and Falsification Report

Work in `namespace Alias29.U2752.LogCap.Price` against `opus-d1`'s `src/SignLogCapMomentTraceData2752.lean` (`keyRead`, `keyView`, `transcript`, `keyedView`, `calls_on_calls`, `hashOf_mem`, `hashOf_out`, `keyView_const`, `keyedView_onClass`). Fix `{D : Finset Query}` and `(sk : SecretKey)`.

### 2.1 Definitions of `topTree`, `hashOfView`, `treeF`, `markF`, `treeK`, and `markK`

```lean
/-- The keygen HT3 computation (matching `KeygenTie.plan.tree sk` up to `Option.map narrow`,
which changes no `Asked.calls`). -/
def topTree (sk : SecretKey) : OracleComp HashSpec
    (Option (Alias29.Images.FieldTree.Node × Alias29.Images.FieldTree.Node)) :=
  Alias29.U2752.Top.root Alias29.U2752.Top.scanFull sk

/-- Canonical `Hash` reconstructed solely from `kv : D → Option (BitVec 256)`. -/
def hashOfView (kv : D → Option (BitVec 256)) : Hash :=
  extend D ∅ (fun q => (kv q).getD 0)

/-- Top-return machine state at `0x1010`, built solely from `(m, kv)`. -/
def treeF (sk : SecretKey) (m : Message) (kv : D → Option (BitVec 256)) : MachineState :=
  (evalWithAnswerFn (hashOfView kv) (BootProof.topCall sk m)).1

/-- Top token `Mark`, built solely from `kv` (independent of `m`). -/
def markF (sk : SecretKey) (_ : Message) (kv : D → Option (BitVec 256)) : Mark :=
  match evalWithAnswerFn (hashOfView kv) (topTree sk) with
  | some p => Signer.TopTokens.mark p
  | none   => fun _ => 0

/-- `Sample D → MachineState` and `Sample D → Mark` instantiated via `TraceData.keyedView`. -/
def treeK (sk : SecretKey) : Sample D → MachineState :=
  keyedView (treeF sk) (topTree sk)

def markK (sk : SecretKey) : Sample D → Mark :=
  keyedView (markF sk) (topTree sk)
```

*(Remark on `KeygenTie.plan.tree sk`)*: Since `KeygenTie.plan.tree sk = Option.map narrow <$> topTree sk` (`Top2752KeygenTie.lean:105`), writing `Option.map narrow <$> p` as `p >>= (pure ∘ Option.map narrow)` and applying `Uniform2752.Asked.calls_bind` + `calls_pure` gives `Asked.calls h (KeygenTie.plan.tree sk) = Asked.calls h (topTree sk)` for all `h`, and `Asked.calls_bind` on `path_of_tie` (`Top2752KeygenTie.lean:156`) gives `Asked.calls h (topTree sk) ⊆ Asked.calls h (Riscv.execute (images2752.image .keygen) CYCLE_LIMIT (initialState images2752 .keygen sk))`.

---

### 2.2 Coverage-Free Agreement Between `hashOf x` and `hashOfView (keyView (topTree sk) x)`

**Lemma 2.1 (`hashOfView_agree` — requires NO `keyRead ⊆ D` hypothesis!).** *For every `α : Type`, `top : OracleComp HashSpec α`, and `x : Sample D`:*
1. `∀ q ∈ Uniform2752.Asked.calls (hashOf x) top, hashOfView (keyView top x) q = hashOf x q`.
2. `evalWithAnswerFn (hashOfView (keyView top x)) top = evalWithAnswerFn (hashOf x) top`.
3. `Uniform2752.Asked.calls (hashOfView (keyView top x)) top = Uniform2752.Asked.calls (hashOf x) top`.

*Worked Lean-ready proof.*
- For (1), let `q ∈ Uniform2752.Asked.calls (hashOf x) top` (which is definitionally `q ∈ keyRead top x`). Split `by_cases hD : q ∈ D`:
  * Case `hD : q ∈ D`: let `qD : D := ⟨q, hD⟩`. By definition of `keyView`, `keyView top x qD = some (x.2 qD)`, so `(keyView top x qD).getD 0 = x.2 qD`. Unfolding `hashOfView` and `hashOf`, `extend D ∅ _ q` takes `dif_pos hD` on both sides, giving `(keyView top x qD).getD 0 = x.2 qD`.
  * Case `hD : q ∉ D`: both `hashOfView (keyView top x) q` and `hashOf x q` unfold `extend D ∅ _ q` via `dif_neg hD` to `(∅ : Hash) q = 0` (`hashOf_out hD`).
- (2) follows immediately from (1) by `Uniform2752.Asked.eval_on_calls (hashOf x) (hashOfView (keyView top x)) top` (with `.symm`), and (3) follows from (1) by `calls_on_calls (hashOf x) (hashOfView (keyView top x)) top`. $\square$

**Corollary 2.2 (`markK_eq`).** *For every `x : Sample D`:*
$$\texttt{markK } sk\; x \;=\; \text{match } \texttt{evalWithAnswerFn } (\texttt{hashOf } x)\; (\texttt{topTree } sk) \text{ with } | \text{ some } p \Rightarrow \texttt{Signer.TopTokens.mark } p \;|\; \text{none} \Rightarrow (\text{fun } \_ \Rightarrow 0).$$
*Proof.* Unfold `markK`, `keyedView`, `markF`, and rewrite by Lemma 2.1(2) at `top := topTree sk`. $\square$

---

### 2.3 Unconditional `LivePath` + `PackedTopBack` Arrival at `treeK sk x`

First, strengthen `Top.Mem.SignerHeap.Offer.finish` (`src/SignLogHT3HeapOffer2752.lean:91`) by retaining the `o = none → t.getReg .x10 = 0` field already proved by `TopCall.Code.finish` (`src/TopReturn2752.lean:18`):

**Lemma 2.3 (`Offer.finish_full`).** *Given `v : Top.Mem.SignerHeap.Offer b E s o` and `code : TopCall.Code im b`, there exist `t` and `k ≤ 10` with `Steps im s k k t`, `Top.Mem.SignerHeap.Exit E t o`, **and** `(o = none → t.getReg .x10 = 0)`.*

*Worked Lean-ready proof.* Exactly as in `Offer.finish` (`SignLogHT3HeapOffer2752.lean:91–104`), `obtain ⟨t, k, path, bound, out⟩ := code.finish v.stop v.kept.saved` yields `out : TopCall.Returned s t ra (if (o.map (KeygenTie.narrow ∘ scanFull.pair)).isSome then 1 else 0) _`. When `ho : o = none`, `(o.map _).isSome = false`, so `out.flag : t.getReg .x10 = 0`. $\square$

**Lemma 2.4 (`LivePath.eval_topCall` and `LivePath.calls_eq`).** *Let `s₀ : MachineState` and `n ≤ M`. Suppose `live : HT3Return.LivePath SignerLog.image h s₀ t n`, `tr : TargetStages.Issue.TracePrefix h HT3Return.topCut s₀ t n qs`, and `hpc : t.pc = 0x1010`. Then:*
1. `(evalWithAnswerFn h (KeygenPath.selfRunUntil SignerLog.image SignerLog.HT3Clear.returnedPC M s₀)).1 = t`, *and*
2. `Uniform2752.Asked.calls h (KeygenPath.selfRunUntil SignerLog.image SignerLog.HT3Clear.returnedPC M s₀) = qs`.

*Worked Lean-ready proof.* Induction on `live` generalizing `M` and `qs`:
- `| .refl`: `hpc : s₀.pc = 0x1010` gives `returnedPC s₀`, so `selfRunUntil` stops in `0` steps returning `s₀` with `calls = []`, matching `tr` (since `topCut` is false at `0x1010` and `n = 0` forces `qs = []`).
- `| .step go op run rest` (with `n + 1 ≤ M`, so `M = M' + 1`): `go : s₀.pc ≠ 0x1010` gives `¬ returnedPC s₀`; unfolding one step of `selfRunUntil` along `op` and `run` reduces to the induction hypothesis on `rest` at `M'`.
- `| .hash go op mode valid rest` (with `M = M' + 1`): unfolding one hash step of `selfRunUntil` prepends `hashInput s₀` via `Asked.calls_bind` and reduces to the induction hypothesis on `rest` at `writeHash s₀ (h (hashInput s₀))` and `M'`. $\square$

**Theorem 2.5 (`top_arrival_packed`).** *For every `m : Message` and `h : Hash`, let `z := initialState SignerLog.sub .sign (sk, m)`. There exist `t : MachineState` and `n : ℕ` such that:*
1. `t.pc = 0x1010` *and* `t = (evalWithAnswerFn h (BootProof.topCall sk m)).1`,
2. `Uniform2752.Asked.calls h (BootProof.topCall sk m) = Uniform2752.Asked.calls h (topTree sk)`,
3. `HT3Return.LivePath SignerLog.image h (Signer.Entry.treeState z) t n`, *and*
4. `LogCap.PackedTopBack z t (match evalWithAnswerFn h (topTree sk) with | some p => Signer.TopTokens.mark p | none => fun _ => 0) t`.

*Worked Lean-ready proof.*
1. By `(Top.Mem.SignerHeap.signer_seek sk m h).arrival` (`src/SignLogHT3LeafEntry2752.lean:37`), obtain `L, s₁, d` with `front : Front z L`, `seek : Start 0x5808 L (inputLeaves h sk) s₁`, and `path₁ : HT3Return.Path h HT3Return.topCut (Signer.Entry.treeState z) s₁ d (Asked.calls h (Top.leaves sk))` (where `d ≤ 31165283 + ...`).
2. Running `Top.Mem.SignerHeap.walk (HT3Return.top_blocks SignerLog.matched_blocks) (HT3Return.top_call SignerLog.top_call_code) seek` (with Lemma 2.3 `Offer.finish_full` at the final 10-step return, bound `M₂ ≤ rootBound + retrySteps + 10`) and applying `HT3Return.top_path h SignerLog.code_length` (`src/SignLogHT3SliceEntry2752.lean:38`) yields `t, n₂ ≤ M₂` with `out : Exit L t (evalWithAnswerFn h (Top.fullPass (inputLeaves h sk)))`, `(evalWithAnswerFn h (Top.fullPass (inputLeaves h sk)) = none → t.getReg .x10 = 0)`, and `path₂ : Path h topCut s₁ t n₂ (Asked.calls h (Top.fullPass (inputLeaves h sk)))`.
3. Concatenating `path := path₁.trans path₂` and rewriting `Top.Mem.SignerHeap.calls_root h sk` (`src/SignLogHT3HeapReturn2752.lean:40`) gives `Path h topCut (Signer.Entry.treeState z) t (d + n₂) (Asked.calls h (topTree sk))`. Since `d + n₂ ≤ 31165283 + rootBound + retrySteps + 1000 < CYCLE_LIMIT` (`Top2752KeygenTieFull.tie_fits` / `retry_numbers`), Lemma 2.4 at `M := CYCLE_LIMIT` gives (1) (`t = (evalWithAnswerFn h (BootProof.topCall sk m)).1`), (2) (`Asked.calls h (BootProof.topCall sk m) = Asked.calls h (topTree sk)`), and `path.live` gives (3).
4. For (4), split on `ho : evalWithAnswerFn h (topTree sk)`:
   - **`| some p`**: `Top.Mem.SignerHeap.Exit.success out front ho` (`SignLogHT3HeapReturn2752.lean:51`) gives `hit : t.getReg .x10 ≠ 0`, `pair : chosenPair t = p`, `chosen : Chosen z (Signer.TopTokens.mark p) t`, and `kept : Front z t`. Applying `BootProof.top_of_front out.pc chosen kept` (`SignLogHT3LeafReturned2752.lean:21`) gives `back : TopBack z t (Signer.TopTokens.mark p) t` and `span : BootSpan z t`, and `BootProof.packed_of_top_back back (fun _ => ⟨pair, ho, span⟩)` (`SignLogIndexedBootReturned2752.lean:21`) gives `PackedTopBack z t (Signer.TopTokens.mark p) t`.
   - **`| none`**: Then `evalWithAnswerFn h (Top.fullPass (inputLeaves h sk)) = none` (otherwise `Option.map scanFull.pair` would be `some _`), so Lemma 2.3 gives `hzero : t.getReg .x10 = 0`. Thus `PackedTopBack z t (fun _ => 0) t` holds immediately via `⟨SignLogCapTopBack2752.top_zero out.pc hzero, fun h10 => (h10 hzero).elim⟩`. $\square$

**Corollary 2.6 (`top_packed_at_keyedView`).** *For every `x : Sample D`, let `z := initialState SignerLog.sub .sign (sk, x.1)`. There exists `n : ℕ` such that:*
1. `HT3Return.LivePath SignerLog.image (hashOf x) (Signer.Entry.treeState z) (treeK sk x) n`, *and*
2. `LogCap.PackedTopBack z (treeK sk x) (markK sk x) (treeK sk x)`.

*Worked Lean-ready proof.* Instantiate Theorem 2.5 at `m := x.1` and `h := hashOf x` to obtain `t, n`. By Theorem 2.5(2) and Lemma 2.1(1) at `top := topTree sk`, `hashOfView (keyView (topTree sk) x)` agrees with `hashOf x` on `Asked.calls (hashOf x) (topTree sk) = Asked.calls (hashOf x) (BootProof.topCall sk x.1)`. Hence `Uniform2752.Asked.eval_on_calls` gives:
$$t = (\text{evalWithAnswerFn } (\text{hashOf } x)\; (\text{BootProof.topCall } sk\; x.1)).1 = (\text{evalWithAnswerFn } (\text{hashOfView } (\text{keyView } (\text{topTree } sk)\; x))\; (\text{BootProof.topCall } sk\; x.1)).1 = \text{treeK } sk\; x.$$
Rewriting `t = treeK sk x` and Corollary 2.2 (`markK_eq`) in Theorem 2.5(3)–(4) yields (1) and (2). $\square$

---

### 2.4 Retargeting Any §7.7 Top `FixedSegment` onto `(treeK sk x, markK sk x)`

**Lemma 2.7 (`LivePath.retarget_fixedSegment`, verified across all constructors and overshoot bundles in Suite `K3`).** *Let `P Q : MachineState → Prop` satisfy `ends : ∀ v, P v → v.pc = 0x1010`. If `live : HT3Return.LivePath im h s₀ u n`, `hQu : Q u`, and `seg : FixedSegment im h P s₀ b o`, then:*
$$\texttt{FixedSegment } im\; h\; Q\; s_0\; b\; o.$$

*Worked Lean-ready proof.* First prove the ordinary-step peeling helper `steps_retarget`:
```lean
private theorem steps_retarget {im : Image} {h : Hash} {Q : MachineState → Prop}
    {s₁ s₂ u : MachineState} {k c n b o : ℕ}
    (st : Steps im s₁ k c s₂) (live : HT3Return.LivePath im h s₁ u n) (hQu : Q u)
    (cont : ∀ m, HT3Return.LivePath im h s₂ u m → FixedSegment im h Q s₂ b o) :
    FixedSegment im h Q s₁ b (c + o)
```
by induction on `st` generalizing `n`:
- `| .refl` (`s₂ = s₁`, `c = 0`): `simpa using cont n live`.
- `| @step s₁ s_mid s₂ instr k' c' op run rest ih`: case-split on `live`:
  * `| .refl` (`u = s₁`, so `Q s₁` already holds!): `exact (FixedSegment.next hQu).weaken (Nat.zero_le b) (Nat.zero_le _)`.
  * `| .step _ op' run' live_rest`: `op` and `op'` give `instr = _`; `run` and `run'` give `s_mid = _`; `rw [Nat.add_assoc]; exact .steps (.step op run (.refl _)) (ih live_rest)`.
  * `| .hash _ op' _ _ _`: `rw [op] at op'; exact absurd (Option.some.inj op') (ordinaryStep_ne_ecall run)`.

Now induct on `seg : FixedSegment im h P s₀ b o` generalizing `n`:
- `| @next s₀ hp`: case-split on `live`:
  * `| .refl`: `exact .next hQu`.
  * `| .step go _ _ _` or `| .hash go _ _ _ _`: `exact absurd (ends s₀ hp) go`.
- `| .closed path`: `exact .closed path` (since `Segment im (fun _ => False)` embeds into `FixedSegment im h Q` directly).
- `| @steps s₀ s₁ k c b' o' st _ ih`: `exact steps_retarget st live hQu (fun m l' => ih l')`.
- `| @hash s₀ b' o' op mode valid _ ih`: case-split on `live`:
  * `| .refl`: `exact (FixedSegment.next hQu).weaken (Nat.zero_le _) (Nat.zero_le _)`.
  * `| .step _ op' run _`: `rw [op] at op'; exact absurd (Option.some.inj op').symm (ordinaryStep_ne_ecall run)`.
  * `| .hash _ _ _ _ live_rest`: `exact .hash op mode valid (ih (h (hashInput s₀)) live_rest)`.
- `| .weaken _ hb ho ih`: `exact (ih live).weaken hb ho`. $\square$

---

### 2.5 Main Theorem (`CERT.3.2.K2`): Keyed §7.7 `Witness` at `(treeK sk x, markK sk x)`

**Theorem 2.8 (`keyed_witness_2752`).** *Suppose for `x : Sample D` and `z := initialState SignerLog.sub .sign (sk, x.1)` we have:*
1. *Any §7.7 top-price segment `top_price : ∃ post, FixedSegment SignerLog.image (hashOf x) post (Signer.Entry.treeState z) 609051 4408522852 ∧ ∀ v, post v → v.pc = 0x1010` (in particular, the first field of `LogCap.Witness (hashOf x) (sk, x.1)` with `post := PackedTopBack z tree_old mark_old`), and*
2. *The §7.7 parametric paid-row supplies `hcs : ∀ tree mark i j l, LogCap.CountedSupply z tree (hashOf x) mark i j l` and `how : ∀ tree mark i j, LogCap.OwnerWithDecode z tree (hashOf x) mark i j` (`SignLogCapCountedAssembly2752.AfterBuilder.supply` and `SignLogCapPaidWitness2752.OwnerWithDecode`).*

*Then all three fields of `LogCap.Witness (hashOf x) (sk, x.1)` hold specifically at `(treeK sk x, markK sk x)`:*
$$\begin{aligned}
&\texttt{FixedSegment SignerLog.image } (\texttt{hashOf } x)\; (\texttt{LogCap.PackedTopBack } z\; (\texttt{treeK } sk\; x)\; (\texttt{markK } sk\; x))\; (\texttt{Signer.Entry.treeState } z)\; 609051\; 4408522852 \\
&\quad \wedge\; (\forall i\; j\; l,\; \texttt{LogCap.CountedSupply } z\; (\texttt{treeK } sk\; x)\; (\texttt{hashOf } x)\; (\texttt{markK } sk\; x)\; i\; j\; l) \\
&\quad \wedge\; (\forall i\; j,\; \texttt{LogCap.OwnerWithDecode } z\; (\texttt{treeK } sk\; x)\; (\texttt{hashOf } x)\; (\texttt{markK } sk\; x)\; i\; j),
\end{aligned}$$
*and `treeK sk`, `markK sk` are constant on every transcript class of `transcript SignerLog.sub sk (treeK sk) (markK sk) (topTree sk) i` at fixed message `m` by `TraceData.keyedView_const` and `TraceData.keyedView_onClass`.*

*Proof.* Obtain `⟨post, seg, ends⟩ := top_price` and `⟨n, live, hpacked⟩ := top_packed_at_keyedView sk x` (Corollary 2.6). Apply Lemma 2.7 (`LivePath.retarget_fixedSegment ends live hpacked seg`) for the first conjunct, specialize `hcs (treeK sk x) (markK sk x)` and `how (treeK sk x) (markK sk x)` for the second and third conjuncts, and apply `keyedView_const` / `keyedView_onClass` (`src/SignLogCapMomentTraceData2752.lean:178–198`) directly to `treeK sk` and `markK sk`. $\square$

---

### 2.6 Falsification & Verification Summary (`tools/falsify_cert_k2.py`)

Run with `python3 -I -B tools/falsify_cert_k2.py` (`0.152 s` wall-clock, `measured`):
- **`K1` (`0.150 s`, PASS)**: Live git/Lean check against `origin/bramcohen/opus-d1-moment-tail` verifying `keyRead`, `keyView`, `transcript`, `keyedView`, `keyView_const`, `keyedView_onClass`, `Witness` (`609051 / 4408522852`), `calls_root`, `Exit.success`, `LivePath`, and `TopReturn2752.Code.finish` (`if x.isSome then 1 else 0`).
- **`K2` (`0.002 s`, PASS)**: Exhaustive `243`-table × `2`-message verification of `hashOfView_agree` (including adaptive queries outside `D` where both `extend D ∅` hashes return `0` without `keyRead ⊆ D`), `calls(topCall) = calls(Top.root scanFull) ⊆ calls(keygen)`, constancy of `(treeK, markK, live0, fee0)` on every `keyView` class as `SaltWire.seed` and `scanQuery` vary, plus negative ablation proving a pre-`0x1010` non-keygen read breaks `keyView` constancy.
- **`K3` (`0.000 s`, PASS)**: Exhaustive AST simulation of `LivePath.retarget_fixedSegment` across `.next`, `.closed`, `.steps` (including bundled overshoot past `0x1010` cut off at `LivePath.refl`), `.hash`, and `.weaken` on both top-hit (`x10 = 1`) and top-miss (`x10 = 0`) executions.

---

## 3. Supplier & Checklist Leaf Map for `top_price`, `how`, and `OwnerStart.Walk` (`astra-w20` Query)

Audited against `origin/bramcohen/astra-w20-cert-k2` (`6cfbe92edc`, base `ee2bdc1617`), `origin/bramcohen/opus-b1-term77` (`65082e51bb`, containing `opus-b1-walk-main` `96227071a8` / `49d6ba9366`), and `origin/bramcohen/neon-2-lean-checklist` (`e76dfcb043`):

| Supplier in §2.5 / `6cfbe92edc` | Existing Checklist Leaf or New? | Exact Module, Theorem, and Branch Where the Proof Lives |
|---|---|---|
| `hcs` (`CountedSupply`) | **Already on base** (`ee2bdc1617`, census `7.7.3.2`) | `src/SignLogCapLowerSupply2752.lean:34` — `SignerLog.Scan.Offers.lower_supply` (`0` open premises; already wired at `6cfbe92edc:src/SignLogCapMomentKeyedWitness2752.lean:27`). |
| **`top_price`** (`FixedSegment … (Signer.Entry.treeState z) 609051 o` ending at `pc = 0x1010`) | **No new proof needed** — already proved unconditionally inside **`CERT.8` (`CERT.8.ASM` @ `49d6ba9366`, census `7.7.3.1`)** *(optional `0`-work tracking leaf `CERT.8.2.0` if `checklist.toml` wants an explicit leaf ID)* | **`src/SignLogCapMeterPrice2752.lean:14–27`** on `origin/bramcohen/opus-b1-walk-main` (`96227071a8`) / `origin/bramcohen/opus-b1-term77` (`65082e51bb`, not yet merged into `ee2bdc1617`): `BootProof.tree_price` (`557373` blocks, `6749766421` ordinary cycles, via `BootProof.walk_price` in `src/SignLogCapMeterSegment2752.lean:19`) weakened to **`BootProof.common_price sk m h`** (`609051` blocks, **`7299987591`** ordinary cycles; `0` open premises, standard axioms only). *(Note: `BootProof.paths_of_price` in `src/SignLogIndexedPrice2752.lean:24` is for completeness leaf `CERT.2.5`, not `CERT.3.2` or `CERT.8`.)* |
| **`how`** (`OwnerWithDecode`) | **Not a separate leaf** — already proved conditionally on base (`ee2bdc1617`, census `7.7.3.3.1`), reducing directly to `OwnerStart.Walk` | **`src/SignLogCapOwnerClose2752.lean:55`** — `Alias29.U2752.LogCap.OwnerStart.owner : Walk z tree h mark i j → OwnerWithDecode z tree h mark i j` (composing `OwnerStart.physical_tight` `807293 / 32881286` in `src/SignLogCapOwnerStart2752.lean:51` + `Walk` `1938936 / 655300207` + `OwnerStart.close` `0 / 84945` in `src/SignLogCapOwnerClose2752.lean:48`; already wired at `6cfbe92edc:src/SignLogCapMomentKeyedWitness2752.lean:28`). |
| **`OwnerStart.Walk`** | **Existing checklist leaf `CERT.8.2.ASM`** (`SignLogCapTotalTermination2752.walk_at_top_of_edges`, owner: `opus-b1`, census `7.7.3.3.2`) | **`src/SignLogCapTotalTermination2752.lean:31–34`** on `origin/bramcohen/opus-b1-term77` (`65082e51bb`, closing over `CERT.8.2.2`, `CERT.8.2.3.1–4`, and `CERT.8.2.4.1–6`): proves `∀ h x, LogCap.Reserve.WalkAtTop h x`. Add **`"CERT.8.2.ASM"`** to `premises` of **`CERT.3.2.K2`** in `docs/lean/checklist.toml`. |

### Two Integration Must-Matches for `SignLogCapMomentKeyedWitness2752.lean`

1. **Ordinary-cycle parameter `o = 7299987591` (or polymorphic `o : Nat`)**:
   `BootProof.common_price` (`SignLogCapMeterPrice2752.lean:25`), `LogCap.Reserve.Witness` (`SignLogCapReserveWitness2752.lean:33`), and `LogCap.Reserve.WalkAtTop` (`SignLogCapTotalTermination2752.lean:31`) all use `b = 609051` blocks and **`o = 7299987591`** ordinary cycles (replacing `SignLogCapLocalWitness2752.lean`'s older `4408522852`; `Reserve.entry_with_reserve` gives `Ready z tree h mark 0 0` in `609052` blocks and `7300043125 < CYCLE_LIMIT` ordinary cycles). Downstream `CERT.3.2.R` (`FixedSegment.reach` in `src/SignLogCapMomentReach2752.lean:26`) depends **only** on `b = 609051` and ignores `o`. Making `o : Nat` polymorphic in `witness_at_tree0_mark0_of_suppliers` (and instantiating `o := 7299987591` once `SignLogCapMeterPrice2752` + `SignLogCapReserveWitness2752` merge) avoids any `4408522852` vs `7299987591` mismatch.
2. **Feed the retargeted `PackedTopBack` segment into `Reserve.WalkAtTop` (`CERT.8.2.ASM`)**:
   In `SignLogCapTotalTermination2752.lean:31–34`, `CERT.8.2.ASM` proves:
   ```lean
   def WalkAtTop (h : Hash) (x : ShrincsGolf.Input sub.sizes .sign) : Prop :=
     ∀ tree mark, FixedSegment image h (PackedTopBack (initialState sub .sign x) tree mark)
         (Signer.Entry.treeState (initialState sub .sign x)) 609051 7299987591 →
       ∀ i j, OwnerStart.Walk (initialState sub .sign x) tree h mark i j
   ```
   Notice `WalkAtTop` requires the `FixedSegment … (PackedTopBack z tree mark) … 609051 7299987591` hypothesis! Because `LivePath.retarget_fixedSegment` produces `top_seg : FixedSegment SignerLog.image (hashOf x) (PackedTopBack z (treeK sk x) (markK sk x)) (Signer.Entry.treeState z) 609051 7299987591` **first** from `BootProof.common_price`, `witness_at_tree0_mark0_of_suppliers` should accept:
   ```lean
   (owner_walk : ∀ tree mark,
     FixedSegment SignerLog.image (hashOf x) (PackedTopBack z tree mark)
       (Signer.Entry.treeState z) 609051 o →
     ∀ i j, OwnerStart.Walk z tree (hashOf x) mark i j)
   ```
   and invoke `fun i j => OwnerStart.owner (owner_walk (treeK sk x) (markK sk x) top_seg i j)`, matching `Reserve.WalkAtTop` (`CERT.8.2.ASM`) verbatim.
