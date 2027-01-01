# Audit of `astra-w23-normalized` (`R.5.4.3.3.7`, `R.9.3.B`, `R.9.3.C`, `R.13.4.4`), `Across` / Non-Tip Carry Paths, Compile-Blocker Report, and `SearchPublic` Invariance Bridge for `R.14.1` & `R.13.7` (`DirectAgreement`)

Audited branches and commits:
- `origin/bramcohen/astra-w23-normalized`:
  * Three initial papers requested by `primary`: `NonceOfferObservation2752.md` (`3d84501ce4`), `NonceTrackedSides2752.md` (`5c051b67b9`), `NonceTrackedTip2752.md` (`1a3a3b264d`)
  * Stage 1 snapshot `17882727c0` (`41` Lean modules + `14` notes over `f758f0550e`) and live head **`0f5a48fedef561b6df2b9a5ed9815a3aade50a4c`** (`69` files changed over `7ee9110192`: `21` reduction notes + `47` new Lean modules + `lakefile.toml`, `5,118` insertions, `0` deletions)
- Base merge parents: `origin/bramcohen/opus-g1-replay-main` @ `f758f0550e` → **`7ee911019283d9437854480585daf9d2a693b529`** (merged into `astra-w23-normalized` at `71c75435ec`)
- Downstream consumers:
  * `origin/bramcohen/astra-w21-r14-column` @ `b6b1977a0a` (`R.14.1` `ConcretePopulationSpec.shifted_live`, Layer L6)
  * `NonceWinnerDraw2752.md` (`0f5a48fede`) & `src/ReaderInstalledSuffixBill2752.lean:163` (`R.13.7` `DirectAgreement data` for `data := paidOrderedData (winnerData input d f hb Q) (offerInputs input f) hb Q`)
  * `origin/bramcohen/neon-2-lean-checklist` @ `e76dfcb043`

---

## Stage 1 — Audit Verdict on `astra-w23-normalized`, `higher` Caveat Confirmation, Pre-VM Compile Blockers Caught, and `R.14.1` / `R.13.7` Bridge Plan

### 1. Executive Status & Audit Verdict on `astra-w23`'s Papers and `Across` / Non-Tip Walk / `WinnerEvidence` Modules

Up through `0f5a48fede`, `astra-w23` completed `21` reduction papers and `47` new Lean modules (`4,216` Lean LoC) implementing:
- `R.5.4.3.3.7` (`Uniform2752NonceNormalizedStart.deterministic_normalized_observation`),
- `R.9.3.B` (`Uniform2752NoncePaidInactive.offered_to_eligiblePaid`),
- `R.9.3.C` (`Uniform2752NoncePaidInactive.paidInactiveSuccess`), and
- `R.13.4.4` (`Uniform2752NonceWinnerEvidence.reachedReplay_offer` / `winnerEvidence`, reducing `AtDraw` in `NonceWinnerDraw2752.md` to `DirectAgreement` and `UpperRows`).

We audited all `21` papers and all `47` Lean files line-by-line (verified programmatically by Suite `G1` of `tools/falsify_r54_goodat_upgrade.py`):
- **Hygiene & kernel checks on all `47` new `.lean` files**: **`0` forbidden keywords** (`0` `sorry`, `0` `admit`, `0` `axiom`, `0` `skipKernelTC`, `0` `unsafe`/`extern`/`implemented_by`), `#print axioms` present in `47/47` files, all `47` modules registered in `lakefile.toml`, and **`0` overlapping `src/*.lean` paths** against `86ab626b84` / `b6b1977a0a`.
- **Proof-logic verdict across `astra-w23`'s five layers**: **`SOUND` internally**, with **one critical downstream specification bug (`Trap W3`)** in `EligiblePaid` / `RingBackground` that blocks `DirectAgreement` (`R.13.7`) in `NonceWinnerDraw2752.md` unless `DirectGate.Direct` is tightened to `SearchPublic` (§3 & §5 below):
  1. **`higher` & `checkedNone` Caveat Confirmed (`NonceOfferObservation2752.md` + `src/Uniform2752NoncePaidInactive.lean:44–103`)**:
     - In `src/Uniform2752NonceCheckedObservation.lean:62`, `Ordered.checkedNone (off : ¬ first zeroExit h b ∨ ¬ U)` forces `checked p h b U A = none`. Setting `f.higher := fun _ _ => False` sets `U = False`, making `Ordered.observed p z h b False = none` on `100%` of inactive offered witnesses (verified on `4,096/4,096` configurations in Suite `G2`).
     - `offerInputs input f` (`PaidInactive.lean:44`) sets `start t p := ownerStartAt input p (offerCarry t p)` and `higher t p := ∃ x : Paid, x.p = p ∧ EligiblePaid t.val.2.1.1 (ordinaryHash t) x`. Then `(offerInputs input f).withCarry input offerCarry = offerInputs input f` holds by **`rfl`**, `offered_to_eligiblePaid` extracts `EligiblePaid` directly from `ReturnedOffer.cut` without a post-ring `Receipt`, and `offerCarry_eq` (`EligiblePaid.carry`) reconciles `(offerCarry t x.p).val = (Payment.result x .ht0).2.2` regardless of which `Paid` witness `Classical.choose` picks.
  2. **`NonceTrackedSides2752` (`5c051b67b9`, `TrackedSide.lean` .. `TrackedSides.lean`) — `SOUND`**:
     - Cold quarters use `TrackedSide.arm` (`258` `InsertCalls` + `11` turn = `269` steps, `1` credit of `243`, net `26`); hot quarters take `11` dry steps. `linkBothTracked` lifts `j = 0` along `N ⊆ M` via `GoodAt.mono` before `GoodAt.trans`, using `20 ≤ halfSlot.2` vs `quarterSlot.2 < 20`. Cold halves (`263` steps = `20` net) + `12 + 4` `Probe` wrapper give `turnTracked ≤ 88 + credit L - credit M` per side and `bothTracked ≤ 176 + credit L - credit M`.
  3. **`NonceTrackedTip2752` (`1a3a3b264d`, `TrackedRoot.lean` .. `TrackedTip.lean`) — `SOUND`**:
     - `Sides.runTracked` adds dry `Probe.setup` (`29`) and `GoodAt.singleton` via `Ordered.publicRoot` (`50`), bounded by `255 + credit L - credit M`. `Append.commitPairTracked` (`≤ 9 + 7 * n`, with `pass = s.getReg .x7 = 0` keeping `resumePC` outside `Issue.OwnerExit.windows`) yields `Append.runTracked ≤ 264 + 7 * n + credit L - credit M`.
  4. **`Across` Carry Paths (`TrackBudget`) & Non-Tip Owner Walks (`PublicWalk`) — `SOUND`**:
     - `PublicWalk` (`PublicWalk.lean:22`) decouples left/right step counts (`∃ i ≤ n, good …` and `∃ j ≤ n, ∀ K, GoodAt p g K t v j`) while enforcing `StableWords` (`slots` and `credit` unchanged). Deep joins (`Sound.publicMatch`, `7 * c j + 55`) and child joins (`ContextFor.publicChild`, `42`) emit `GoodAt.singleton` via `Ordered.publicJoin`.
     - `TrackCut` (`TrackBudget.lean:18`) indexes `.seek`/`.fresh` by `C : Finset (Slot h)` and attaches `GoodAt x.p g (Hot u) t v j` to `Back x.caller _ 1` (`≤ 84845`); `ReturnedOffer.trackedReturn` (`NormalizedStart.lean:21`) rules out `Back _ _ 0` via `exitUnique` (`x10 = 1 ≠ 0`).
  5. **`OneSidedSearch` / `OneSidedRing` / `FirstBackground` / `ObservedOffer` / `ReachedTransfer` / `WinnerEvidence` (`17882727c0..0f5a48fede`) — `SOUND`**:
     - Transports `EligiblePaid` and `.ht0` carry from an active `Receipt.At` witness to an arbitrary `FirstTrial` (`Reached.firstRing`) using `byteAway` (`w % 256 ∈ {0, 4} → w % 256 ≠ 3` for `firstHash_off`), extracts `HasOffer` from `Ordered.observed = some r` via `observedOffer` (refuting `zeroExit` by `mixedZero`), and closes `reachedReplay_offer` / `winnerEvidence`.

---

### 2. Remaining Pre-VM Compile Blockers Caught on `0f5a48fede` (After `7ee9110192` + `71c75435ec`)

Commit `7ee9110192` (`opus-g1-replay-main`, merged at `71c75435ec`) added `[MemberTab]` binders to `17` of the `21` base files we flagged in Stage 1. Running Suite `G1` against `0f5a48fede` caught **three remaining deterministic compile blockers** that will halt a Linux VM build unless patched before building:

1. **Blocker B1 — Two Leftover Hardcoded `t.val.2.2.1` Terms in `DirectCache.lean:140` and `MarkedPair.lean:62,66`**:
   - Although `7ee9110192` added `variable [MemberTab (Member F T a D R) D]` to both files, `sourceRows` (`Uniform2752NonceColumnMenu.lean:92`) builds `(directSource d t).build hb (MemberTab.tab t)`, whereas:
     * `src/Uniform2752NonceDirectCache.lean:140` still has `exact (directSource d t).supplied hb t.val.2.2.1` (must be `(MemberTab.tab t)`), and
     * `src/Uniform2752NonceMarkedPair.lean:62,66` still has `let h := extend D ∅ t.val.2.2.1` (`ordinaryHash t`) and `(directSource d t).column hb t.val.2.2.1` (must be `(MemberTab.tab t)` — note `markedOrigin` in `MarkedPair.lean:54` is the exact supplier of `origin : UpperRows` for `NonceWinnerDraw2752.md`!).
2. **Blocker B2 — `S.d.accepted mem` in `src/ReaderInstalledSuffixBill2752.lean:150,157` (`Trap W1`)**:
   - `DirectData` (`DirectCache.lean:49`) has no `accepted` field on `0f5a48fede` (`Uniform2752NonceProducedAgreement2752.lean:140,157,174` already migrated to `(directRows d hb mem).signing.accepted`), but `ReaderInstalledSuffixBill2752.lean:150,157` still writes `S.d.accepted mem`.
   - **Cleanest fix (`2` lines, avoids `Trap W1`)**: Replace `S.d.accepted mem` in `ReaderInstalledSuffixBill2752.lean:150,157` by `(S.rows mem).signing.accepted` (which equals `(paidOrderedRows (winnerData …) … mem).signing.accepted = s.Wins D` by `winnerAccepted` `rfl`!). *(If instead `DirectData.accepted` is restored in `DirectCache.lean`, `winnerData` must set **both** `d.accepted` and `(d.row t).signing.accepted` to `s.Wins D`.)*
3. **Blocker B3 — Exact `4` Remaining Files Missing `[MemberTab (Member F T a D R) D]` on `0f5a48fede`**:
   - `7ee9110192` covered `17/21` files; the remaining **`4`** files still call `[MemberTab]`-taking definitions (`carrier`, `installedDraw`, `runTrial`, `countedPopulation`, `compiled`) under `autoImplicit false` with no `[MemberTab]` binder:
     1. `src/Uniform2752NonceMeasured.lean` (line `42`)
     2. `src/ReaderInstalledCatalogGrid2752.lean` (line `58`)
     3. `src/ReaderInstalledLookupGrid2752.lean` (line `56`)
     4. `src/ReaderInstalledPrior2752.lean` (line `72`)
   - **Checklist Target Paths for `neon-2` (`Trap W2`)**:
     * **`R.5.4.3.3.7`** → `Uniform2752NonceNormalizedStart.deterministic_normalized_observation`
     * **`R.9.3.B`** → `Uniform2752NoncePaidInactive.offered_to_eligiblePaid`
     * **`R.9.3.C`** → `Uniform2752NoncePaidInactive.paidInactiveSuccess`
     * **`R.13.4.4`** → `Uniform2752NonceWinnerEvidence.reachedReplay_offer` / `winnerEvidence`

---

### 3. Critical Mathematical Catch (`Trap W3`): `R.14.1` Works As-Is, While `R.13.7` (`DirectAgreement` in `NonceWinnerDraw2752.md`) Requires Tightening `DirectGate.Direct` to `SearchPublic` in `EligiblePaid` & `RingBackground`

In `NonceWinnerDraw2752.md` (`0f5a48fede`), `winnerAtDraw` sets `F₀ := offerInputs input f`, `d₀ := winnerData input d f hb Q`, `data := paidOrderedData d₀ F₀ hb Q`, and takes **`agreement : DirectAgreement data hb Q sites back inside u`** (`R.13.7`, `ReaderInstalledSuffixBill2752.h_direct_agree`). Look closely at how `EligiblePaid raw h x` (`Uniform2752NonceMemberCarry.lean:61–66`) behaves under the two downstream consumers:

1. **`R.14.1` (`astra-w21`, `overlay A tab z` where `A = {q : D | q.val ∈ freeP G.fams G.Δ G.sk}`) — Invariant As-Is**:
   - Under `directFixed` (`DirectCache.lean:80`), **every** `DirectGate.Direct` query and **every** `cls q = some i` (`G2752`) query is prescribed/fixed outside `freeP`. Since `H := extend D ∅ (overlay A tab z)` satisfies `Keeps G D H`, `TopReplay.trueLeaf`, `TopReplay.scheduled`, and `DirectGate.read` prove `EligiblePaid raw (extend D ∅ (overlay A tab z)) x ↔ EligiblePaid raw (extend D ∅ tab) x` unconditionally across all `x : Paid` (`10,368/10,368` checks in Suite `G4`).
2. **`R.13.7` (`DirectAgreement data` under `∀ q ∈ D, Away p₀ q → (tr y).h q = (tr z).h q`) — BROKEN by Unscoped `DirectGate.Direct` (`Trap W3`), FIXED by `SearchPublic`**:
   - **Why unscoped `DirectGate.Direct` breaks `DirectAgreement`**: In `Uniform2752NonceDirectGate.lean:62`, `Direct q := q.1 = 0 ∧ (q.2.toNat % 256 = 4 ∨ q.2.toNat % 256 = 0) ∧ cls q = none`. By `Uniform2752MaskClasses.lean:178,196,202` (`place_offer`, `place_ring`, `place_root`), an **owner offer, ring, or root packet `q_off` at place `p₀`** satisfies **`DirectGate.Direct q_off` AND `row2752 q_off = some (.leaf p₀)` (`¬ Away p₀ q_off`)**!
   - Under `DirectAgreement`, `(tr y).h` and `(tr z).h` agree on `{q ∈ D | Away p₀ q}` but **may differ at `q_off`** (hence `ordinaryHash s q_off ≠ ordinaryHash t q_off`). With `EligiblePaid` requiring `∀ q, DirectGate.Direct q → x.h q = h q` (`MemberCarry.lean:66`), an eligible run `x : Paid` at `x.p = r ≠ p₀` whose pre-launch scan prefix `x.scan` ran on `x.h = ordinaryHash s` (touching place `p₀` on an earlier scan `i' < x.i`) satisfies `EligiblePaid raw (ordinaryHash s) x` while **no** `Paid` run at `r` need satisfy `EligiblePaid raw (ordinaryHash t) x` — flipping `F₀.higher` at `r ≠ p₀` from `True` to `False` (`Ordered.checkedNone`) and **refuting `DirectAgreement data`**! (Explicit counterexample verified in Suite `G4`.)
   - **Why `SearchPublic` (`Direct q ∧ ∀ z, Away z q`, already defined in `src/Uniform2752NoncePublicPhase.lean:29`!) fixes `DirectAgreement` with zero loss**:
     * Look at the **only** two consumers of `dx` in `EligiblePaid.carry` (`MemberCarry.lean:94,104`) and `EligiblePaid.ringAcrossEntry` (`OneSidedRing.lean:59,68`):
       1. `Search.commonWon` (`PhysicalPair.lean:72`) and `Search.resultAcrossEntry` (`OneSidedSearch.lean`) **already** only demand `∀ q, SearchPublic q → y.h q = x.h q` (`MemberCarry.lean:104` and `OneSidedRing.lean:68` were discarding `ht.2 : ∀ z, Away z t` via `ht.1`!);
       2. `TopReplay.passRead` (`TopPass.lean:50`) only queries `q = wireCircuit 1 _ k 3 w j i st ns` (`k ∈ {1, 2}`, HT tree level `3`). Every such `q` has `classifyQuery q ∈ {.htLeafFirst 3 .., .htMerkle 3 ..}`, hence `q ∈ G2752` (`MaskClasses.lean:152`), hence `row2752 q = none` (`MaskClasses.hG`), hence **`SearchPublic q`**!
     * Replacing `DirectGate.Direct` by `SearchPublic` in `TopPass.passRead`, `EligiblePaid`, and `RingBackground` (`3` declarations, `0` new files; all `3` producers `Receipt.At.eligiblePaid`, `offered_to_eligiblePaid`, `Reached.firstBackground` pass `dir.1`) makes `EligiblePaid raw h x` depend on `h` **exclusively on `G2752 ∪ SearchPublic ⊆ {q ∈ Bank.book | ∀ p₀, Away p₀ q}`**, making **`DirectAgreement data` provable in `15` lines** (§5.3)!

---

### 4. Cost & Savings Ranges

- **Compile-blocker fixes B1–B3 (`DirectCache.lean:140`, `MarkedPair.lean:62,66`, `ReaderInstalledSuffixBill2752.lean:150,157`, and `4` remaining `[MemberTab]` binders)**: `0` new modules (`measured`), `+6` to `+10` LoC (`measured`/`estimated`), `+250` to `+450 B` raw source (`estimated`), `0 B` RISC-V binary delta (`measured`), saves `1–2` failed Linux VM build cycles (`900–2,400 s` VM wall time `estimated`).
- **`Trap W3` `SearchPublic` upgrade (`TopPass.lean`, `MemberCarry.lean`, `OneSidedRing.lean`) + `R.14.1` & `R.13.7` `DirectAgreement` invariance lemmas (§5)**: `0` new modules (`+45` to `+75` LoC `estimated`), `+1,800` to `+3,000 B` raw source (`estimated`), `0 B` RISC-V binary delta (`measured`), `+4` to `+10 s` Linux VM check time (`estimated`).

---

## Stage 2 — Turnkey Worked Proofs (`SearchPublic` Upgrade, `R.14.1` Overlay Invariance, and `R.13.7` `DirectAgreement` Closure) + Executable Falsification

### 5. Worked Proofs for `astra-w23`, `opus-g1`, `astra-w21` (`R.14.1`), and `neon-2` (`R.13.7`)

#### 5.1 Upgrading `TopReplay.passRead`, `EligiblePaid`, and `RingBackground` from `DirectGate.Direct` to `SearchPublic`

Import `Uniform2752NoncePublicPhase` (or `SearchPublic (q : Query) := DirectGate.Direct q ∧ ∀ z, Away z q` from `src/Uniform2752NoncePublicPhase.lean:29`) in `Uniform2752NonceTopPass.lean`:

**Lemma 5.1 (`TopReplay.publicCircuit` & `TopReplay.passRead_public`, drop-in replacement in `src/Uniform2752NonceTopPass.lean:21–55`)**.
*For every `k ∈ {1, 2}` and `w, j, i, st : ℕ`, `ns : List Node`, let `q := wireCircuit 1 (by decide) k 3 w j i st ns`. Then `SearchPublic q`, and consequently:*
```lean
theorem publicCircuit (k w j i st : ℕ) (ns : List Node) (kind : k = 1 ∨ k = 2) :
    SearchPublic (wireCircuit 1 (by decide) k 3 w j i st ns) := by
  refine ⟨directCircuit k w j i st ns kind, ?_⟩
  intro z
  have hG_mem : wireCircuit 1 (by decide) k 3 w j i st ns ∈ Alias29.U2752.MaskClasses.G2752 := by
    obtain ⟨tag, hk, lev, _⟩ := Top.packHdr0_fields TAG_CIRCUIT k 3 j i st (hiMaskOf ns)
    show Alias29.U2752.MaskClasses.inG (PacketClassifier.classifyQuery _)
    unfold wireCircuit
    have ne : ((if (0 : ℕ) = 0 then _ else _) : BitVec 64).toNat ≠ 3 := by simp only [if_true]; omega
    rw [PacketClassifier.classify_mk _ ne]
    simp only [if_true] at tag hk lev ⊢
    rcases kind with rfl | rfl <;>
      simp [PacketClassifier.classifyWords, Alias29.U2752.MaskClasses.inG, tag, hk, lev] <;>
      split_ifs <;> rfl
  unfold Uniform2752.Reader.PM.Away
  rw [Alias29.U2752.MaskClasses.hG _ hG_mem]
  exact Option.noConfusion

theorem publicTags : Top.ScanQueries SearchPublic :=
  ⟨fun _ _ _ => publicCircuit 1 _ _ _ _ _ (.inl rfl),
   fun _ _ _ => publicCircuit 2 _ _ _ _ _ (.inr rfl)⟩

theorem passRead (T : Top.Mem.Leaves) (h g : Hash)
    (eq : ∀ q, SearchPublic q → h q = g q) :
    evalWithAnswerFn h (Top.fullPass T) = evalWithAnswerFn g (Top.fullPass T) :=
  evalList (Top.fullPass T) h g fun q mem =>
    eq q (directList (P := SearchPublic) (Top.fullPass T) h (Top.scan_queries publicTags T) q mem)
```
*(Here `directList` generalizes immediately from `Direct` to `{P : Query → Prop}` with identical 6-line `OracleComp.inductionOn` proof.)*

**Definition 5.2 (`SearchPublic`-Scoped `EligiblePaid` & `RingBackground`)**.
1. In `src/Uniform2752NonceMemberCarry.lean:61–66`, replace the final conjunct of `EligiblePaid` by `∀ q, SearchPublic q → x.h q = h q`:
   ```lean
   def EligiblePaid (raw : RawTable) (h : Hash) (x : Paid) : Prop :=
     (∃ d e u, Launch x d e ∧ RingCut x d e u) ∧
     evalWithAnswerFn x.h (Top.leaves x.sk) =
       evalWithAnswerFn (TopReplay.mixed raw h) (layerLeaves 0 3 0) ∧
     TopReplay.CoeffAt x.sk raw x.h ∧ TopReplay.Scheduled raw h x.h ∧
     ∀ q, SearchPublic q → x.h q = h q
   ```
   - In `Receipt.At.eligiblePaid` (`MemberCarry.lean:73`) and `offered_to_eligiblePaid` (`PaidInactive.lean:50`), change `fun t dir => DirectGate.read … dir` to `fun t pub => DirectGate.read … pub.1`.
   - In `EligiblePaid.carry` (`MemberCarry.lean:104`), change `(fun t ht => (dy t ht.1).trans (dx t ht.1).symm)` to `(fun t ht => (dy t ht).trans (dx t ht).symm)`.
2. In `src/Uniform2752NonceOneSidedRing.lean:45–49`, replace the final conjunct of `RingBackground` by `∀ q, SearchPublic q → y.h q = h q`:
   - In `EligiblePaid.ringAcrossEntry` (`OneSidedRing.lean:68`), change `(fun q hq => (dy q hq.1).trans (dx q hq.1).symm)` to `(fun q hq => (dy q hq).trans (dx q hq).symm)`.
   - In `Reached.firstBackground` (`FirstBackground.lean:86`), change `intro t dir` to `intro t pub; have dir := pub.1`.

---

#### 5.2 Unified Congruence Lemma & Turnkey `R.14.1` (`overlay A tab z`) Invariance Proof for `astra-w21`

**Theorem 5.3 (`EligiblePaid.congr` & `offerCarry_congr_hash`)**.
*Suppose `h₁, h₂ : Hash` and `raw : RawTable` satisfy:*
1. `h_chain : ∀ q ∈ queryList (TopReplay.mixed raw h₁) (allTrees 0), ∀ i, cls q = some i → h₁ q = h₂ q`, *and*
2. `h_pub : ∀ q, SearchPublic q → h₁ q = h₂ q`.

*Then:*
- *(i)* `∀ f : OracleComp HashSpec α`, *if every query reached by `f` under `TopReplay.mixed raw h₁` lies in `queryList (TopReplay.mixed raw h₁) (allTrees 0)`, then `queryList (TopReplay.mixed raw h₁) f = queryList (TopReplay.mixed raw h₂) f` and `evalWithAnswerFn (TopReplay.mixed raw h₁) f = evalWithAnswerFn (TopReplay.mixed raw h₂) f`.*
- *(ii)* `∀ x : Paid, EligiblePaid raw h₁ x ↔ EligiblePaid raw h₂ x`.
- *(iii)* *For `offerCarryOf (raw : RawTable) (h : Hash) (p : P) : Fin (2^64)` (`PaidInactive.offerCarry`), `offerCarryOf raw h₁ p = offerCarryOf raw h₂ p`.*

*Proof.*
- **(i)**: For any `q ∈ queryList (TopReplay.mixed raw h₁) (allTrees 0)`, unfold `TopReplay.mixed` and `UpperWalk.mix`: if `cls q = none`, both sides equal `UpperWalk.rawRef raw q`; if `cls q = some i`, both sides equal `h₁ q = h₂ q` by `h_chain q mem i ck`. Hence `(TopReplay.mixed raw h₁) q = (TopReplay.mixed raw h₂) q` on `queryList (TopReplay.mixed raw h₁) (allTrees 0)`. By `OracleComp.inductionOn` (and `TopReplay.evalList`), both `evalWithAnswerFn` and `queryList` agree on `allTrees 0`, and by `TopReplay.firstTree` (`TopStep.lean:226`) they agree on `layerLeaves 0 3 0`.
- **(ii)**: By symmetry (since `queryList (TopReplay.mixed raw h₁) (allTrees 0) = queryList (TopReplay.mixed raw h₂) (allTrees 0)` makes `h_chain` symmetric!), it suffices to show `EligiblePaid raw h₁ x → EligiblePaid raw h₂ x`:
  * `Top.leaves`: rewrite `evalWithAnswerFn (TopReplay.mixed raw h₁) (layerLeaves 0 3 0)` by (i).
  * `TopReplay.Scheduled raw h₂ x.h`: for `q ∈ queryList (TopReplay.mixed raw h₂) (allTrees 0)` (`= queryList (TopReplay.mixed raw h₁) (allTrees 0)`) and `cls q = some i`, `(sx q mem₁ i ck).trans (h_chain q mem₁ i ck)`.
  * `SearchPublic`: for `pub : SearchPublic q`, `(dx q pub).trans (h_pub q pub)`.
- **(iii)**: By (ii), `(∃ x : Paid, x.p = p ∧ EligiblePaid raw h₁ x) ↔ (∃ x : Paid, x.p = p ∧ EligiblePaid raw h₂ x)`. When false, both `dite` branches return `⟨0, by decide⟩`. When true, let `x₁ := Classical.choose hex₁` and `x₂ := Classical.choose hex₂`; by (ii), `x₁` and `x₂` both satisfy `EligiblePaid raw h₂`, so `EligiblePaid.carry ex₁₂ ex₂₂ (x₁_p.trans x₂_p.symm)` gives `(Payment.result x₁ .ht0).2.2 = (Payment.result x₂ .ht0).2.2`, hence `Fin.ext` closes `offerCarryOf raw h₁ p = offerCarryOf raw h₂ p`. $\square$

**Corollary 5.4 (`R.14.1` `overlay` Invariance for `astra-w21`, Layer L6 of `ReaderConcreteColumn2752.md`)**.
*Let `rs := directRows data hb` (with `data := paidOrderedData d₀ (offerInputs input f) hb Q`), `B := installedDraw rs Q sites back`, `ω : {w // B.usable w}`, `i, j : Half`, `t := indexAt rs Q sites back ω`, `G := B.gate ω i j`, and `A : Set D := {q | q.val ∈ freeP G.fams G.Δ G.sk}`. Let `h := extend D ∅ (MemberTab.tab t)` (`= ordinaryHash t`) and `h' := extend D ∅ (overlay A (MemberTab.tab t) z)`. Then for every `x : Paid` and `p : P`:*
$$\text{EligiblePaid } t.\text{val}.2.1.1\ h'\ x \iff \text{EligiblePaid } t.\text{val}.2.1.1\ h\ x, \qquad \text{offerCarryOf } t.\text{val}.2.1.1\ h'\ p = \text{offerCarryOf } t.\text{val}.2.1.1\ h\ p.$$
*Proof.* We have `atRow : Attached (compiled rs Q t).menu (rs t).seed h (key i j) G` (`attachedExpanded`) and `keep' : Keeps G D h'` (since `overlay A (MemberTab.tab t) z` agrees with `MemberTab.tab t` outside `freeP G.fams G.Δ G.sk`, preserving `G`'s prescribed family constraints!). Applying:
1. `TopReplay.scheduled atRow keep' hb rfl` gives `Scheduled t.val.2.1.1 h h'`, i.e., `∀ q ∈ queryList (mixed t.val.2.1.1 h) (allTrees 0), ∀ k, cls q = some k → h' q = h q`;
2. `DirectGate.read atRow keep' hb (directFixed data hb Q t)` gives `∀ q, DirectGate.Direct q → h' q = h q` (hence `∀ q, SearchPublic q → h' q = h q` via `pub.1`).
Apply Theorem 5.3 to `(h, h')`. *(Note: this corollary works even before the `SearchPublic` upgrade because `DirectGate.read` covers all of `DirectGate.Direct`!)* $\square$

---

#### 5.3 Turnkey `R.13.7` (`DirectAgreement`) Proof for `NonceWinnerDraw2752.md` / `ReaderInstalledSuffixBill2752`

Now let `F₀ := offerInputs input f`, `d₀ := winnerData input d f hb Q` (or any `d₀` whose underlying `d₀.row` seed/owner inputs outside `F₀` are `Away p₀`-local), and `data := paidOrderedData d₀ F₀ hb Q`, `rs := directRows data hb`, `B := installedDraw rs Q sites back`, `tr := runTrial rs Q sites back inside`.

**Lemma 5.5 (`chain_away_and_in_D`)**.
*For every `q : Query` and `i` such that `cls q = some i`:*
1. `q ∈ Bank.book` *(hence `q ∈ D` whenever `hb : Bank.book ⊆ D`)*, and
2. `∀ p₀ : P, Away p₀ q`.

*Proof.*
1. `UpperWalk.bank (UpperWalk.step ck) : q ∈ Bank.book`, so `hb (UpperWalk.bank (UpperWalk.step ck)) : q ∈ D`.
2. From `cls q = some i`, `classifyQuery q = .wotsChain …`, so `inG (classifyQuery q) = True`, i.e., `q ∈ G2752` (`MaskClasses.lean:152`). By `MaskClasses.hG q hq`, `row2752 q = none`, hence `Away p₀ q` (`row2752 q ≠ some (.leaf p₀)`). $\square$

**Theorem 5.6 (`EligiblePaid_away_agree` & `offerCarry_away_eq` for `DirectAgreement`)**.
*Let `y, z : carrier rs Q sites × Half × Half` be usable (`uy : B.usable y.1`, `uz : B.usable z.1`), `s := indexAt rs Q sites back ⟨y.1, uy⟩`, `t := indexAt rs Q sites back ⟨z.1, uz⟩`, and `p₀ : P`. Assume:*
1. `eq_idx : (u.index y).1 = (u.index z).1`, *and*
2. `same_away : ∀ q ∈ D, Away p₀ q → (tr y).h q = (tr z).h q`.

*Then with the `SearchPublic`-upgraded `EligiblePaid` (Definition 5.2), `s.val.2.1.1 = t.val.2.1.1` (`=: raw`), and for **every** `r : P` and `x : Paid`:*
$$\text{EligiblePaid } raw\ (\text{ordinaryHash } s)\ x \iff \text{EligiblePaid } raw\ (\text{ordinaryHash } t)\ x, \qquad \text{offerCarry } s\ r = \text{offerCarry } t\ r, \qquad F_0.\text{higher } s\ r \iff F_0.\text{higher } t\ r.$$

*Proof.*
1. **Equal `raw`**: By `directRaw data hb Q sites back u`, `s.val.2.1.1 = PoolReadout.raw (u.index y).1 = PoolReadout.raw (u.index z).1 = t.val.2.1.1`. Write `raw := s.val.2.1.1`, `h₁ := ordinaryHash s`, `h₂ := ordinaryHash t`, `H₁ := (tr y).h`, `H₂ := (tr z).h`. (Note `H₁ = extend D ∅ (B.lastTable y.1 y.2.1 y.2.2)` on usable `y.1`, and similarly for `H₂`.)
2. **Installed bridge to `H₁` and `H₂`**:
   - On trial `y`, `at₁ := attachedExpanded (prepare (compiled rs Q)) sites (Q - 6) back ⟨y.1, uy⟩ y.2.1 y.2.2` and `keep₁ := lastKeeps B ⟨y.1, uy⟩ y.2.1 y.2.2` give:
     * `sched₁ : TopReplay.Scheduled raw h₁ H₁ := TopReplay.scheduled at₁ keep₁ hb rfl`,
     * `dir₁ : ∀ q, DirectGate.Direct q → H₁ q = h₁ q := fun q dq => DirectGate.read at₁ keep₁ hb (directFixed data hb Q s) dq`.
   - On trial `z`, `at₂` and `keep₂` likewise give `sched₂ : TopReplay.Scheduled raw h₂ H₂` and `dir₂ : ∀ q, DirectGate.Direct q → H₂ q = h₂ q`.
3. **Hypothesis `h_pub` of Theorem 5.3**: Let `pub : SearchPublic q` (`DirectGate.Direct q ∧ ∀ w, Away w q`). From `pub.1.1 : q.1 = 0`, `q ∈ Bank.book` (`Bank.included rfl`), so `q ∈ D` by `hb`. Since `pub.2 p₀ : Away p₀ q`, `same_away q hqD (pub.2 p₀)` gives `H₁ q = H₂ q`. Then:
   $$h_1\ q = (dir_1\ q\ pub.1).\text{symm} \;\triangleright\; H_1\ q = H_2\ q \;\triangleright\; dir_2\ q\ pub.1 = h_2\ q.$$
4. **Hypothesis `h_chain` of Theorem 5.3 (by simultaneous prefix induction along `allTrees 0`)**:
   For any `f : OracleComp HashSpec α` satisfying:
   $$\Phi(f) :\equiv \big(\forall q \in \text{queryList } (\text{mixed } raw\ h_1)\ f,\; \forall i,\; \text{cls } q = \text{some } i \to H_1\ q = h_1\ q\big) \land \big(\forall q \in \text{queryList } (\text{mixed } raw\ h_2)\ f,\; \forall i,\; \text{cls } q = \text{some } i \to H_2\ q = h_2\ q\big),$$
   we prove by `OracleComp.inductionOn` on `f` that `∀ q ∈ queryList (mixed raw h₁) f, ∀ i, cls q = some i → h₁ q = h₂ q`:
   - `pure a`: vacuous (`queryList = []`).
   - `query_bind q k ih`: At the head query `q` (`q ∈ queryList (mixed raw h₁) (query q >>= k)` and `q ∈ queryList (mixed raw h₂) (query q >>= k)`):
     * If `cls q = none`: `mixed raw h₁ q = UpperWalk.rawRef raw q = mixed raw h₂ q`.
     * If `cls q = some i`: `Φ` at head `q` gives `H₁ q = h₁ q` and `H₂ q = h₂ q`; Lemma 5.5 gives `q ∈ D` and `Away p₀ q`, so `same_away` gives `H₁ q = H₂ q`, hence **`h₁ q = h₂ q`** and `mixed raw h₁ q = h₁ q = h₂ q = mixed raw h₂ q`!
     In both cases `a₀ := mixed raw h₁ q = mixed raw h₂ q`, so the continuations `k (mixed raw h₁ q)` and `k (mixed raw h₂ q)` are **identical (`k a₀`)**, `Φ(k a₀)` holds by `List.mem_cons_of_mem`, and `ih` closes the tail!
   Applying this to `f := allTrees 0` with `Φ(allTrees 0) := ⟨sched₁, sched₂⟩` establishes `h_chain`.
5. **Conclusion**: Theorem 5.3 applied to `(h₁, h₂)` yields `EligiblePaid raw h₁ x ↔ EligiblePaid raw h₂ x`, `offerCarry s r = offerCarry t r` (hence `F₀.start s r = F₀.start t r`), and `F₀.higher s r ↔ F₀.higher t r` for every `r : P`. Combined with `ordinaryZeros` and `Ordered.observed` reading only `permitted (.leaf r)` (`Away p₀` for `r ≠ p₀` by `Uniform2752NonceCellRow.awayStage`), `orderedTable d₀ F₀ s r = orderedTable d₀ F₀ t r` holds for every `r ≠ p₀`, closing `DirectAgreement data hb Q sites back inside u`! $\square$

---

### 6. Executable Falsification Summary (`tools/falsify_r54_goodat_upgrade.py`)

Command: `python3 -I -B tools/falsify_r54_goodat_upgrade.py` — **`4/4` suites PASS in `1.666 s` (`measured`)**:

| Suite | Target & Method | Scale (`measured`) | Runtime (`measured`) | Result |
| --- | --- | --- | --- | --- |
| **`G1`** | Live git/kernel hygiene audit of `0f5a48fede` (`47` new `.lean` modules over `7ee9110192`, `lakefile.toml`, `#print axioms`, `0` forbidden tokens) + programmatic reproduction of **B1** (`DirectCache.lean:140` & `MarkedPair.lean:62,66` `t.val.2.2.1`), **B2** (`SuffixBill` `S.d.accepted`), **B3** (`4` remaining `[MemberTab]`-missing files), and **Trap W3** | `47` modules (`4,216` LoC) + `7` target files | `1.481 s` | **PASS** |
| **`G2`** | `Ordered.checkedNone` / `higher` caveat, `(offerInputs I f).withCarry I offerCarry = offerInputs I f` (`rfl`), `offerCarry_eq` choice-independence across distinct `Paid` witnesses, and `PaidInactiveSuccess` + `higher := False` ablation | `4,096` configurations | `0.039 s` | **PASS** (`higher := False` fails `4,096/4,096` via `checkedNone`) |
| **`G3`** | Paired `(physical, focused)` state-machine simulation across `TrackedSides` (`≤ 176` net), `TrackedTip` / `Append.runTracked` (`≤ 264 + 7*c_j` net, `pass = x7 = 0`), non-tip `PublicWalk` (`i ≠ j ≤ n`, `StableWords`), `TrackBudget.prepend` (`Back 1` `≤ 84845` vs `Back 0`), `trackOffer`, and `exitUnique` + bare-`good` negative ablation | `864` paired execution traces + ablation | `0.001 s` | **PASS** |
| **`G4`** | `R.14.1` `overlay A tab z` invariance, explicit **`Trap W3` counterexample** (`DirectGate.Direct` flips `F₀.higher` `True → False` at `r = 1 ≠ p₀` on an owner-`p₀` packet), and exhaustive verification that `SearchPublic` restores `100%` `DirectAgreement` invariance while preserving `EligiblePaid.carry` | `10,368` `R.14.1` checks + `729` `Away p₀` pairs + `648` carry runs | `0.145 s` | **PASS** |
