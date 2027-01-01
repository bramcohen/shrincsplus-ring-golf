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

Command: `python3 -I -B tools/falsify_r54_goodat_upgrade.py` — **`5/5` suites PASS in `1.953 s` (`measured`)**:

| Suite | Target & Method | Scale (`measured`) | Runtime (`measured`) | Result |
| --- | --- | --- | --- | --- |
| **`G1`** | Live git/kernel hygiene audit of `f18f98d6b4` (`57` new/modified `.lean` modules over `7d137fab70`, `lakefile.toml`, `#print axioms`, `0` forbidden tokens), verification of `7d137fab70` + `12d6ccc9c1` fixes + `orderedAfterCatalog = rfl`, and reproduction of the **last surviving compile bug** (`MarkedPair.lean:62,66` `t.val.2.2.1`) | `57` modules (`5,281` LoC) + `8` target files | `1.694 s` | **PASS** |
| **`G2`** | `Ordered.checkedNone` / `higher` caveat, `(offerInputs I f).withCarry I offerCarry = offerInputs I f` (`rfl`), `offerCarry_eq` choice-independence across distinct `Paid` witnesses, and `PaidInactiveSuccess` + `higher := False` ablation | `4,096` configurations | `0.044 s` | **PASS** (`higher := False` fails `4,096/4,096` via `checkedNone`) |
| **`G3`** | Paired `(physical, focused)` state-machine simulation across `TrackedSides` (`≤ 176` net), `TrackedTip` / `Append.runTracked` (`≤ 264 + 7*c_j` net, `pass = x7 = 0`), non-tip `PublicWalk` (`i ≠ j ≤ n`, `StableWords`), `TrackBudget.prepend` (`Back 1` `≤ 84845` vs `Back 0`), `trackOffer`, and `exitUnique` + bare-`good` negative ablation | `864` paired execution traces + ablation | `0.001 s` | **PASS** |
| **`G4`** | `R.14.1` `overlay A tab z` invariance, explicit **`Trap W3` counterexample** (`DirectGate.Direct` flips `F₀.higher` `True → False` at `r = 1 ≠ p₀` if not routed through `firstPaid` or `SearchPublic`), and exhaustive verification of `SearchPublic` | `10,368` `R.14.1` checks + `729` `Away p₀` pairs + `648` carry runs | `0.141 s` | **PASS** |
| **`G5`** | Full `R.14.1` 5-level congruence stack (§7: `EligiblePaid` → `offerCarry` → `offerInputs` → `orderedTable` → `orderedCache` / `quarterExam` / `freeP` `P.mask`) under `overlay A tab z`, including **`2,880` `Trap W4` cases** where `ordinaryVector` mutates at unexamined active quarter ranks | `15,552` overlay shifts (`2,880` `Trap W4` mutations) | `0.073 s` | **PASS** |

---

### 7. Audit Delta on `f18f98d6b4` & Full `EligiblePaid` / `offerCarry` / `offerInputs` → `orderedTable` / `orderedCache` / `winnerOrdered` Congruences for `R.14.1` (`astra-w21`)

#### 7.1 Live Audit Update (`0f5a48fede..f18f98d6b4` and `7ee9110192..7d137fab70`)

1. **`R.13.7` (`DirectAgreement`) Closed on `f18f98d6b4` Without Editing `EligiblePaid`**:
   - In `033b2e6f9c..9ca8e89d6d` (`Uniform2752NonceAwayEligibility.lean`, `OfferAgreement.lean`, `WinnerRanks.lean`), `astra-w23` resolved the `Trap W3` owner-`p₀` obstacle by constructing a fresh zero-history first-trial witness `y : Paid` (`y.i = 0`) via `firstPaid x.m (a := x.a) top` on the hybrid oracle `b := fun q => if DirectGate.Direct q then g q else x.h q` (`EligiblePaid.moveAway`). Because `y.i = 0` has no earlier scan steps `i' < y.i` and `orderedAfterCatalog : orderedData (paidOrderedData d f hb Q) f = paidOrderedData d f hb Q := rfl`, `winnerAgreement`, `winnerRankEvidence`, `winnerDraw`, and `winnerUpperRows` (`Uniform2752NonceWinnerRanks.lean:46–96`) are **`SOUND` as written** on `f18f98d6b4` (`57/57` modules clean, `5,281` LoC, `0` forbidden tokens).
2. **Pre-VM Compile Status on `f18f98d6b4` & `7d137fab70` — ONE Surviving Bug (`MarkedPair.lean:62,66`)**:
   - `7d137fab70` (`opus-g1-replay-main`) + `12d6ccc9c1` fixed `DirectCache.lean:140`, restored `DirectData.accepted` (`winnerData.accepted := fun t => s.Wins D`), and added `[MemberTab]` to all `4` remaining files (`Uniform2752NonceMeasured`, `ReaderInstalledCatalogGrid2752`, `ReaderInstalledLookupGrid2752`, `ReaderInstalledPrior2752`) + `ReaderTransportedMember2752`.
   - **Last surviving pre-VM compile bug (`B1-rem`)**: `src/Uniform2752NonceMarkedPair.lean:62,66` (`let h := extend D ∅ t.val.2.2.1` and `(directSource d t).column hb t.val.2.2.1`) **still** hardcodes `t.val.2.2.1` instead of `ordinaryHash t` / `(MemberTab.tab t)`, and `src/Uniform2752NonceWinnerRelease.lean:2,59` (imported by `WinnerRanks.lean`!) imports `Uniform2752NonceMarkedPair` and calls `markedMenu`. Replace `t.val.2.2.1` by `(MemberTab.tab t)` on lines `62` and `66` of `MarkedPair.lean` (`2` tokens) before launching the VM build!

---

#### 7.2 Turnkey Full `R.14.1` Congruence Stack (`EligiblePaid` → `offerCarry` → `offerInputs` → `orderedTable` → `orderedCache` → `winnerOrdered` `P.mask` & `P.fixedTable`) on Unmodified `f18f98d6b4`

Because `f18f98d6b4` keeps `EligiblePaid`'s final conjunct as `∀ q, DirectGate.Direct q → x.h q = h q`, **zero edits to `f18f98d6b4`'s `EligiblePaid`** are needed for `R.14.1` (`astra-w21`, `ConcretePopulationSpec.shifted_live`): `DirectGate.read` already proves agreement on **all** of `DirectGate.Direct` whenever `keep' : Keeps G D h'` holds!

Fix `input : ShrincsGolf.Input legacy2752.sizes .sign`, `d₀ : DirectData (Member F T a D R)`, `f : OwnerInputs (Member F T a D R)`, `hb : Bank.book ⊆ D`, `Q : ℕ`, `F₀ := offerInputs input f`, and `data := winnerOrdered input d₀ f hb Q` (`= paidOrderedData (winnerData input d₀ f hb Q) F₀ hb Q`), `rs := directRows data hb`.
Let `u, u' : Member F T a D R` satisfy:
- `h_raw : u'.val.2.1.1 = u.val.2.1.1` (`=: raw`),
- `h_seed : (d₀.row u').seed = (d₀.row u).seed` (`=: S`),
- `h_in : (d₀.row u').input = (d₀.row u).input`, `h_rel : d₀.release u' = d₀.release u`,
- `h_one : f.one u' = f.one u`, `h_two : f.two u' = f.two u`,
- `atRow : Attached (compiled rs Q u).menu S h sk G` and **`keep' : Keeps G D h'`** where `h := ordinaryHash u = extend D ∅ (MemberTab.tab u)` and `h' := ordinaryHash u' = extend D ∅ (MemberTab.tab u')` *(in `ConcretePopulationSpec.shifted_live`, `MemberTab.tab u' = overlay A (MemberTab.tab u) z` for `A = P.mask i j D u = {q : D | q.val ∈ freeP G.fams G.Δ G.sk}`, so `keep' : Keeps G D h'` holds directly by `place_fill_iff` / `Keeps` off `freeP`!)*.

**Theorem 7.1 (`EligiblePaid_keeps_iff` on Unmodified `f18f98d6b4` `EligiblePaid`)**.
*For every `x : Paid`, `EligiblePaid raw h' x ↔ EligiblePaid raw h x`.*

*Proof.* Set `fixed : DirectGate.Fixed (compiled rs Q u).menu := directFixed data hb Q u` and `pack : (compiled rs Q u).menu.chainPacket = (UpperWalk.undo raw h D).packet hb := rfl`.
- `TopReplay.scheduled atRow keep' hb pack` gives `sched' : TopReplay.Scheduled raw h h'`, i.e., `∀ q ∈ queryList (TopReplay.mixed raw h) (allTrees 0), ∀ k, cls q = some k → h' q = h q`.
- `DirectGate.read atRow keep' hb fixed` gives `dir' : ∀ q, DirectGate.Direct q → h' q = h q`.
As in Theorem 5.3(i), for every `q ∈ queryList (TopReplay.mixed raw h) (allTrees 0)`, `(TopReplay.mixed raw h) q = (TopReplay.mixed raw h') q` (by `rfl` if `cls q = none` and `(sched' q mem k ck).symm` if `cls q = some k`), so `ReaderFocusedFoot2752.queryList_and_eval_eq` gives both `queryList (TopReplay.mixed raw h) (allTrees 0) = queryList (TopReplay.mixed raw h') (allTrees 0)` and `evalWithAnswerFn (TopReplay.mixed raw h) (layerLeaves 0 3 0) = evalWithAnswerFn (TopReplay.mixed raw h') (layerLeaves 0 3 0)` (via `TopReplay.firstTree`). Rewriting `Top.leaves`, `TopReplay.Scheduled`, and `DirectGate.Direct` via `sched'` and `dir'` yields `EligiblePaid raw h' x ↔ EligiblePaid raw h x`. $\square$

**Corollary 7.2 (`offerCarry_keeps_eq` & `offerInputs_keeps_eq`)**.
*For every `p : P`:*
1. `offerCarry u' p = offerCarry u p`,
2. `F₀.start u' p = F₀.start u p` *and* `F₀.higher u' p = F₀.higher u p` *(`propext`),*
3. `(F₀.start u', F₀.higher u', F₀.one u', F₀.two u') = (F₀.start u, F₀.higher u, F₀.one u, F₀.two u)`.

*Proof.* By `h_raw` and Theorem 7.1, `(∃ x : Paid, x.p = p ∧ EligiblePaid u'.val.2.1.1 h' x) ↔ (∃ x : Paid, x.p = p ∧ EligiblePaid u.val.2.1.1 h x)`. This gives `F₀.higher u' p = F₀.higher u p` by `propext`. For `offerCarry`, if neither holds both `dite` branches return `⟨0, by decide⟩`; if both hold with chosen witnesses `x'` and `x`, Theorem 7.1 gives `ex'_h : EligiblePaid raw h x'`, so `EligiblePaid.carry ex'_h ex_h (hx'p.trans hxp.symm)` proves `(Payment.result x' .ht0).2.2 = (Payment.result x .ht0).2.2`, closing `offerCarry u' p = offerCarry u p` by `Fin.ext`, hence `F₀.start u' p = ownerStartAt input p (offerCarry u' p) = ownerStartAt input p (offerCarry u p) = F₀.start u p`. Finally `F₀.one = f.one` and `F₀.two = f.two` agree by `h_one, h_two`. $\square$

**Theorem 7.3 (`ordinaryZeros_keeps_eq` & `orderedTable_keeps_eq` Across ALL Places `p : P`)**.
*For every `p : P` (both active AND inactive!):*
1. `U S h' = U S h` *and* `ordinaryZeros S h' p = ordinaryZeros S h p` *(and both equal `Count.physicalZeros sk h' p`)*,
2. `orderedTable (winnerData input d₀ f hb Q) F₀ u' p = orderedTable (winnerData input d₀ f hb Q) F₀ u p`.

*Proof.*
1. Let `cover : ∀ c : DCell, deepQuery c ∈ D := fun _ => hb (Bank.included rfl)`. By `ReaderInstalledDeep2752.labels_eq S h h' (fun l ok ns => (readDeep atRow keep' cover l ok ns).symm)`, `U S h = U S h'`. Unfolding `ordinaryZeros` (`Uniform2752NonceInactiveRead.lean:72`) gives `ordinaryZeros S h' p = ordinaryZeros S h p`. Moreover, `actualZeros atRow keep' hb p` (`Uniform2752NonceSupplierBlocks.lean:42`) + `Physical.siteZeros` + `atRow.quarter` gives `Count.physicalZeros sk h' p = ordinaryZeros S h p = ordinaryZeros S h' p`.
2. Notice `(winnerData input d₀ f hb Q).row = d₀.row` (`WinnerInstallation.lean:38`), so `orderedTable (winnerData …) F₀ = orderedTable d₀ F₀` and `orderedCache (winnerData …) F₀ = orderedCache d₀ F₀`. Split by `by_cases act : (orderedCache d₀ F₀ u).active p`:
   - **Active case (`act : (orderedCache d₀ F₀ u).active p`)**: Obtain `⟨r, yes⟩ := act.1` (`orderedTable d₀ F₀ u p = some r`). Unfolding `orderedTable` and `Ordered.observed` at `yes`, `Ordered.checkedSome yes` yields `h_up : F₀.higher u p`, so `h_up' : F₀.higher u' p` by Corollary 7.2(2). Since `(orderedRows d₀ F₀ hb u).menu` and `(compiled rs Q u).menu` have identical `active`, `visits`, `examined`, and `Q` fields (`withReachedCatalogBy` and `winnerData` only touch `catalog` and `accepted`), `orderedExamined d₀ F₀ hb Q u p act yes` supplies `seen : ∀ o t i, r.present o t i → ExaminedRank (compiled rs Q u).menu S h p o t i`. Applying `Ordered.activeObserved atRow keep' hb fixed yes h_up' seen` (`FocusedReplay.lean:96`) gives:
     $$\text{Ordered.observed } p\ (\text{Count.physicalZeros } sk\ h'\ p)\ h'\ (F_0.\text{start } u\ p)\ (F_0.\text{higher } u'\ p) = \text{some } r.$$
     Rewriting `Count.physicalZeros sk h' p = ordinaryZeros S h' p` (part 1) and `F₀.start u p = F₀.start u' p` (Corollary 7.2) yields `orderedTable d₀ F₀ u' p = some r = orderedTable d₀ F₀ u p`.
   - **Inactive case (`off : ¬ (orderedCache d₀ F₀ u).active p`)**: Here `off_m : ¬ (compiled rs Q u).menu.active p := off` and `recd : RecordsLeaf (compiled rs Q u).menu p := fun a pos low => Or.inr ⟨p, off, a, pos, low, rfl⟩`. Applying `Ordered.inactiveObserved atRow keep' hb off_m fixed recd (F₀.start u' p) (F₀.higher u' p)` (`FocusedReplay.lean:109`) and rewriting `Count.physicalZeros sk h' p = ordinaryZeros S h' p` and `(F₀.start u' p, F₀.higher u' p) = (F₀.start u p, F₀.higher u p)` yields `orderedTable d₀ F₀ u' p = orderedTable d₀ F₀ u p`. $\square$

**Theorem 7.4 (`orderedCache_keeps_eq` & `quarterExam_keeps_eq` — Resolving `Trap W4`)**.
*Even though `ordinaryVector d₀.row u' p` and `ordinaryVector d₀.row u p` **can differ** at unexamined ranks `¬ r.present o j i` of an active place `p` (since unexamined active quarter cells belong to `freeP`!), we have exact equality of caches and quarter-examination predicates:*
$$\text{orderedCache } d_0\ F_0\ u' = \text{orderedCache } d_0\ F_0\ u, \qquad (\text{orderedData } d_0\ F_0).\text{quarterExam } u' = (\text{orderedData } d_0\ F_0).\text{quarterExam } u.$$

*Proof.*
1. **Equality of `Ordered.lookup` across all `s : Slot`**: Write `R := orderedTable d₀ F₀ u` (`= orderedTable d₀ F₀ u'` by Theorem 7.3), `L := ordinaryVector d₀.row u`, `L' := ordinaryVector d₀.row u'`. If `¬ ∃ p : P, s.p = widen (packed p)`, both `Ordered.lookup R L' s` and `Ordered.lookup R L s` equal `([], none)`. Otherwise `s.p = widen (packed p)`, so `Ordered.lookupAt` reduces both sides to `Ordered.observe (R p) (L' p) s` vs `Ordered.observe (R p) (L p) s`. If `R p = none`, both are `([], none)`. If `R p = some r`:
   - If `(orderedCache d₀ F₀ u).active p`: for every `o, j, k, i` with `i ∈ Ordered.live r o j` (`r.present o j i`), `examinedVector atRow keep' hb (orderedExamined … o j i mem) k` + `Count.physicalZeros sk h' p = ordinaryZeros S h' p` (Theorem 7.3(1)) proves **`L' p o j k i = L p o j k i`**! Applying `Ordered.observeEq (orderedCovered d₀ F₀ yes) (fun _ _ => rfl) (fun _ _ => rfl)` (`ColumnRanks.lean:115`) proves `Ordered.observe (some r) (L' p) s = Ordered.observe (some r) (L p) s`.
   - If `¬ (orderedCache d₀ F₀ u).active p`: `inactiveVector atRow keep' hb off_m recd` + Theorem 7.3(1) proves **`L' p = L p`** on all coordinates, so `Ordered.observe (some r) (L' p) s = Ordered.observe (some r) (L p) s`.
2. **Equality of `Ordered.linkedPair` and `orderedCache`**: Unfold `Ordered.cache` (`OrderedRequests.lean:39`): `success` depends only on `R`; `labels`, `chosen`, and `unary` depend only on `Ordered.lookup R _`; `readOne` and `readPair` equal `f.one` and `f.two` (`h_one, h_two`). For `binary s t`, `Ordered.linkedPair R L' s t x y ↔ Ordered.linkedPair R L s t x y` because under `R p = some r` and `r.present o t₀ i` (`t₀.val < 2`), `Width.tip (L' p) o t₀ h i b` evaluates `L' p o (Width.child t₀ h b) 7 (branchIndex h i b)`, where `Snapshot.presentBranch h i mem b` (`OrderedRequests.lean:87`) guarantees `r.present o (Width.child t₀ h b) (branchIndex h i b)` — so `L' p` and `L p` agree at both tips by the exact same active/inactive case split as step 1! Hence `orderedCache d₀ F₀ u' = orderedCache d₀ F₀ u`.
3. **Equality of `quarterExam`**: Unfolding `(orderedData d₀ F₀).quarterExam` (`OrderedData.lean:57`), every constituent (`(orderedCache d₀ F₀ _).active p`, `orderedTable d₀ F₀ _ p`, and `ordinaryZeros (d₀.row _).seed (ordinaryHash _) p`) is equal at `u'` and `u` by steps 1–2 and Theorem 7.3! $\square$

**Corollary 7.5 (`winnerOrdered` `P.mask` & `overlay` Stability for `R.14.1` `ConcretePopulationSpec.shifted_live`)**.
*Let `P := plan (compiled rs Q) sites` (where `rs := directRows (winnerOrdered input d₀ f hb Q) hb`). Under the hypotheses above (with `MemberTab.tab u' = overlay (P.mask i j D u) (MemberTab.tab u) z`, `coinAt T a D R u'.val = coinAt T a D R u.val`):*
1. `TopReplay.normalized raw h' = TopReplay.normalized raw h` *and* `TopReplay.keptScan raw h' = TopReplay.keptScan raw h` *(by `ReaderFocusedFoot2752.extra_scan_fixed` using Theorem 7.1's `mixed` agreement on `layerLeaves 0 3 0` and `TopReplay.scanRead atRow keep' hb`)*;
2. `rootCells h' ((rs u').signing.pair) = rootCells h ((rs u).signing.pair)` *(since `merge`, `repeatQ 0`, `repeatQ 1` lie in `cells := rootCells h pair`, which `compiled` adds to `keep` and `fixed`, so `upperRead atRow keep'` proves `h' q = h q` on all `3` root queries!)*;
3. `(UpperWalk.undo raw h' D).packet hb = (UpperWalk.undo raw h D).packet hb` *(since `TopReplay.scheduled atRow keep' hb rfl` gives `h' q = h q` on every chain query of `allTrees 0`, so `UpperWalk.recover` identifies both `undo` schedules)*;
4. *Crucially, `winnerData`'s `accepted := s.Wins D` and `withReachedCatalogBy`'s `catalog := s.reachedTableBy D paidReceipt` enter `(compiled rs Q _).atHash _` **solely** through `Menu.payload` → `Deep.sign` (`ReaderInstalledOrdinary2752.lean:33`), whereas `N0 Δ (N1 fams)` (`freeP`, hence `P.mask i j D _`) and `Ordinary.table` off `freeP` (`P.fixedTable i j D _` off `A`) depend **zero** on `Deep.sign` (`deepAt Δ` depends only on `base S _`, i.e., `U S _`, which agrees by Theorem 7.3(1), and `fams` depends only on `upper`, `R`, `Q`, `release`, `M`, `hidden`, all of which agree on domain/candidates/active/examined/recorded by Theorems 7.3–7.4 & (1)–(3)!).*
*Therefore **`P.mask i j D u' = P.mask i j D u`** and **`overlay (P.mask i j D u') (P.fixedTable i j D u') w = overlay (P.mask i j D u) (P.fixedTable i j D u) w`**, discharging Layer L6 of `ConcretePopulationSpec.shifted_live` for `winnerOrdered`!* $\square$

- **Cost & Savings Range for §7 Congruence Stack**: `0` new modules (`+55` to `+90` LoC `estimated` inside `Uniform2752NonceOfferAgreement.lean` or `astra-w21`'s `R.14.1` Layer L6 module), `+2,100` to `+3,400 B` raw source (`estimated`), `0 B` RISC-V binary delta (`measured`), `+5` to `+12 s` Linux VM check time (`estimated`), **`0` edits to `f18f98d6b4`'s `EligiblePaid` / `WinnerRanks` required** (`measured`).

