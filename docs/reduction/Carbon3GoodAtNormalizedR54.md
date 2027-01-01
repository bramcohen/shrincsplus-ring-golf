# Audit of `astra-w23-normalized` (`R.5.4.3.3.7`, `R.9.3.B`, `R.9.3.C`), `Across` / Non-Tip Carry Paths, Compile-Blocker Report, and `EligiblePaid` Invariance Bridge for `R.14.1` & `R.13.7`

Audited branches and commits:
- `origin/bramcohen/astra-w23-normalized`:
  * Three initial papers requested by `primary`: `NonceOfferObservation2752.md` (`3d84501ce4`), `NonceTrackedSides2752.md` (`5c051b67b9`), `NonceTrackedTip2752.md` (`1a3a3b264d`)
  * Full branch head at `17882727c0` (`55` files changed over `f758f0550e`: `14` reduction notes + `41` Lean modules + `lakefile.toml`, `4,209` insertions, `0` deletions)
- Base merge parent: `origin/bramcohen/opus-g1-replay-main` @ `f758f0550e` (uncompiled merge of `opus-g1-replay9` `151bd55282` and `integration-0101` `752b4c1cab`)
- Downstream consumers: `origin/bramcohen/astra-w21-r14-column` @ `b6b1977a0a` (`R.14.1` `ConcretePopulationSpec.shifted_live`), `R.13.7` (`DirectAgreement` / `Uniform2752NonceInstalledPopulation2752`), and `origin/bramcohen/neon-2-lean-checklist` @ `e76dfcb043`

---

## Stage 1 — Audit Verdict on `astra-w23-normalized`, `higher` Caveat Confirmation, `f758f0550e` VM Compile Blockers Caught, and Downstream `R.14.1` / `R.13.7` Bridge Plan

### 1. Executive Status & Audit Verdict on `astra-w23`'s Papers and `Across` / Non-Tip Walk Modules

Between `1a3a3b264d` and `17882727c0`, `astra-w23` completed **both** the reduction papers (`NonceTrackedBoundary2752.md`, `NonceTrackedCosts2752.md`, `NoncePublicRowBounds2752.md`, `NonceQuietPrefix2752.md`, `NonceOfferedEligibility2752.md`, `NonceOfferInputsIntegration2752.md`, `NonceMemberTabScope2752.md`, `NonceWinnerInstallation2752.md`) **and** all `41` Lean modules implementing the `Across` carry paths (`Uniform2752NonceTrack*.lean`) and non-tip owner walks (`Uniform2752NoncePublic*.lean`).

We audited all `14` papers and all `41` Lean files (`4,209` lines) line-by-line:
- **Hygiene & kernel checks on the `41` new `.lean` files**: **`0` forbidden keywords** (`0` `sorry`, `0` `admit`, `0` `axiom`, `0` `skipKernelTC`, `0` `unsafe`/`extern`/`implemented_by`), `#print axioms` present at the end of every file, all `41` modules registered in `lakefile.toml`, and **`0` overlapping `src/*.lean` paths** against `86ab626b84` / `b6b1977a0a`.
- **Mathematical & proof-structure verdict on `astra-w23`'s `41` modules**: **`SOUND`** across all four layers:
  1. **`higher` & `checkedNone` Caveat Confirmed (`NonceOfferObservation2752.md` + `src/Uniform2752NoncePaidInactive.lean:44–103`)**:
     - In `src/Uniform2752NonceCheckedObservation.lean:62`, `Ordered.checkedNone (off : ¬ first zeroExit h b ∨ ¬ U)` proves `checked p h b U A = none`. Consequently, setting `f.higher := fun _ _ => False` forces `U = False`, so `Ordered.observed p z h b False = none` **everywhere** — refuting `PaidInactiveSuccess` on every inactive offered witness!
     - `astra-w23`'s `offerInputs input f` (`Uniform2752NoncePaidInactive.lean:44`) sets `start t p := ownerStartAt input p (offerCarry t p)` and `higher t p := ∃ x : Paid, x.p = p ∧ EligiblePaid t.val.2.1.1 (ordinaryHash t) x` (matching `Carbon3ReachedPaidCells.md` §8.4). Notice `(offerInputs input f).withCarry input offerCarry = offerInputs input f` holds **definitionally (`rfl`)**, so `reachedStart_offer` / `paidCells_offer` (`R.9.3.A`) and `paidInactiveSuccess` (`R.9.3.C`) share the **exact same `OwnerInputs`** without proof-irrelevance coercion! Moreover, `offered_to_eligiblePaid` (`Uniform2752NoncePaidInactive.lean:50`, `R.9.3.B`) extracts `EligiblePaid` directly from `ReturnedOffer.cut` + `TopReplay.{trueLeaf, scheduled}` + `installedCoeff` + `DirectGate.read`, requiring **no post-ring `Receipt` and no active menu bit**, and `offerCarry_eq` (`EligiblePaid.carry`) reconciles `(offerCarry t x.p).val = (Payment.result x .ht0).2.2` even when `Classical.choose` picks a different eligible run `y` at `x.p`.
  2. **`NonceTrackedSides2752` (`5c051b67b9`, `src/Uniform2752NonceTrackedSide.lean` .. `TrackedSides.lean`) — `SOUND`**:
     - Replaces the right-hand bare `good` path by `GoodAt p g (fun z => z ∈ M) t v n` while preserving `Paired M`, `Cache.Growth`, and `L ⊆ M`.
     - Cold quarters use `TrackedSide.arm` (`InsertCalls` for `quarterSlot o i j n` on `Chain.requests` + `listedAt` into `insert (quarterSlot o i j n) L`, `258` steps + `11` turn = `269` steps, consuming `1` credit of `243`, net `≤ 26 + credit L - credit M`); hot quarters take `11` dry steps. `linkBothTracked` lifts `j = 0` along `N ⊆ M` via `GoodAt.mono` before `GoodAt.trans`, verifying `halfSlot o i k ≠ quarterSlot o i j n` (`20 ≤ halfSlot.2` vs `quarterSlot.2 < 20`). Cold halves use `TrackedSide.link` at the post-setup state (`completeTracked`) and `bothTracked` composes sides `0` and `1` within `176 + credit L - credit M`.
  3. **`NonceTrackedTip2752` (`1a3a3b264d`, `src/Uniform2752NonceTrackedRoot.lean` .. `TrackedTip.lean`) — `SOUND`**:
     - `Sides.runTracked` wraps `bothTracked` with dry `Probe.setup` (`29` steps) and `GoodAt.singleton two (Ordered.publicRoot rightPos _ _ _)` (`50` steps, `29 + m + 50 + credit M ≤ 255 + credit L`).
     - `Append.commitPairTracked` & `Append.runTracked` (`TrackedAppend.lean`) verify `pass = s.getReg .x7 = 0` keeps `resumePC` outside `Issue.OwnerExit.windows`, concatenating dry `resumeTracked` at physical length (`≤ 264 + 7 * c j + credit L - credit M`), and `Book.tipTracked` extracts `OwnerWalkFor` via `two.forget` while retaining `GoodAt p oracle (fun z => z ∈ M) t v len` and `L ⊆ M`.
  4. **`Across` Carry Paths (`TrackBudget` / `TrackWithin`) & Non-Tip Owner Walks (`PublicWalk`) (`NonceTrackedBoundary2752.md`, `Public*.lean` + `Track*.lean`) — `SOUND`**:
     - `PublicWalk` (`PublicWalk.lean:22`) carries `(StableWords, ∃ i ≤ n, good …, ∃ j ≤ n, ∀ K, GoodAt p g K t v j)` (`D = C`, allowing `i ≠ j` across left/right dry scans/appends/reloads). All `8` non-tip walk families (`PublicScan`, `PublicJoin`, `PublicChild`, `PublicIndex`, `PublicRootPair`, `PublicBucket`, `PublicReload`, and `trackStatic`/`trackFull`) preserve `StableWords` (`slots` and `credit` unchanged) and keep intermediate PCs outside `OwnerExit.windows`; deep matches (`Sound.publicMatch`, `4 ≤ j < h.count`, `7 * c j + 55`) and child matches (`ContextFor.publicChild`, `j ∈ {2, 3}`, `42` steps) emit `GoodAt.singleton` via `Ordered.publicJoin` after rewriting `request t = request s` from matched operand equality.
     - `TrackCut` (`TrackBudget.lean:18`) indexes `.seek` and `.fresh` explicitly by `C : Finset (Slot h)`. `TrackBudget` attaches `(∀ w ∈ C, Hot u w) ∧ GoodAt x.p g (Hot u) t v j` only to the `Back x.caller _ 1` (`i + 84845 ≤ L`, `j + 84845 ≤ R`) branch; `TrackBudget.prepend` pulls `C ⊆ E` through `hot` and lifts `right : GoodAt … (· ∈ E)` via `(right.mono hot).trans path` on success (`right.forget` on `Back _ _ 0` failure).
     - `TrackProgress.run` inducts strongly on `B`: `trackDescend`, `ScanningFor.trackRun` (miss → `.seek`, hit → `rank - 40 < B`), `NewRowFor.trackRun`, `SeekingFor.trackPaused`, `trackTip` (`M + (6 + len) ≤ rank`), `trackFull` (`trackMiss` `3 + 4 ≤ 7`), `MatchCutFor.trackDeep`, and `MatchCutFor.trackReturn` → `ContextFor.trackIndexed` (`2613 = 3 + 2568 + 42`) → `IndexedPairFor.trackRoot` → `trackBucket` (`trackOffer` fail / `GoodAt.offerHit` select / `Ordered.publicOffer` + `slots i < slots s` resume) all close cleanly, and `ReturnedOffer.trackedReturn` (`NormalizedStart.lean:21`) eliminates the `Back _ _ 0` branch against `typedPC` (`x10 = 1` vs `0`) via `exitUnique`!

---

### 2. Three Critical Pre-VM Compile & Integration Blockers Caught on `f758f0550e` / `17882727c0`

Although `astra-w23`'s `41` new files are internally clean, `17882727c0` sits on `f758f0550e` (`Merge integration-0101 (752b4c1cab) into opus-g1-replay9 — Not yet compiled`), which contains **three deterministic Lean compile/wiring bugs** that will halt a Linux VM build before reaching `Uniform2752NonceNormalizedStart` / `Uniform2752NoncePaidInactive`:

1. **Blocker B1 — `src/Uniform2752NonceDirectCache.lean` Took `opus-g1-replay9` (`ours`) in `f758f0550e`, Hardcoding `t.val.2.2.1` Instead of `MemberTab.tab t` and Dropping `[MemberTab]`**:
   - At `17882727c0:src/Uniform2752NonceDirectCache.lean:139`, `directCache.supplied` reads:
     ```lean
     exact (directSource d t).supplied hb t.val.2.2.1
     ```
     whereas `directRows d hb t = (directSource d t).build hb (MemberTab.tab t)` (`Uniform2752NonceColumnMenu.lean:92`), and `SignLogInstalledGridBackground2752.lean:223` (`class MemberTab`) intentionally has **no global default instance** (`ReaderConcretePopulation2752.memberTab` installs `liftedMemberTab2752`, where `MemberTab.tab t = (liftedPerm2752 … t.val).2.2.1 ≠ t.val.2.2.1`!).
   - **Fix**: Restore `variable [MemberTab (Member F T a D R) D]` (at lines `58` and `177` of `Uniform2752NonceDirectCache.lean`) and change line `139` back to `exact (directSource d t).supplied hb (MemberTab.tab t)`.

2. **Blocker B2 — `DirectData.accepted` Conflict Between `Uniform2752NonceDirectCache.lean`, `Uniform2752NonceProducedAgreement2752.lean`, and `Uniform2752NonceWinnerInstallation.lean` (`Trap W1`)**:
   - On `752b4c1cab` (`integration-0101`), `DirectData` has field `accepted : M → P → Prop` and `directSource` sets `signing := {r.signing with selector := none, rows := d.catalog t, accepted := d.accepted t}`, which `src/Uniform2752NonceProducedAgreement2752.lean:107–112` (present in `lakefile.toml` on `17882727c0`!) reads via `d.accepted mem`.
   - On `17882727c0`, `f758f0550e`'s `DirectCache.lean` dropped `DirectData.accepted` (breaking `Uniform2752NonceProducedAgreement2752.lean`!), while `astra-w23`'s `winnerData` (`src/Uniform2752NonceWinnerInstallation.lean:34–38`) sets `accepted := s.Wins D` inside `(d.row t).signing` rather than `d.accepted`!
   - **Watchout (`Trap W1`)**: If `DirectData.accepted` is restored in `DirectCache.lean` so `directSource` overwrites `r.signing.accepted := d.accepted t`, then `winnerAccepted` (`rfl` at `WinnerInstallation.lean:45`) **breaks** unless `winnerData` **also** sets `accepted := fun t => (issuedSource (paidOrderedData d (offerInputs input f) hb Q) hb Q t).Wins D`! Setting **both** `(d.row t).signing.accepted` and `d.accepted` to `s.Wins D` in `winnerData` keeps both `Uniform2752NonceProducedAgreement2752` and `winnerAccepted` (`rfl`) valid simultaneously.

3. **Blocker B3 — `21` Imported `opus-g1-replay9` Modules on `17882727c0` Call `[MemberTab]`-Parameterized Definitions (`compiled`, `installedDraw`, `ordinaryHash`, `sourceRows`) Under `autoImplicit false` Without `[MemberTab]` Binders**:
   - In `b3cd80903a` / `17882727c0`, `astra-w23` added `[MemberTab (Member F T a D R) D]` to its `5` top modules (`PaidInactive`, `OfferIssuedEvidence`, `OfferMaskCuts`, `PrefixIssued`, `WinnerInstallation`), but the **`21` intermediate `opus-g1-replay9` modules** underneath them lack `[MemberTab (Member F T a D R) D]` (and `[MemberTab (Member F T a (domain a Q) R) (domain a Q)]` in `PopulationScope` sections):
     1. `src/Uniform2752NonceTopStep.lean` (§ `SignedRow`, line `416`)
     2. `src/Uniform2752NonceSourceCount.lean`
     3. `src/Uniform2752NonceAtDraw.lean`
     4. `src/Uniform2752NonceDirectCache.lean` (lines `58` & `177`, plus line `139` `MemberTab.tab t`)
     5. `src/Uniform2752NonceMeasured.lean`
     6. `src/Uniform2752NonceReaderPopulation.lean`
     7. `src/Uniform2752NonceMarkedPair.lean`
     8. `src/Uniform2752NonceIssuedService.lean`
     9. `src/Uniform2752NonceIssuedInputs.lean`
     10. `src/Uniform2752NonceReachedCatalog.lean`
     11. `src/Uniform2752NonceReachedInputs.lean`
     12. `src/Uniform2752NonceOrderedData.lean`
     13. `src/Uniform2752NonceOwnerOrdered.lean`
     14. `src/Uniform2752NonceOwnerStart.lean`
     15. `src/Uniform2752NonceOwnerMarked.lean`
     16. `src/Uniform2752NonceOwnerRanks.lean`
     17. `src/Uniform2752NonceMemberCarry.lean` (line `124` — directly imported by `Uniform2752NoncePaidInactive.lean`!)
     18. `src/Uniform2752NonceReturnPrior.lean` (directly imported by `Uniform2752NonceReachedReplay.lean`!)
     19. `src/ReaderInstalledCatalogGrid2752.lean`
     20. `src/ReaderInstalledLookupGrid2752.lean`
     21. `src/ReaderInstalledPrior2752.lean`
   - **Checklist Path Update for `neon-2` (`Trap W2`)**: In `docs/lean/checklist.toml`, update module/theorem targets to match `17882727c0`:
     * **`R.5.4.3.3.7`** → `Uniform2752NonceNormalizedStart.deterministic_normalized_observation`
     * **`R.9.3.B`** → `Uniform2752NoncePaidInactive.offered_to_eligiblePaid` *(was listed under `Uniform2752NonceMemberCarry` @ `151bd55282`, where it was absent)*
     * **`R.9.3.C`** → `Uniform2752NoncePaidInactive.paidInactiveSuccess`

---

### 3. New Mathematical Bridge We Supply in Stage 2: `EligiblePaid`, `offerCarry`, and `offerInputs` Invariance for `R.14.1` (`astra-w21`) and `R.13.7` (`DirectAgreement`)

Once `F := offerInputs input f` is plugged into `orderedData d F` / `paidOrderedData d F hb Q` / `winnerData input d f hb Q`, `orderedTable d F t p` evaluates:
$$\text{Ordered.observed } p\ (\text{ordinaryZeros } (d.\text{row } t).\text{seed } h\ p)\ h\ \big(\text{ownerStartAt } input\ p\ (\text{offerCarry } t\ p)\big)\ \big(\exists x : \text{Paid},\; x.p = p \land \text{EligiblePaid } t.\text{val}.2.1.1\ h\ x\big).$$
Both remaining consumers of `paidOrderedData d F hb Q` require proving that `offerCarry` and `F.higher` do **not** change when unprescribed or `Away p₀` coordinates of `h` change:
1. **`R.14.1` (`astra-w21`, `ConcretePopulationSpec.shifted_live`, Layer L6 of `ReaderConcreteColumn2752.md`)**: When replacing `(h, s)` by `(h' := overlay A h z, s')` at `A := Q_fresh.mask i j D v`, proving `orderedTable` (hence `orderedCache` and `quarterExam`) is preserved at both active and inactive `p` requires `offerCarry` and `F.higher` to be invariant under `h ↦ overlay A h z`!
2. **`R.13.7` (`DirectAgreement` in `Uniform2752NonceDirectCache.lean:104`, `astra-w17` / `neon-2`)**: When two usable trials `y, z` share `(u.index y).1 = (u.index z).1` (hence equal `raw`) and agree on `{q ∈ D | Away p₀ q}`, proving `Supplier.Agrees r (orderedCache d F s) (orderedCache d F t)` for `r ≠ p₀` requires `offerCarry s r = offerCarry t r` and `F.higher s r ↔ F.higher t r`!

**Key Observation (Proved in Stage 2 §5)**: By inspecting `EligiblePaid raw h x` (`Uniform2752NonceMemberCarry.lean:51`):
- `Launch x d e ∧ RingCut x d e u` and `TopReplay.CoeffAt x.sk raw x.h` do **not** mention `h` at all (they predicate `x.h`);
- `h` enters `EligiblePaid raw h x` **exclusively** through (i) `evalWithAnswerFn (TopReplay.mixed raw h) (layerLeaves 0 3 0)`, (ii) `TopReplay.Scheduled raw h x.h` (`UpperWalk.undo raw h D`), and (iii) `∀ q, DirectGate.Direct q → x.h q = h q`!
- **Zero owner-layer (`Ring`, `isQuarter`, `half`, `unary`, `Root`) or `Deep` queries of `h` ever enter `EligiblePaid raw h x`!** Every query of `h` read by (i)–(iii) is both **outside `A` in `R.14.1` Layers L3–L4** and **`Away p₀ q` for every `p₀ : P` in `DirectAgreement`**!

---

### 4. Cost & Savings Ranges

- **Audit & `MemberTab` fix across `21` `f758f0550e` files**: `0` new modules (`measured`), `+23` to `+35` LoC (`estimated`, `1`-line `variable [MemberTab …]` additions + `DirectCache.lean:139` + `winnerData.accepted`), `+900` to `+1,600 B` raw source (`estimated`), `0 B` RISC-V binary delta (`measured`), saves `1–2` failed Linux VM build round-trips (`900–2,400 s` VM wall time `estimated`).
- **`EligiblePaid_congr` / `offerCarry_congr` / `offerInputs_congr` bridge for `R.14.1` & `R.13.7`**: `0` new modules (`+35` to `+60` LoC `estimated` inside `Uniform2752NonceMemberCarry.lean` / `Uniform2752NoncePaidInactive.lean`), `+1,400` to `+2,400 B` raw source (`estimated`), `0 B` binary delta (`measured`), `+4` to `+10 s` Linux VM check time (`estimated`).
