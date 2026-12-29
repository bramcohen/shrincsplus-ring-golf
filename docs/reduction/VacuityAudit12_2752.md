# Vacuity audit 12: failure-log reader chain against `images2752 = SignerLog.sub`

Audit against `main` at `9f249f7657f4173b7022e5bd74abf23d7c10d16d`, checking the
failure-log reader chain across three branch tips and their active producer
dependencies against the rebound 2,752-byte submission `images2752 = SignerLog.sub`:

1. **Checked failure-log reader chain (`a237b0c9f827c40e660692ab355760847de67a3a`,
   extending `dcd4c882d22f6b2d30b64368269d15c265536a3b`, merge-base
   `62db63a3f67802b7626f137eadbb67c297a927b6`):**
   * Top-level failure-log reader and assembly:
     `src/Uniform2752ReaderLog.lean` (`LogReader`),
     `src/Uniform2752ReaderLogAssembly.lean` (`retained_transfer`,
     `Log.preparedReader`, `Log.physicalReader`),
     `src/Uniform2752ReaderLogPrice.lean` (`priced_source`),
     `src/Uniform2752ReaderLogSource.lean` (`completed_source`),
     `src/Uniform2752ReaderLogDestination.lean` (`destination`, `transfer`),
     `src/Uniform2752ReaderLogCompleted.lean` (`completedReader`), and
     `src/Uniform2752ReaderLogRouted.lean` (`RoutedLeaf`, `routedReader`).
   * Physical panels, 4-family gate, board, packet links, and accounts:
     `src/Uniform2752ReaderPanels.lean` (`ReaderLeaf`, `panels`),
     `src/Uniform2752ReaderPanel.lean`, `src/Uniform2752ReaderTicket.lean`,
     `src/Uniform2752ReaderSheet.lean`, `src/Uniform2752ReaderSites.lean`,
     `src/Uniform2752ReaderGated.lean`, `src/Uniform2752ReaderBoard.lean`,
     `src/Uniform2752ReaderLogBoard.lean` (`PreparedLeaf`),
     `src/Uniform2752ReaderFour.lean` (`Four`),
     `src/Uniform2752ReaderFamilyHit.lean` (`Four.Setup`, `Four.board`, `Four.price`),
     `src/Uniform2752ReaderShift.lean` (`Panel.exchange_schema`),
     `src/Uniform2752ReaderPacketLinks.lean`, `src/Uniform2752ReaderNonce.lean`,
     `src/Uniform2752ReaderHits.lean`, `src/Uniform2752ReaderRoute.lean`,
     `src/Uniform2752ReaderRouted.lean`, `src/Uniform2752ReaderHistoryLinks.lean`,
     `src/Uniform2752ReaderFirstIndex.lean`, `src/Uniform2752ReaderForward.lean`,
     `src/Uniform2752ReaderOrdered.lean`, `src/Uniform2752ReaderFee.lean`,
     `src/Uniform2752ReaderInputBill.lean`, `src/Uniform2752ReaderLogInputs.lean`
     (`FourLeaf`), `src/Uniform2752ReaderAccounts.lean`, and
     `src/Uniform2752ReaderLogAccounts.lean` (`FourLeaf.account`, `budget`,
     `counted`, `seeds`).
   * Replicated completion and issue-machine transfer layer:
     `src/KeyAndIssues2752.lean`, `src/ReaderIssueMachine2752.lean`,
     `src/ReaderIssueTape2752.lean`, `src/ReaderKeptFacts2752.lean`,
     `src/ReaderDestination2752.lean`, `src/ReaderPermuted2752.lean`,
     `src/ReaderReplica2752.lean`, `src/ReaderReplicaLeaves2752.lean`,
     `src/ReaderInitialLaw2752.lean`, `src/ReaderSourceLaw2752.lean`,
     `src/ReaderSourcePrice2752.lean`, `src/ReaderUsable2752.lean`,
     `src/ReaderLeafCount2752.lean`, `src/ReaderMatch2752.lean`,
     `src/ReaderCompletion2752.lean`, `src/ReaderCompletionCount2752.lean`,
     `src/ReaderCompletedMaps2752.lean`, `src/ReaderCompletedGrid2752.lean`,
     `src/ReaderCompletedAtoms2752.lean`, `src/ReaderExchangeLaw2752.lean`, and
     `src/ReaderTestTransfer2752.lean`.
2. **Key-record transport and constructor port
   (`109caa7db42ef617eb18bb2b88905d706f70b027`, extending
   `e35d0f46e6220fe0b3fec30e50de86f1ed8c73b6`, merge-base
   `0e72c7a86b3a3f03923eb22e3621a5064b0a96ee`):**
   `src/Uniform2752ReaderRecord.lean` (`FineRecord`, `fineMap`, `RowFactors`,
   `fixedFactors`), `src/Uniform2752ReaderLogRecord.lean` (`LogReader.ofRecord`),
   and updated `src/Uniform2752ReaderAssembly.lean` and
   `src/Uniform2752ReaderPhysical.lean` matching `main`'s post-`0aac0c1c7` /
   `d22406776` `Reader2752` interface (`src/Uniform2752SecurityImages2752.lean:77`).
3. **Submission split rebinding `images2752` to `SignerLog.image`
   (`99793591a0cf8dc713a4a0506d96c20002b0dc53`):**
   `src/Images2752.lean` (`images2752 := submission Keygen.Image2752.image
   SignerLog.image Verifier.image`, `legacy2752`), `src/SignLogImage2752.lean`
   (`SignerLog.sub_eq : sub = images2752 := rfl`), `src/SecurityClose2752.lean`,
   and pre-`0aac0c1c7` `src/Uniform2752ReaderConvert.lean`.

Every module and open hypothesis is audited on four criteria:
**(1) satisfiability** on the actual `72,984`-byte failure-log submission
`images2752 = SignerLog.sub`, **(2) Lean binder and interface fit** across all
layers and `main`, **(3) circularity / hidden assumptions**, and **(4) producer
inventory** across `main` and active branches.

---

## Summary verdict

All `120` scanned Lean modules across the three branches contain **zero** banned
tokens (`sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`,
`extern`, `unsafe`, `#eval`), and both accompanying finite check scripts
(`docs/reduction/scripts/reader_log_assembly2752.py`: `117,649` walks;
`docs/reduction/scripts/reader_gate_bill2752.py`: `4,096` adaptive exchanges,
`28` row cases, `128` first-side tests) pass cleanly. **No circularity** was
found anywhere in the chain.

### What works cleanly

1. **Top-level key-record bridge (`LogReader.ofRecord` → `Reader2752` → `SecurityClose2752`):**
   `LogReader.ofRecord` (`e35d0f46e6:src/Uniform2752ReaderLogRecord.lean:34`)
   cleanly upgrades `LogReader a Q` to `main`'s post-`0aac0c1c7`/`d22406776`
   `Reader2752 a Q` (`K`, `keyRec`, `W2752rec`, `Bx := FineRecord r.Dm K`,
   `recMap := fineMap r.Dm κ`). Because `SignLogImage2752.sizes_same :
   SignerLog.sub.sizes = images2752.sizes := rfl` already holds on `main`,
   `Adversary images2752.sizes` and `Adversary SignerLog.sub.sizes` unify
   definitionally; after `99793591a0`, `SignerLog.sub_eq.symm :
   images2752 = SignerLog.sub` (`rfl`) discharges `same` immediately. With fixed
   canonical chain endpoints (`K = Unit`, `κ = fun _ => ()`, as in
   `24322b5aa2:src/Uniform2752ReaderRowData.lean`), `fixedFactors`
   (`e35d0f46e6:src/Uniform2752ReaderRecord.lean:45`) supplies `RowFactors`.
2. **Bypass of `Completeness` / `Issued.Signing` in `routedReader` and
   compatibility of `[722181, 898520]` `FirstPass` rows with `SignerLog.image`:**
   * `LogAssembly.retained_transfer` (`Uniform2752ReaderLogAssembly.lean:35`)
     requires full `SignerLog.sub.Completeness`, whereas `routedReader`
     (`Uniform2752ReaderLogRouted.lean:119`) routes through
     `installedWin_permuted` (`ReaderIssueMachine2752.lean:66`) and requires only
     the two probability bounds `key ≤ 717 / 2^142` and
     `tail ≤ 1 / 2^395` on `lossAndSign SignerLog.sub lost sk m`, completely
     decoupling the security reduction from `Issued.Signing`.
   * `UpperFacts` and `OwnerFacts` (`src/Uniform2752MaskFirstFacts.lean:45, 68`)
     test first-pass exhaustion at the priced offer prefixes
     `(data ℓ).offers = [722181, 898520, 1090041, 1328199]`
     (`src/Uniform2752ScreenCensus.lean:24`). Because `722,181 < 1,150,000` and
     `898,520 < 1,100,000`, and `SignerLog.image` preserves the alternating-pair
     discovery prefix while turning 14-refusal callbacks into local stage retries
     logged at `0x58200` / bitmaps, every row outside `productFail` already
     succeeds within its `[722181, 898520, 1090041, 1328199]` prefix on
     `SignerLog.image`.
3. **4-family gate, `enlarged` ticket replay, linked packets, and `FourLeaf` bill:**
   `Panel` (`enlarged sz` ticket encoding of `Lookup × Option (Signature sz)`),
   `Gated.replay`, `Board.decoded`, `PreparedLeaf.coupled`, `PreparedLeaf.replay`,
   and `FourLeaf.account` (`Uniform2752ReaderLogAccounts.lean:41–68`) compose
   cleanly. In particular:
   * `middlePrice` (`Uniform2752ReaderFee.lean:28`) is definitionally
     `(1 + 1/2^60) * Probe.ceiling = readerGamma'` (`src/ReaderPath2752.lean:54`),
     so `FourLeaf.budget` and `FourLeaf.counted` match the `budget` and `cnt`
     premises of `installedPath2752` (`src/ReaderPath2752.lean:93`).
   * `PacketLinks.Allowed` (`Uniform2752ReaderNonce.lean:24`:
     `(p.layer = 1 ∧ p.leaf < 992) ∨ (p.layer = 2 ∧ p.leaf < 512)`) matches
     2,752's exact doubled-leaf verifier geometry (`HT1` has `992` leaves,
     `HT2` has `512` leaves, and `VerifyPlan.candidate.doubled` is `true` only at
     layers `1` and `2`, `src/VerificationLeafRun.lean:155`).
   * All five linked packet classes (`Pk.merge p`, `Pk.repeatQ 0 a`,
     `Pk.repeatQ 1 b`, `Packet.query p`, `Packet.repeatQuery p a`) are 1-block
     tag-`0` queries (`q.1 = 0`, `q.2.toNat % 256 = 0 ∉ {1, 2, 231}`), so they lie
     in `Bank.book`, satisfy `Shape q` (`RecShape` / `UpShape`), and are disjoint
     from framed queries and `padding` (`Gated.Clear`).

### Blocking & structural issues uncovered (with exact fixes)

1. **BLOCKING QUANTIFIER / FIBER-EXCHANGE CONFLICT IN `LogDestination` →
   `LogCompleted` → `LogRouted` (`step : ∀ w j, C (w, j) → C (w, j)` vs
   `ReaderGrid2752` / `installedPath2752`):**
   * `LogDestination.destination` (`Uniform2752ReaderLogDestination.lean:53`),
     `completedReader` (`Uniform2752ReaderLogCompleted.lean:62`), and
     `routedReader` (`Uniform2752ReaderLogRouted.lean:136`) require a
     **per-exterior** injection `step : ∀ w j, C (w, j) → C (w, j)` (`inj : ∀ w j,
     Function.Injective (step w j)`), keeping `w : E` fixed.
   * However, `installedPath2752` (`src/ReaderPath2752.lean:96, 108`),
     `installedPath2752_gates` (`src/ReaderGrid2752.lean:141–145`), and
     `installedPath2752_gates_pop` (`23348c9ae1:src/ReaderResidual2752.lean:592`)
     require **one shared service walk `(Δω ω, dω ω, tω ω, xω ω)` per exterior
     `ω : {ω : Copies C // keep ω.1}`** across all `(l, u) ∈ Fin (2^128) ×
     Fin (2^128)` so that genuine form hits `IGen` sum to `2^128 * J(ω)`
     (`Fj` in `src/ReaderPath2752.lean:168`).
   * **Why no choice of `(E, C, step)` satisfies both simultaneously:**
     * If the `(Q - 6)`-word suffix tape `d` (from `obs`) is placed in the
       exterior `w : E`, then at fixed `w` (`d` fixed), the coupled destination
       table `PreparedLeaf.installed` (`destS … T d`) overwrites every queried
       free cell `k_i` with the fixed constant `d i`. As `c` varies over
       `C (w, j)` at fixed `w`, `destS` is many-to-one (not uniform on `Nfree`),
       whereas `x w j (step w j c)` for injective `step w j` has the unexchanged
       full-support distribution on `C (w, j)` — so `destination` cannot equal
       `gridDest`! (The bijection `Coupled.exchange` in
       `src/Uniform2752CoupledExchange.lean:64` and `Panel.exchange_schema` in
       `Uniform2752ReaderShift.lean:94` swaps `(T|_N, d) ↦ (dest S T d, tape' S T d)`
       jointly, changing `d`.)
     * Conversely, if `d` is placed inside the completion `C (w, j)` so `step w j`
       can apply `Coupled.exchange` to `(T|_N, d)`, then an element
       `ω = ⟨w, f⟩ : Copies C` (`f : ∀ i, C i`) assigns **different** tapes
       `d_{l,u} = (obs w (l, u) (f (w, (l, u)))).2.2` to different pairs `(l, u)`,
       violating `dω : {ω // Us ω} → Tp N` and invalidating the per-exterior `J`
       collision bound.
   * **Exact fix (already proved on `0a969c463b`):**
     `src/ReaderDestinationMatch2752.lean` and
     `src/ReaderDestinationGrid2752.lean` (`0a969c463bb29bd5cccae505eb98d1205850237c`)
     already solve this exact problem by replacing fiberwise `(step, inj)` with
     `y : ∀ w j, C (w, j) → ReaderSample D` and `PreservesInstalled C x
     (fun j => installBase D σ … (readerKey j.1 j.2)) y` (averaging over both
     `w : E` and `c : C (w, j)` at each pair `j`), producing a pair-preserving
     grid permutation `d : Equiv.Perm (ReaderPopulation (Copies C))` across
     exteriors. Because `step` is **never used** in
     `Uniform2752ReaderLogSource.lean` (`completed_source`), replacing
     `(step, inj)` by `(y, PreservesInstalled)` in `LogDestination`,
     `LogCompleted`, and `LogRouted` (~15 lines total) completely resolves the
     conflict.
2. **FREE-GATE REGISTRATION TRAP IN `Board.route` (`FreeGate b.gates` vs
   `gateAt = none` for linked PK and double-tip packets):**
   * `Board.route` (`Uniform2752ReaderBoard.lean:51`) passes `free := FreeGate b.gates`
     into `PacketLinks.physical`. By `src/Uniform2752CoupledGate.lean:105`,
     `FreeGate fams q` is **`∃ s, gateAt fams q = some s ∧ ¬ (fams s.1).Presc s.2`**
     — a query with `gateAt fams q = none` has `FreeGate = False`!
   * Therefore, for `PacketLinks.double_hit` (`Uniform2752ReaderNonce.lean:119`)
     and `Route.public_hit` (`Uniform2752ReaderHits.lean:51`) to fire (and for
     R9's backwards descent `GateDescentTrace` to extract linked marks), **every**
     unprescribed 1-block `Pk.merge`, `Pk.repeatQ 0`, `Pk.repeatQ 1`, and
     `Allowed` `Packet.query` / `Packet.repeatQuery` query **must be registered
     inside `R.cells ∪ U.cells` with `Presc = False`**. Leaving unprescribed
     linked queries outside `R.cells ∪ U.cells` (`gateAt = none`) still satisfies
     `coupled_full4` (answering fixed background `bg q`), **but** silently makes
     `FreeGate = False`, turns their `Route.stage` into `.other` (`Board.missed`
     = `.skip`, no tape exchange and no target mark), and makes R9's
     `GateDescentTrace` unsatisfiable on verifier PK/double-tip forgeries.
     Note that `ReaderChainU2752.withChain` (`2e3d4d67cd:src/ReaderChainU2752.lean:67`)
     populates only `chainCells ∪ U0.cells`, so `U0.cells` (or `R.cells`) must
     explicitly include those five linked packet classes (plus free upper
     tree/judge/owner block cells).
3. **CROSS-BRANCH MERGE & PRODUCER RECONCILIATION (`99793591a0`, `a237b0c9f8`,
   `109caa7db4`, `69ccc596d1`, `23348c9ae1`, `a0a422f2e4`):**
   * **Obsolete converter on `99793591a0`:** `src/Uniform2752ReaderConvert.lean`
     (`LogReader.toReader2752` on `99793591a0`) targets pre-`0aac0c1c7`
     `Reader2752` (missing `K`, `keyRec`, `Bx`, `recMap`) and will not compile on
     current `main`; drop it in favor of `src/Uniform2752ReaderLogRecord.lean`
     (`LogReader.ofRecord` on `e35d0f46e6` / `109caa7db4`).
   * **Two stale files on `a237b0c9f8`:** `src/Uniform2752ReaderAssembly.lean` and
     `src/Uniform2752ReaderPhysical.lean` on `a237b0c9f8` also construct
     pre-`0aac0c1c7` `Reader2752`. Replacing those two files with their updated
     versions on `109caa7db4` (the other seven files in `109caa7db4` are
     byte-identical to `a237b0c9f8`) makes the combined `a237b0c9f8 + 109caa7db4`
     tree compile cleanly on `main` without altering `LogAssembly` (which only
     uses `failure_floor` and `active_exists` from them).
   * **`tail` producer status on `SignerLog.sub`:** `routedReader`'s `tail`
     premise (`Pr[= (false, none) | withRandomOracle (lossAndSign SignerLog.sub
     lost sk m)] ≤ 1 / 2^395`) is **satisfiable** on `SignerLog.image`, but as
     documented in `docs/reduction/VacuityAudit10_2752.md` §3, the active producer
     `SignLogMarkTail2752.tail` (`69ccc596d1`) currently routes through universal
     `ActualCover` / `Room a b` (falsified on `14` worst-case visits exceeding
     `2^36` steps) and states the probability on `CostBound.joint`
     (`withKeyEvent`) rather than `lossAndSign SignerLog.sub lost sk m` (needing a
     short monadic-equivalence wrapper once the step-budget tail exception is added).
   * **R9 & Row-F sign call floor on `SignerLog.image`:**
     `ReaderIssueLog2752` and `ReaderLastWriter2752` (`23348c9ae1`) are stated on
     `images2752` (which becomes `SignerLog.sub` by `rfl` after `99793591a0`),
     require a synchronization wrapper from `(Q - 6)`-step `Schema.service`
     agreement to `(Q - 2)`-step `priced` channel agreement via
     `Specializes.synchronize` (`Uniform2752ReaderTicket.lean:174`), and consume
     the `3,115,009` sign-call floor `hB` on **`SignerLog.image`**. The checked
     producer `src/SignCallFloor2752.lean` (`a0a422f2e4`) proves
     `3,219,371 ≥ 3,115,009` on `Signer.image` (`legacy2752`) and must be ported
     to `SignerLog.image` (where the `380,723 + 570,411 + 917,683 + 570,411 +
     780,143 = 3,219,371` hash-call lower bound is identical).

---

## Master audit table of open hypotheses and bridges

| # | Hypothesis / bridge & location | Satisfiable on `images2752 = SignerLog.sub`? | Exact Lean binder fit? | Quiet circularity? | Producer inventory (`main` & active branches) |
|---|---|---|---|---|---|
| 1 | `same : images2752 = SignerLog.sub` in `LogReader.ofRecord` (`e35d0f46e6:Uniform2752ReaderLogRecord:36` → `99793591a0:SecurityClose2752:47`) | **YES** (`rfl` once `images2752` is rebound to `SignerLog.image`). | **YES (`rfl`)** — `sizes_same` makes `Adversary images2752.sizes = Adversary SignerLog.sub.sizes` defeq; drop `99793591a0`'s obsolete `Uniform2752ReaderConvert.lean` and use `109caa7db4`'s `Assembly`/`Physical`. | **NO** | **PROVED** on `99793591a0` (`SignerLog.sub_eq.symm`) + `e35d0f46e6`/`109caa7db4` (`LogReader.ofRecord`). |
| 2 | `{K} (κ : SecretKey → K) (f : RowFactors κ r.Ut r.Us r.Ub r.Uo)` (`e35d0f46e6:Uniform2752ReaderRecord:30`, `Uniform2752ReaderLogRecord:35`) | **YES** — with fixed canonical chain endpoints (`d0 k = (allSched 0).d0 k`), `(Ut, Us, Ub, Uo)` are independent of `(ρ, sk)` (`K = Unit`, `κ = fun _ => ()`). | **YES (`rfl`)** — `fixedFactors` (`Uniform2752ReaderRecord:45`) builds `RowFactors` for `(ρ, sk)`-constant rows and supplies `FineRecord r.Dm K` / `fineMap` to `Reader2752`. | **NO** (`FineRecord` restricts to `readCells (layoutDeep D)`, enforcing real `ρ`-independence of `usable`). | `fixedFactors` proved in `e35d0f46e6`; `(ρ, sk)`-constant `Ut..Uo` constructed in `24322b5aa2` (`Uniform2752ReaderRowData.lean`). |
| 3 | `domain : logDomain a ⊆ D`, `coverLost`, `covers` (`a237b0c9f8:Uniform2752ReaderLogRouted:120, 137–139`) | **YES** — `logDomain a = InstallGame.domain (machinePrograms SignerLog.sub) a ∪ Bank.book` is finite, and `lost` / `lossAndSign` have finite query footprints. | **YES (`rfl`)** — `exists_issue_domain SignerLog.sub a lost (lossAndSign SignerLog.sub lost)` (`src/ReaderIssueDomain2752.lean:18` on `main`) produces `D` with `extra ∪ Bank.book ∪ domain ⊆ D`, `coverLost`, and `covers`. | **NO** | **DISCHARGED ON `main`** (`src/ReaderIssueDomain2752.lean:exists_issue_domain`, taking `extra := Bank.book` or any finite extra domain). |
| 4 | `Ut, Us, Ub, Uo` and `ft, fs, fb, fo` (`UpperFacts … 3/2/1`, `OwnerFacts`) (`Uniform2752ReaderLogRouted:114–124`, `src/Uniform2752MaskFirstFacts.lean:45, 68`) | **YES** — `(data ℓ).offers = [722181, 898520, 1090041, 1328199]` is a prefix of `SignerLog.image`'s `[1150000, 1100000, 1090041, 1328199]` search, and `SignerLog.image`'s 14-refusal local exit prevents early aborts. | **YES** — `RowDataC.Ut..Uo` (`24322b5aa2:Uniform2752ReaderRowData:205–208`, lifted as `fun _ _ => …`) match `LogReader`'s row types; `Uniform2752ReaderMachine` uses `images2752.image .sign` (`= SignerLog.image` after `99793591a0`). | **NO** (`issue` requires machine proof that `exhausted = false` off `short` forces non-zero return / `exitOne` on replacement block `v`). | Row definitions in `24322b5aa2` (`Uniform2752ReaderRowData.lean`); paper proof in `c61cd6667` (`ReaderFirstPass2752.md`, written against `Signer.image`, port to `SignerLog.image` straightforward); **no Lean producer yet** for `ft, fs, fb, fo` (`UpperFacts`/`OwnerFacts`). |
| 5 | `rows : RowsPremise D Ut Us Ub Uo` (`Uniform2752ReaderLogRouted:125`, `src/Uniform2752SecurityImages2752.lean:49`) | **YES (vacuously)** — satisfiable for arbitrary rows by `B₀ := RawTable × Seed D`, `record := id`. | **YES (`rfl`)** — `rowsPremise_any` (`24322b5aa2:Uniform2752ReaderRowsTrivial.lean:18`) matches `RowsPremise D Ut Us Ub Uo` verbatim. | **VACUOUS BY ITSELF, NON-VACUOUS IN COMBINATION** — `RowsPremise` constrains nothing, but `Reader2752.recMap` + `RowFactors` (`#2`) independently enforce `ρ`-free usability factorization. | **PROVED** on `24322b5aa2` (`Uniform2752ReaderRowsTrivial.rowsPremise_any`). |
| 6 | `T : Tags (RawTable × Seed D) Z`, `rep`, `hu`, `full` (`Uniform2752ReaderLogRouted:126–130`, `src/Uniform2752ReaderPreparation.lean`) | **YES** — any `Replica` of `avgKeys nu (original D)` induces `Leaves.Represents` (`ReaderReplicaLeaves2752.lean:29`), and filtering `live k := decide (usable (F k))` gives `hu` and `full`. | **YES** — `Tags` in `src/Uniform2752ReaderPreparation.lean` on `main` is the exact type consumed by `routedReader`. | **NO** | `Replica.leaves` / `represents` proved in `a237b0c9f8` (`ReaderReplicaLeaves2752.lean`); concrete `Tags` packaging `(carry, coins, pk, FourLeaf)` per usable preparation fiber has **no Lean producer yet**. |
| 7 | `σ : SecretKey → BitVec 128`, `lost`, `key ≤ 717 / 2^142` (`Uniform2752ReaderLogRouted:132, 140`) | **YES** — keygen-only (`Keygen.Image2752.image` is unchanged in `SignerLog.sub`); `σ` extracts the key's 128-bit PRF seed and `lost` is the keygen root-shortage event (`≤ 717 / 2^142`). | **MINOR CAST REWRITE** — `routedReader` writes `≤ 717 / 2^142` using `ℝ≥0∞` division, whereas `Plan.lost_bound` / `SignLogKeyLost2752` use `ENNReal.ofReal ((717 / 2^142 : ℚ) : ℝ)` (provably equal via `ENNReal.ofReal_div_of_pos`, see §1.3). | **NO** | Keygen loss bound `Plan.lost_bound` / `Uniform2752KeyFailure` on `main` + `SignLogKeyLost2752` (`69ccc596d1`); needs 2-line `ENNReal.ofReal` cast rewrite. |
| 8 | `tail : ∀ sk m, Pr[… \| withRandomOracle (lossAndSign SignerLog.sub lost sk m)] ≤ 1 / 2^395` (`Uniform2752ReaderLogRouted:141–142`) | **STATEMENT YES; CURRENT `ActualCover` PRODUCER NO** — true on `SignerLog.image` over random `h` (`26`-visit step overflow is `≪ 2⁻⁵⁰⁰`), **but** `69ccc596d1`'s universal `ActualCover` (`Room a b`) is falsified on `14` worst-case visits (`VacuityAudit10_2752.md` §3). | **MINOR MONADIC WRAPPER NEEDED** — `SignLogMarkTail2752.tail` (`69ccc596d1`) states `Pr[… \| withRandomOracle (CostBound.joint …)] ≤ ENNReal.ofReal (1 / 2^395)` rather than `lossAndSign SignerLog.sub lost sk m ≤ 1 / 2^395`. | **NO** | Partial producer on `69ccc596d1` / `b38190093` (`SignLogMarkTail2752.tail`), blocked on replacing universal `Room a b` in `SignLogActualCover2752` and wrapping `CostBound.joint ↔ lossAndSign`. |
| 9 | `(E, C, x, h : Places)` + `keep`, `stable`, `tag`, `obs`, `present`, `joint` (`Uniform2752ReaderLogRouted:133–156`) | **YES** — `places_reader` (`9f32b65313:ReaderCompletionBase2752:56`) gives `Places` for any per-pair table split `ψ j`; keeping `readCells (layoutDeep D)` and chain/PRF placement invariant in `E` gives `stable`, and drawing `ReaderAtom (Q - 2)` from `atomLaw` gives `joint` with equality. | **YES on source side (`completed_source`)**, **CONFLICTS WITH `step` on destination side** (see `#10`). Note `routedReader`'s `joint` drops `∀ b₀` cleanly because `slots T a Q (assigned T L) b₀ (some b)` is independent of `b₀` (`rfl`). | **NO** | `places_reader` proved in `9f32b65313`; `chain_free` / `PrfAgree` proved in `2e3d4d67cd` (`ReaderChainU2752`, `ReaderKeyFree2752`, `ReaderPrfAddr2752`); concrete `(ψ j, stable, tag, obs, joint)` assembly has **no Lean producer yet**. |
| 10 | `step : ∀ w j, C (w, j) → C (w, j)` & `inj` (`Uniform2752ReaderLogDestination:45, 59`, `LogCompleted:62`, `LogRouted:136`) | **NO AS STATED WHEN `d` IS IN `E`** — at fixed `w : E` (fixed suffix tape `d`), `destS` pins queried free cells to `d(i)` (not uniform/bijective on `C (w, j)`), while putting `d` in `C (w, j)` breaks shared `dω : {ω // Us ω} → Tp (Q - 6)` in `installedPath2752`. | **CONFLICT** between fiberwise `step w j` in `LogDestination`/`LogRouted` and per-exterior `dω ω` in `ReaderGrid2752.installedPath2752_gates`. | **NO** | **FIX PROVED** on `0a969c463b` (`ReaderDestinationMatch2752` / `ReaderDestinationGrid2752.destination_grid`): replace `(step, inj)` in `LogDestination`/`LogCompleted`/`LogRouted` by `(y, PreservesInstalled)`. |
| 11 | `L : T.B → RoutedLeaf` via `FourLeaf.prepared.routed` & 4-family `ReaderGateOff` (`Uniform2752ReaderLogBoard:40`, `LogInputs:38`, `LogAccounts:41`, `src/ReaderGateOff2752.lean:180`) | **YES** — **provided** `R.cells ∪ U.cells` explicitly includes all unprescribed 1-block `Pk.merge`, `Pk.repeatQ 0/1`, and `Allowed` `Packet.query`/`repeatQuery` packets (so `FreeGate b.gates` is `True` on them!). | **YES** — `Gated.families` bridges `enlarged sz → sz`, `FourLeaf.counted` and `FourLeaf.budget` match `Account` / `installedPath2752` (`middlePrice = readerGamma'`), and `N = Q - 6 = (Q - 2) - 4`. | **NO** | `FourLeaf` / `PreparedLeaf` / `Board` / `Four` proved on `a237b0c9f8`; `withChain` proved on `2e3d4d67cd` (`ReaderChainU2752`); concrete `Four` / `ReaderGateOff` instance (`QData`, `MData`, `RData`, non-chain `U0`, `PreservesInstalled` exchange) has **no Lean producer yet**. |
| 12 | `path` in `routedReader` (`Uniform2752ReaderLogRouted:157–166`) ← `installedPath2752_gates_pop` (`src/ReaderGrid2752.lean:138`, `23348c9ae1:ReaderResidual2752:592`) | **YES** — all constants in `routedReader.path` (`1/2^1500 + 3115008 * 2^40 * floorQ * lostMass`, `6 * (Q - 6) * floorQ^2`, `(Q - 2) - 4 = Q - 6`) match `installedPath2752_gates_pop` at `N = Q - 6` and `ε = lostMass F T` (`completed_count`). | **NEEDS `#10` (`PreservesInstalled`) + 3 ADAPTERS:** (a) R9 modules on `23348c9ae1` target `images2752` (`= SignerLog.sub` after `99793591a0`); (b) `Specializes.synchronize` adapter from `(Q - 6)`-step `Schema.service` agreement to `(Q - 2)`-step `priced` agreement in `signal_of_kept_priced_2752`; (c) `SignCallFloor2752` port to `SignerLog.image` for `hB` (`3,115,009` calls). | **NO** | R9 (`ReaderResidual2752`, `ReaderBytes2752`, `ReaderIssueLog2752`, `ReaderLastWriter2752`, `ReaderStepsOff2752`) proved on `23348c9ae1` (leaving concrete `GateDescentTrace`, `hwriter`, `hbind_kept`, `hcov_kept`); Row-F call floor proved on `legacy2752` (`a0a422f2e4`, needs `SignerLog.image` port); live fee expectations **`eD`, `eM`, `eA`** (`∑ D0 ≤ ∑ H0`, `∑ M ≤ γ ∑ Z`, `∑ A ≤ ∑ Hu`) have **no Lean producer on `origin` yet**. |

---

## 1. Detailed audit of the top-level & key-record bridge

### 1.1 `SecurityClose2752` (`99793591a0`) ↔ `LogReader.ofRecord` (`e35d0f46e6` / `109caa7db4`) ↔ `main`

1. **`Reader2752` evolution on `main`:**
   Commits `0aac0c1c7` and `d22406776` on `main` upgraded `Reader2752 a Q`
   (`src/Uniform2752SecurityImages2752.lean:77–108`) so that the witness rows
   factor through a key record `keyRec : SecretKey → K` without reading the
   installed raw table `ρ : RawTable` (`W2752rec keyRec Ut Us Ub Uo`), and added
   the private usability record `Bx : Type` and
   `recMap : RecordMap Dm K Bx keyRec`.
2. **Why `99793591a0`'s `Uniform2752ReaderConvert.lean` must be dropped and
   `109caa7db4` overlaid onto `a237b0c9f8`:**
   * `99793591a0` (`merge-base 929d72d2bb`) predates `0aac0c1c7`, so its
     `src/Uniform2752ReaderConvert.lean` (`LogReader.toReader2752`) omits `K`,
     `keyRec`, `Bx`, and `recMap` and fails against current `main`.
   * Similarly, `a237b0c9f8` (`merge-base 62db63a3f6`) carries pre-`0aac0c1c7`
     copies of `src/Uniform2752ReaderAssembly.lean` and
     `src/Uniform2752ReaderPhysical.lean`.
   * Commit `109caa7db4` (`merge-base 0e72c7a86b`, after `0aac0c1c7` and
     `d22406776`) updates `src/Uniform2752ReaderAssembly.lean` (`31` diff lines)
     and `src/Uniform2752ReaderPhysical.lean` (`3` diff lines) to take
     `{K : Type} (κ : SecretKey → K) (fact : RowFactors (D := D) κ Ut Us Ub Uo)`,
     while its remaining seven touched modules (`Clock`, `Grid`, `GridTop`,
     `Panel`, `Replay`, `Tags`, `Ticket`) are byte-for-byte identical to
     `a237b0c9f8`. Because `Uniform2752ReaderLogAssembly.lean` on `a237b0c9f8`
     constructs `LogReader a Q` directly (importing only `failure_floor` and
     `active_exists` from `Assembly` and `Physical`, neither of whose signatures
     changed), overlaying `109caa7db4` onto `a237b0c9f8` compiles cleanly on
     current `main`.
   * `LogReader.ofRecord` (`e35d0f46e6:src/Uniform2752ReaderLogRecord.lean:34`)
     then converts any `r : LogReader a Q` into `Reader2752 a Q` given
     `κ : SecretKey → K`, `RowFactors κ r.Ut r.Us r.Ub r.Uo`, and
     `same : images2752 = SignerLog.sub` (`SignerLog.sub_eq.symm` on
     `99793591a0`).

### 1.2 Non-vacuity of `RowFactors` + `FineRecord` vs vacuity of `RowsPremise`

* As formally witnessed in `24322b5aa2:src/Uniform2752ReaderRowsTrivial.lean:18`
  (`rowsPremise_any`), `RowsPremise Dm Ut Us Ub Uo`
  (`src/Uniform2752SecurityImages2752.lean:49`) is inhabited for **arbitrary**
  `(ρ, sk)`-dependent rows by setting `B₀ = B = RawTable × Seed Dm` and
  `record = keep = id`.
* By contrast, `RowFactors κ r.Ut r.Us r.Ub r.Uo`
  (`e35d0f46e6:src/Uniform2752ReaderRecord.lean:30–36`) requires exact
  functional equalities
  `r.Ut = fun _ sk => r.Ut referenceTable (f.rep (κ sk))` (and likewise for
  `Us, Ub, Uo`). That genuinely forces all four mask rows to be **completely
  independent of `ρ : RawTable`** and to depend on `sk` only through `κ sk`,
  while `FineRecord D K := K × (readCells (layoutDeep D) → Ans)` (`fineMap D κ`)
  proves that `productFail` and `usable` depend only on `(κ sk, x|_{readCells})`.
* With fixed canonical chain endpoints (`d0 k := (allSched 0).d0 k` in
  `24322b5aa2:src/Uniform2752ReaderRowData.lean:88`, `d0_free` in
  `2e3d4d67cd:src/ReaderKeyFree2752.lean`), `Ut, Us, Ub, Uo` are independent of
  both `ρ` and `sk`, so `K = Unit`, `κ = fun _ => ()`, and `fixedFactors`
  (`Uniform2752ReaderRecord.lean:45`) satisfy `RowFactors` with zero vacuity or
  circularity.

### 1.3 `ENNReal` literal check on `key` and `tail` in `ReaderIssueMachine2752`

In `a237b0c9f8:src/ReaderIssueMachine2752.lean:68–70`, `installedWin_permuted`
(and hence `LogDestination.transfer`, `LogCompleted.completedReader`, and
`LogRouted.routedReader`) states:
```lean
(key : ∀ sk, Pr[fun b => b = true | withRandomOracle (lost sk)] ≤ 717 / 2^142)
(tail : ∀ sk m, Pr[fun p => p.1 = false ∧ p.2.output = none |
  withRandomOracle (lossAndSign s lost sk m)] ≤ 1 / 2^395)
```
Here `717 / 2^142` and `1 / 2^395` have type `ENNReal` (division in `ℝ≥0∞`),
whereas `SignLogComplete2752` / `SignLogMarkTail2752` (`69ccc596d1`) and
`Uniform2752ReaderAssembly.failure_floor` use `ENNReal.ofReal ((… : ℚ) : ℝ)`
(`castQ`). Because `ENNReal.ofReal ((a / 2^k : ℚ) : ℝ) = (a : ENNReal) / 2^k`
for nonnegative integers `a` (`ENNReal.ofReal_div_of_pos`, `ENNReal.ofReal_pow`),
the two forms are provably equal (`budget2752` in
`ReaderIssueMachine2752.lean:48` already proves
`(717 / 2^142 : ENNReal) + 2^256 * (1 / 2^395) ≤ FAILURE`), requiring only a
2-line rewrite when connecting `castQ`-typed key/tail producers.

---

## 2. Detailed audit of the destination-exchange quantifier conflict (`#10`)

### 2.1 Tracing the conflict between `LogDestination.destination` and `ReaderGrid2752`

In `Uniform2752ReaderLogRouted.lean:157–166`, `routedReader`'s `path` premise is:
```lean
(∑ ω, ∑ l, ∑ u, destination a Q D domain σ lost C x step ω l u) ≤
  (Fintype.card {ω : Copies C // ¬ keep ω.1} : ℚ) * (2^128 * 2^128) +
  (∑ ω, ∑ l, ∑ u, ((liftPair C y ω l u).fee + ind (liftPair C y ω l u).event)) +
  ((Fintype.card (Copies C) : ℚ) * (2^128 * 2^128)) *
    (1/2^1500 + 3115008 * 2^40 * floorQ * lostMass F T) +
  ((Fintype.card (Copies C) : ℚ) * (2^128 * 2^128)) * (6 * (Q-6 : ℕ) * floorQ^2)
```
where `Ω₀ = Copies C`, `N = Q - 6 = (Q - 2) - 4`, `ε = lostMass F T` (matched by
`completed_count` in `ReaderCompletedGrid2752.lean:61`), and `destination`
(`Uniform2752ReaderLogDestination.lean:53–57`) evaluates `readerIndicator` at:
```lean
installBase D σ (sites a D domain σ) (readerKey z.2.1 z.2.2)
  (x z.1.1 z.2 (step z.1.1 z.2 (z.1.2 (z.1.1, z.2))))
```

To bound this triple sum via `installedPath2752` (`src/ReaderPath2752.lean:93`),
`installedPath2752_gates` (`src/ReaderGrid2752.lean:138`), or
`installedPath2752_gates_pop` (`23348c9ae1:src/ReaderResidual2752.lean:592`), each
usable `ω : {ω : Copies C // keep ω.1}` must satisfy `Coupled` between:
* **Service side:** `gridService Δω dω ω = (schema (Δω ω)).service (dω ω)` on
  tree `tω ω` and labels `xω ω`, **independent of `(l, u) : Fin (2^128) × Fin (2^128)`**
  (essential so `J (states (xω ω) (gridService Δω dω ω) (tω ω) (Q - 6)) ≤ Jx ω.1`
  is multiplied by `2^128` across the `2^256` keys `(l, u)` via `Fj`, rather than
  varying with `(l, u)`).
* **Real machine side:** `gridDest Δω dω tω xω G ω l u = destS (schema (Δω ω))
  (N0 (Δω ω) (N1 (G ω l u).fams)) (tω ω) (xω ω) (key l u) (G ω l u).T (dω ω)`.

Because `dω ω` (`Panel.suffix u_atom.2.2`), `Δω ω` (`p.layer g u_atom`), and
`tω ω` (`p.tree a (Q - 2)`) must depend only on `ω` and not on `(l, u)`, the
tag `b` and reader atom `u_atom : ReaderAtom (Q - 2)` (including the suffix tape
`d = Panel.suffix u_atom.2.2`) must be determined by the exterior `w = ω.1 : E`.
Once `w` fixes `d`, however:
1. At any step where `(schema (Δω ω)).service d` makes its first uncached read
   at a free address `q₀ ∈ N0`, `destS … T d q₀ = d i₀` (`dest_fresh` in
   `src/Uniform2752CoupledExchange.lean:38`) — a **single deterministic value**
   independent of `T` (i.e., independent of `c : C (w, (l, u))`).
2. Meanwhile, for any injective `step w (l, u) : C (w, (l, u)) → C (w, (l, u))`
   on the finite type `C (w, (l, u))`, `step w (l, u)` is a **bijection**, so as
   `c` ranges over `C (w, (l, u))` at fixed `w`, `x w (l, u) (step w (l, u) c)`
   ranges over the exact same multiset as `x w (l, u) c` — in which the free cell
   `q₀` takes all `2^256` values of `BitVec 256` uniformly rather than the constant
   `d i₀`!

### 2.2 The 15-line resolution via `ReaderDestinationGrid2752` (`0a969c463b`)

`0a969c463b:src/ReaderDestinationMatch2752.lean` and
`src/ReaderDestinationGrid2752.lean` were designed for this exact reason
(`0a969c463b:docs/reduction/ReaderDestination2752.md:5–10`):
* Instead of `step : ∀ w j, C (w, j) → C (w, j)` + `inj`, parameterize
  `LogDestination`, `LogCompleted`, and `LogRouted` by the destination sample
  `y : ∀ w j, C (w, j) → ReaderSample D` (whose hash coordinate on usable `w` is
  `extend D …` matching `PreparedLeaf.installed` = `destS … (Panel.suffix …)`)
  and `law : PreservesInstalled C x (fun j => installBase D σ (sites …)
  (readerKey j.1 j.2)) y`.
* `PreservesInstalled` averages over **both** `e : E` (including the uniform
  tape `d : Tp (Q - 6)`) and `c : C (e, j)` (including the uniform free cells
  `Cells (N0 …) → BitVec 256`), so `Coupled.sum_transfer` /
  `Panel.exchange_schema` (`Uniform2752ReaderShift.lean:94`) discharges
  `PreservesInstalled` directly!
* `destination_grid` (`0a969c463b:src/ReaderDestinationGrid2752.lean:27`) yields
  `d : Equiv.Perm (ReaderPopulation (Copies C))` with `d.injective` feeding
  `installedWin_permuted` in `LogDestination.transfer`, while
  `Uniform2752ReaderLogSource.lean` (`completed_source`) is completely unchanged
  because it never references `step`.

---

## 3. Detailed audit of `Board`, `Four`, `PacketLinks`, `FourLeaf`, and R9/R10 integration

### 3.1 `FreeGate b.gates` and required cell coverage of `R.cells ∪ U.cells`

In `Uniform2752ReaderBoard.lean:42–51`:
```lean
def ordinary (es : List (Entry sz)) (q : Query) : Action :=
  match deepAt b.base q with
  | some c => b.plan.deepQuote es c
  | none =>
    match gateAt b.gates q with
    | none => .skip
    | some g => ((b.single es g).marked (FreeGate b.gates q)).action

def route : Route sz :=
  PacketLinks.physical (FreeGate b.gates) b.site b.tip b.pk.toNat b.ordinary
```
Three properties of this routing table must be respected by any concrete `Four`
(`RData`, `UData`) producer:

1. **Linked packets must lie in `FreeGate b.gates` (`N1 b.gates`):**
   `PacketLinks.stageBy` (`Uniform2752ReaderPacketLinks.lean:22`) returns
   `.keyStart`, `.keyMiddle`, `.keyEnd`, `.tipStart`, or `.tipEnd` **only when
   `free q` (`FreeGate b.gates q`) holds**. Because `FreeGate b.gates q`
   requires `gateAt b.gates q = some s ∧ ¬ (b.gates s.1).Presc s.2`, all
   unprescribed 1-block queries of kinds `.pkMerge`, `.pkRepeat0`, `.pkRepeat1`,
   and `Allowed` `.htLeafFirst` / `.htLeafAgain` must belong to `f.R.cells` or
   `f.U.cells` (for instance by filtering `Bank.book` in `U0.cells`) with
   `Presc = False`. All five have `q.1 = 0` and low byte `0`, so `UpShape`
   (`Shape q`) and `Gated.Clear` (`frame q = none ∧ q ≠ padding`) hold
   automatically.
2. **No double-charging when a linked packet is in `R.cells ∪ U.cells`:**
   When a free query `q` has `route.stage q ≠ .other` (a linked PK or double-tip
   stage), `Route.quote` (`Uniform2752ReaderRoute.lean`) dispatches on
   `route.stage q` **before** falling through to `b.ordinary`, giving:
   * `.tipStart`, `.keyStart`, `.keyMiddle`: `Action.save` (`rate.k = 0`,
     `fee = 0`, saved credit for the terminal step);
   * `.tipEnd` (with recorded predecessor): `Action.double` (`rate.k = 2`, row
     `119/131` target mark);
   * `.keyEnd` (with recorded 2-step chain): `Action.triple` (`rate.k = 3`, row
     `13` `keyMark pk` target mark).
   And when a prescribed PK or double-tip query is read (`Presc = True`, e.g., a
   fixed key/record cell), `FreeGate` is `False`, so `route.stage q = .other` and
   `Board.gate` calls `(b.single es g).marked False`, clearing the target mark as
   intended (`Single.marked_false`).
3. **Disjointness of the four families in `gateAt`:**
   `gateAt` (`src/Uniform2752CoupledGate.lean:88`) uses `Classical.choose` on
   `∃ k : Fin 4, ∃ c, (fams k).decode q = some c`. In `fams4 = ![quarter, middle,
   recorded, upper]`:
   * `quarter` (tag `231`, `deg1 = 8`, `row = 1`) and `middle` (tag `231`,
     `row = 0` or `1 ≤ deg1 ≤ 7`) are disjoint by `Ring` packet fields, and
     `M.decode` returns `none` when `M.kind r = .none` (deleted middle cells).
   * To ensure `gateAt` never routes a ring quarter/middle cell to `R` or `U`
     (or vice versa), the concrete `R.cells` and `U.cells` should be **disjoint**
     from `Q.decode`/`M.decode` (and from each other): `U.cells` holds tag-`0`
     chain, upper-tree, PK, and double-tip queries plus upper `.offer 1/2/3`
     queries, while `R.cells` holds owner `.bgsOwnerRoot`, `.bgsMerkle`,
     `.offer 0`, and deleted/recorded ring cells where `Q.decode = none` and
     `M.decode = none`.

### 3.2 Connecting `FourLeaf` (`a237b0c9f8`) and R9 (`23348c9ae1`) to `routedReader.path`

On `a237b0c9f8`, `Uniform2752ReaderLogInputs.lean` and
`Uniform2752ReaderLogAccounts.lean` prove for each `p : FourLeaf V`:
* `p.budget a g u live : (p.account a g u live).charge = if live then (p.pay a g u).fee else 0`
  (where `(p.account …).charge = floorQ * Jx + H0 + middlePrice * Z + Hu + floorQ * star`,
  matching `ReaderPath2752.installedPath2752`'s `budget` with equality since
  `middlePrice = readerGamma'`);
* `p.counted a g u live cq clear rs us : ind (live ∧ ∃ i < q - 4, p.prepared.input a g u i) ≤ x.D0 + x.M + x.A`;
* `p.seeds a g u clear : (p.account a g u True).Jx = J (states Desk.labels ((schema (p.prepared.layer g u)).service (Panel.suffix u.2.2)) (p.prepared.tree a q) (q - 4))`.

To close `routedReader.path` from `FourLeaf` + `installedPath2752_gates_pop`
(`23348c9ae1:src/ReaderResidual2752.lean:592`), the remaining open pieces are:
1. **Destination match replacement (`#10`):** update `LogDestination` /
   `LogCompleted` / `LogRouted` to `PreservesInstalled` (`0a969c463b`).
2. **R9 adapter & `SignerLog.image` call floor (`23348c9ae1` + `a0a422f2e4`):**
   * Merge `99793591a0` so `images2752 = SignerLog.sub` (`rfl`) unifies R9's
     `images2752` theorems (`signal_of_kept_priced_2752`, `lastWriter_grid`) with
     `SignerLog.sub`.
   * Bridge `(Q - 6)`-step `Schema.service` walk agreement (`ag` in
     `ReaderGrid2752`) to `(Q - 2)`-step `priced` channel walk agreement (`ag` in
     `signal_of_kept_priced_2752`, `ReaderIssueLog2752.lean:962`) via
     `Panel.specializes` + `Specializes.synchronize`
     (`Uniform2752ReaderTicket.lean:174`), which matches `(p.routed.active.tag …).terminalCore`
     definitionally (`Channel.ending … (Q - 2) (2^40) emptyCore`).
   * Port `SignCallFloor2752.lean` (`a0a422f2e4`, `3,219,371 ≥ 3,115,009`) from
     `Signer.image` (`legacy2752`) to `SignerLog.image`, and instantiate the
     local R9 record obligations (`GateDescentTrace`, `hwriter`, `hbind_kept`,
     `hcov_kept`).
3. **R10 live-fee expectation inequalities (`eD`, `eM`, `eA` in `ReaderPath2752.lean:112–114`):**
   Prove the three population-summed input-hit bounds on `FourLeaf.account`:
   $$\sum_{\omega,l,u} D_0 \le \sum_{\omega,l,u} H_0, \qquad
     \sum_{\omega,l,u} M \le \gamma \sum_{\omega,l,u} Z, \qquad
     \sum_{\omega,l,u} A \le \sum_{\omega,l,u} H_u.$$
   No Lean module on `origin` currently discharges `eD`, `eM`, or `eA`.

---

## 4. Recommended landing & integration sequence

1. **Combine `109caa7db4` (key-record constructors + `LogReader.ofRecord`)
   with `a237b0c9f8` (checked failure-log reader chain),** taking `109caa7db4`'s
   `Uniform2752ReaderAssembly.lean`, `Uniform2752ReaderPhysical.lean`,
   `Uniform2752ReaderRecord.lean`, and `Uniform2752ReaderLogRecord.lean`.
2. **When landing `99793591a0` (`images2752 := SignerLog.sub`),** drop
   `src/Uniform2752ReaderConvert.lean` (superseded by `LogReader.ofRecord`) and
   repoint the legacy `Signer.image` modules on `main` to `legacy2752` (as
   started on `2e90f4e142`).
3. **Swap `(step, inj)` for `(y, PreservesInstalled)`** from
   `0a969c463b:src/ReaderDestinationGrid2752.lean` in
   `Uniform2752ReaderLogDestination.lean`, `Uniform2752ReaderLogCompleted.lean`,
   and `Uniform2752ReaderLogRouted.lean` so `routedReader.path` aligns with
   `ReaderGrid2752` / `installedPath2752_gates_pop` on a shared per-exterior
   service tape.
4. **Ensure the concrete `Four` / `ReaderGateOff` instance registers all
   unprescribed 1-block PK (`merge`, `repeatQ 0/1`) and `Allowed` double-tip
   (`Packet.query`, `Packet.repeatQuery`) queries in `R.cells ∪ U.cells`** so
   `FreeGate` enables `PacketLinks` stages `.keyStart..keyEnd` and
   `.tipStart/.tipEnd`.
