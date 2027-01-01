# ReturnAgreement Audit and Priced-Issue Replacement for `Reader.bounds`

Deterministic replay check: `ReturnAgreement2752.py` (`python3 -I -B tools/replay_notes.py ReturnAgreement2752`).

## 1. Exact Obligations (`ReturnChoice.returnPrior` vs `ReaderInputs.bounds`)

### 1.1 What `returnPrior` and `ReturnAgreement` require on `bramcohen/astra-w22-nonce` (`90e738c019`)

For `(a : Adversary size)`, `(Q : ℕ)`, `D := domain a Q = scope a (extra a Q)`, `hb : Bank.book ⊆ D`,
`(rows : Member F T a D R → SignedRow Supplier.Var)`, `(rules : RawTable → Coins → BaseRules)`, and
`t : Member F T a D R`, put `r := scanRows rows rules hb t` and (`src/Uniform2752NonceReturnPrior.lean:54–67`)

```lean
def returnSource (t : Member F T a D R) : ReturnChoice.Source Supplier.Var :=
  let r := scanRows rows rules hb t
  ⟨(compiled (scanRows rows rules hb) Q t).menu, r.seed, ordinaryHash t,
    t.val.2.1.1, r.signing.salt, r.signing.pair⟩

def returnInput (t : Member F T a D R) : SignedRow Supplier.Var :=
  let r := rows t
  { r with signing := (returnSource rows rules hb Q t).install D r.signing }

abbrev returnRows := scanRows (returnInput rows rules hb Q) rules hb

def ReturnAgreement : Prop :=
  ∀ t, let L := (returnSource rows rules hb Q t).returns D
       ReturnChoice.Salts L ∧ ReturnChoice.BytesAgree L
```

Here `s.Fits D w` (`src/Uniform2752NonceReturnRelation.lean:59–65`) holds for a trial `w : Trial Empty` iff:
1. `w.P = point2752` and `w.kept = s.menu.active`;
2. `TopReplay.CoeffAt w.sk s.raw w.h` and `evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some s.pair`;
3. `(∀ m, saltQuery w.sk m ∈ D)` and `(∀ r m, msg r m ∈ D)`;
4. `∃ (g : ReaderGateP size Empty V) (r' : Signing), Attached (r'.menu s.menu s.hash) s.seed s.hash w.sk g ∧ SaltAt w.sk s.salt g ∧ Keeps g D w.h`,
   where `Keeps g D w.h` (`src/ReaderInstalledRead2752.lean:36`) is `∀ q ∈ D, q ∉ freeP g.fams g.Δ g.sk → w.h q = g.T q`.

The relation `L := s.returns D : Message → TicketRow.Key → Signature size → Prop` holds on `(m, q, z)` iff
some `w` with `s.Fits D w` satisfies `evalWithAnswerFn w.h (programs .sign (w.sk, m)) = some z`,
`w.kept (w.place m z)`, and `q = issuedKey w m z = (Signer.IssueWire.wire.salt z, (w.h (Issued.SplitSalt.ask m r_salt)).toFin)`.
`ReturnAgreement` demands two universal cross-trial properties at every member `t`:
- `ReturnChoice.Salts L`: `∀ m q z q' z', L m q z → L m q' z' → q.1 = q'.1` (equal winning salt per message across all `s.Fits D` trials producing kept outputs);
- `ReturnChoice.BytesAgree L`: `∀ m m' q z z', L m q z → L m' q z' → z = z'` (equal 2,752-byte signatures per ticket `q` across all messages `m, m'` and all `s.Fits D` trials).

In `src/Uniform2752NonceReaderPopulation.lean:58–74`, `readerPopulation` reduces `ReturnAgreement` via `returnsOfShots`
to `SupplierEvidence Q rows rules`: at every `t`, `s.ShotTransfer D` (`src/Uniform2752NonceReturnSupplier.lean:80`)
and `s.HeadAgreement D` (`src/Uniform2752NonceReturnBytes.lean:55`).

### 1.2 What `ReaderInputs.bounds` actually consumes on `int3-final-assembly` (`8b0dacbaa7`) / `neon-2-reader-partial` (`cdb84ff76b`)

In `Uniform2752ReaderLogAssembly.physicalReader` (`8b0dacbaa7:src/Uniform2752ReaderLogAssembly.lean:124`) and
`BoundsOpenHypotheses.bounds` (`cdb84ff76b:src/Uniform2752ReaderPartialAssembly2752.lean:245`), `GridBounds` is split into:
- `GridBounds.source` (via `source_counts` + `panels_service`), where `BoundsOpenHypotheses.localPay` (`L129`) bounds
  `fee + ind η` by `((panels D tg.T leaf b).tag (machinePrograms images2752) a (Q - 2)).bill`, which prices the
  **`Signing.issue` service (`selector = none`)**; and
- `GridBounds.path` (via `installedPath2752_gridData_pop` + `not_diff_of_agree_step`), which requires:
  1. `BoundsOpenHypotheses.agreeStep` (`L173`): one-step walk agreement
     `real (machinePrograms images2752) (key a s) (gridDestP GD.Δ dω tω xω (GD.gate Tf) ω a s) (gridServiceP GD.Δ dω ω) (tω ω) (i + 1) = Run (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (i + 1)`
     at active sign steps (`IsSign ... i` and `Active ω a s i`) **for the exact same `GD` / `gridServiceP` priced by `localPay`**; and
  2. `BoundsOpenHypotheses.hI_pop` and `hKb` (`L226–231`): population launch and collision residual bounds (`PoolBounds` / `ReaderAllowance.Inputs`) on that same `installedDraw`.

---

## 2. Falsification and Truth Checks (RV64 Execution + Formal Audit)

`ReturnAgreement2752.py` runs four machine-level checks on the actual 8,006-instruction signer
`src/SignLogCode2752.lean` (`SHA-256: eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3`,
with `src/SignImage2752.lean` ROM payload and `tools/check_verifier_image.py` reference verifier) plus two
self-contained formal counterexamples against the `90e738c019` definitions.

### 2.1 Physical RV64 truth on `SignLogCode2752.image` (when `s.Fits` and `DirectGate` hold)

1. **Cross-key, cross-message, dirty-failure-log byte agreement (`sigA == sigB`)**:
   - **Run A (`SK1`, `MSG1`, 5 tries, 2 paid traversals, dirty `0x58200` log)**: starts at `PERIOD - 4`;
     retry `0` rejects outside domain; retry `1` rejects on top token mismatch; retry `2` at `FAIL_P` executes
     `HT2`, `HT1`, and `HT0` with `70,400`+ upper/builder queries, fails the `HT0` (`l = 1`) tag-`4` offer screen,
     executes `logbranch`, and writes `2 * (FAIL_P >> 9) = 0x4006` into `0x58200` (`log_cnt = 1`, dirtying the
     `0x800000+` mark buffers and heap); retry `3` at `FAIL_P` hits `logcheck` at `0x58200` and skips without paying;
     retry `4` (`WIN_SALT = 0`) hits `(WIN_SALT, WIN_DIGEST)` at `WIN_P`, pays `paid = 2`, and halts at `0x74bc` (`x10 = 0`).
     Separately, the scan/callback harness verifies `logowner` writes `2 * p + 1` into `0x58200` and blocks subsequent visits via `logcheck`.
   - **Run B (`SK2 ≠ SK1`, `MSG2 ≠ MSG1`, 1 try, 1 paid traversal, clean `0x58200 = 0`)**: uses a distinct 256-bit
     secret key `SK2` (differing in both 128-bit halves) and distinct 32-byte message `MSG2`, with an `s.Fits`-compatible
     oracle that remaps all `2,632` tag-`1` raw-coefficient `request(installationSeed sk, b)` queries (bits `128..256`)
     for `CoeffAt` and all `2,049` tag-`231` row-`45` step-`35` `seedCell` queries (bits `383..511`) for `Attached.seeds`,
     starting directly at `WIN_SALT = 0` (`tries = 1`, `paid = 1`, `log_cnt = 0`).
   - **Result**: all `2,752` output signature bytes at `[80..2832)` are **bit-for-bit identical** (`sigA == sigB`),
     and `check_verifier_image.Model` accepts both `(MSG1, sigA)` and `(MSG2, sigB)` against `pk` in `2,257` queries.
     Neither `sk`, `m`, the retry counters at `0x18d0`/`0x18d8`, the `0x58000`/`0x59000` HT3 exclusion bitmaps,
     the `0x58200` failure log, nor prior builder/owner scratch memory leaks into the 2,752-byte signature.

### 2.2 Three formal falsehoods in `90e738c019`'s `ReturnAgreement` / `returnPrior` pipeline

1. **Falsehood F1 — Downstream service mismatch (`returnInput` / `selector = some f` vs priced `issue`)**:
   - `returnInput` (`Uniform2752NonceReturnPrior.lean:59`) applies `s.install D r.signing` (`Uniform2752NonceReturnRelation.lean:72`),
     setting `r.signing.selector := some (ReturnChoice.salt (s.returns D))`.
   - In `ReaderInstalledPanel2752.lean:58–70`, `r.reply d h m` evaluates `r.issue d h m` (`(opening ... m).bind ...`)
     when `selector = none`, but evaluates `r.ticket h f m` (`let q := (f m, (h (msg (f m) m)).toFin); (r.rows q).bind (·.pack q)`)
     when `selector = some f`, bypassing `opening` completely.
   - **Counterexample** (verified in `ReturnAgreement2752.py`, cf. `NoncePanelPrior2752.md` §1 and `NonceServiceAudit2752.md` §3):
     let `L = {(m₀, (0, d₀), z₀)}`. Then `Salts L ∧ BytesAgree L` holds trivially. For any message `n ≠ m₀` with no
     entry in `L`, `ReturnChoice.salt L n` falls through `dif_neg` (`Uniform2752NonceReturnChoice.lean:67`) to default salt `0`.
     Whenever `opening ... n = none` while `(h (msg 0 n)).toFin = d₀`, `r.ticket h (ReturnChoice.salt L) n = some z₀ ≠ none = r.issue d h n`.
     Consequently `returnRows` (`selector = some f`) **cannot** instantiate `BoundsOpenHypotheses.localPay` + `agreeStep`,
     because `panels_service` prices `r.issue` (`selector = none`).

2. **Falsehood F2 — Unconstrained `rows` in `ReturnAgreement rows rules hb Q` / `SupplierEvidence` lacks `DirectGate`**:
   - `ReturnAgreement rows rules hb Q` (`Uniform2752NonceReturnPrior.lean:65`) and `SupplierEvidence Q rows rules`
     (`Uniform2752NonceReaderPopulation.lean:58`) quantify over an unconstrained parameter `rows` with no premise that
     `(rows t).input` records tag-`4` offer queries and fixed non-chain tag-`0` cells (`extraRecorded` / `DirectGate`, census `5.7.3.1–2`).
   - By `ReaderMeasureGateFree2752.free_gate`, any unprescribed gate query lies **in `freeP g.fams g.Δ g.sk`**, where
     `Keeps g D w.h` imposes zero equality constraint on `w.h`.
   - **RV64 counterexample (`Run D` in `ReturnAgreement2752.py`)**: on the exact same `(SK2, MSG2, WIN_SALT, WIN_DIGEST)` as Run B,
     shifting only the owner (`l = 0`) tag-`4` offer answer in `freeP` from `DRAWS[0]` to `DRAWS[0] - 1` (both strictly below the
     owner screen threshold) changes the decoded base-54 bank displacements `53 - decoded a_offer j` and produces a **distinct valid
     2,752-byte signature `sigD ≠ sigB`**, accepted by `check_verifier_image.Model` in `2,257` queries at the identical ticket `q`.

3. **Falsehood F3 — Untraced `Receipt` quantifier in `HeadAgreement` (`Uniform2752NonceReturnBytes.lean:55`)**:
   - `HeadAgreement` quantifies over arbitrary `∀ l r : Receipt, l.At s w m q z → r.At s v n q y → l.Shared r → l.Fields r`.
   - In `Uniform2752NonceReturnReceipt.lean:45–56`, `Receipt` carries `l.head : KeptHead` whose embedded `Prior` (`l.r.pr`)
     is existentially unconstrained by `Receipt.At`: its lower-stage first states `l.r.pr.first (Attached.lower k)` are not linked
     to the actual `Payment.Search` completions of `l.offer` unless restricted to `Receipt.Traced` (`tracedOf`, census `5.7.4.7.1.8` & `5.7.4.12`).

---

## 3. Replacement Argument for `Reader.bounds`: `selector = none` + `issue_advance`

### 3.1 Single priced service (`selector = none`) feeding both `agreeStep` and `scannedPopulation`

Instead of wrapping `rows` in `returnInput` (`selector := some ...`), build the member rows once in the direct order
(`AuditNoncePanelPrior2752.md` §3, `IssuedAdvance2752.md` §§2–3, `TransportedMember2752.md`):
1. Pin deep/ordinary inputs, adjoin `extraRecorded` (`DirectGate` prescribing tag-`4` offer cells and fixed non-chain tag-`0`
   upper cells, census `5.7.3.1–2`) and the normalized `quarterExam` disjunct before `scanInput`.
2. Apply `scanInput` (preserving `pair` and `held`), keep **`signing.selector = none`**, set `signing.accepted` from
   `ReaderMaskPlan` (`4.5.7.1`), and set `signing.rows` to the deterministic routed exposed catalog of `ReaderLookupSupport2752` §§10–11.
3. Because `signing.selector = none`, `r.reply d h m = r.issue d h m` by `rfl` (`ReaderInstalledPanel2752.lean:68–70`),
   matching `panels_service` in `BoundsOpenHypotheses.localPay` with **zero service rewrite gap**.

Replace `Signing.PriorNode`'s universal-`OrderAt` `none` clause (`r.AtNode w u`, which demanded `∀ p, w.kept p → ∃ t, Witness ...`)
and its `some f` clause (`r.SelectedAt` / `returnPrior`) by the single reached-output predicate (`NoncePanelPrior2752.md` §2,
`IssuedAdvance2752.md` §2, census `1.1.1.13.4.8.2–6` + `5.6.4`):

```lean
def IssuedAt (r : Signing) (d : Menu V) (h : Hash) (w : Trial Empty) (u : ℕ) : Prop :=
  ∀ m k es rel, Run w.p w.tree w.x u = ((Raw.sign m k, es), rel) →
    ∀ z, evalWithAnswerFn w.h (CappedWriter.programs .sign (w.sk, m)) = some z →
      w.kept (w.place m z) →
      opening (config r.game) (starts r.salt) (r.digest d h) m = some (issuedKey w m z) ∧
        (r.rows (issuedKey w m z)).bind (fun row => row.pack (issuedKey w m z)) = some z
```

**Theorem (`Match.issue_advance`)**: Given `x : r.Match d h w B ω i j S`, `off : r.selector = none`,
`data : r.IssuedAt d h w u`, `ag : w.Agree u`, `active : w.Active u`, and `sign : IsSign w.p w.tree w.x u`,
we have `w.Agree (u + 1)`.
- *Proof*: Unpack `sign` to `(m, k, es, rel, node)` and specialize `active` at `node` to obtain `(z, out, kept)`.
  Specialize `data` at `(m, k, es, rel, node, z, out, kept)` to obtain `(op, packed)`.
  Apply `trialNext w ag`, rewrite `node`, apply `(LogStep.sign_step ...).mpr`, and compose with `out.symm`.
  Rewrite the service step via `x.grid.service`, `gridServiceP`, `← B.hd ω i j`, and `x.row.layer` to
  `r.reply d h m = some z`. Rewrite `[reply, off]` to unfold `r.issue d h m`, rewrite `op` to reduce the outer
  `Option.bind`, and close with `packed`.

**Simultaneous discharge of both `Reader.bounds` consumers on the same `selector = none` draw**:
1. **`scannedPopulation` (`hI_pop` and `hKb`)**: `SignedRow.advance` (`ReaderInstalledRunGrid2752.lean:96`) calls
   `x.issue_advance rfl` in place of `x.prior`, yielding `RunGrid` and `scannedPopulation` (`Uniform2752NonceTopPopulation.lean:64`)
   → `PoolBounds` → `ReaderAllowance.inputs` (`Uniform2752NonceReaderInputs.lean:72`) directly on `scanned Q rows rules`,
   retiring `selectedRows`, `selectedPopulation`, `returnInput`, `returnRows`, `ReturnChoice.salt`, `Salts`, and `ShotTransfer`.
2. **`BoundsOpenHypotheses.agreeStep` (`Uniform2752ReaderPartialAssembly2752.lean:173`)**: at any usable `(ω, a', s')` and
   `i < Q - 6` with `real ... i = Run ... i`, `IsSign ... i`, and `Active ω a' s' i`, transport agreement to the trial
   `w := runTrial ... (ω.1, a', s')` via `TrialScope` (`1.1.1.13.4.8.1`), apply `advance` (`w.Agree i → w.Agree (i + 1)`),
   and lift back to `real ... (i + 1) = Run ... (i + 1)` via `WriterGridReady2752` / `AgreeNextReady2752` (`1.1.1.13.4.8.4–5`).

### 3.2 Proving the two `IssuedAt` premises on a reached kept output `(w, m, z)`

Fix a usable grid triple `(ω, i, j)`, matched member `t := indexAt rows Q sites back ω`, trial `w := runTrial ... (ω.1, i, j)`,
and active sign output `evalWithAnswerFn w.h (programs .sign (w.sk, m)) = some z` with `w.kept (w.place m z)`.
From `runMatch` + `activeTop` + `installedCoeff` (`5.6.2.1–8`), `w` satisfies `s.Fits D w` (with `DirectGate` included in `s.menu`).

1. **Premise 1 (`opening ... m = some (issuedKey w m z)`, census `5.6.4.2` + `4.5.7`)**:
   - Unpack `from_result physicalBootGoal out` at the actual halt state `T`.
   - Strengthen `R9aPaymentSplit2752.paidSplit` along the reached prefix before `T` (`IssuedAdvance2752.md` §1):
     each earlier paid step `u` yields a completed failed physical visit (`Arrived`, `Back`, zero register, `TopBank`, stage equation).
     Projecting upper failed visits (`4.5.7.3`) and failed owner visits (`4.5.7.4`) excludes their stage addresses from the
     `ReaderMaskPlan` accepted mask (`Past.retry`), while skipped indices inherit exclusion via `Past.skip`.
   - At the winning step, `w.kept (w.place m z)` implies acceptance by mask inclusion (`4.5.7.5`), so `Past.winner`
     uniquely identifies the first accepted salt index with the winning offer at `T`.
   - `from_offer` at `T` identifies the first coordinate with `r₀ := Signer.IssueWire.wire.salt z`, and `message_eq` +
     `Match.panel.frame` identifies `(h (msg r₀ m)).toFin` with `(w.h (Issued.SplitSalt.ask m r₀)).toFin`, yielding
     `opening ... m = some (issuedKey w m z)`. **No cross-trial `Salts` or `ShotTransfer` comparison enters.**

2. **Premise 2 (`(r.rows q).bind (·.pack q) = some z` at `q := issuedKey w m z`, census `5.6.4.3` + `5.7.2–5.7.4`)**:
   - Construct the **traced** receipt `(l, al, tl)` (`l.At s w m q z` and `Receipt.Traced l`) from the actual halt `T`
     by keeping the three exact `Payment.Search` completions (`ht2`, `ht1`, `ht0`) and initial `Held` states through `paidSplit`
     and the owner retry induction (`tracedOf`, `NonceLowerReceipt2752.md`, census `5.7.4.7.1.8`).
   - At ticket `q = (r₀, d₀)`, `w.kept (w.place m z)` and `al.picks` trigger the active guard of the deterministic routed
     catalog `r.rows q` (`ReaderLookupSupport2752` §§10–11). Comparing `l`'s traced fields against the member's routed
     catalog witness at `q` (`Matches.project` / `ProducedAgreement` via `parts_ext` and `Receipt.Shared.sameBytes`, census `5.7.2–5.7.4`):
     - **Upper builders & saved marks (`5.7.2`, `5.7.4.3.2`)**: `CoeffAt` (`2,632` tag-`1` queries) + `DirectGate` / `upperRead`
       fix the `Top.leaves` array and `ht2`/`ht1`/`ht0` forward `MarkRead` triples `X(d, j)` on the selected zero-difference leaf (`NonceUpperMarks2752.md`).
     - **Low guard & ring siblings (`5.7.4.3.3–4`, `5.7.4.11.2`)**: `Attached.seeds` (`2,049` row-`45` step-`35` queries) +
       `readDeep` fix the `U` array at all degrees; `PaintedAt` along `Series` (`NonceLowMarks2752.md`) matches saved slots `1` and `4..47` without shared startup.
     - **Tag-`4` offers & 21 bank records (`5.7.3`, `5.7.4.6`)**: `DirectGate.read` (`Uniform2752NonceDirectGate.lean`) + `query_after`
       match the 4 callback offer queries and answers, hence the `21` `ht0` displacements `53 - decoded a_offer j` (`NonceOwnerBank2752.md`).
     - **Owner `left`, `right`, `ring`, and owner `siblings` (`5.7.4.4–5`, `5.7.4.8`, `5.7.4.10.6`)**: `TreeEq D v i₀` (`AuditReaderTicket2752.md`)
       + `Unchanged` across singleton cache frames (`NonceOwnerMenu2752.md`) match opposite half/quarter loads at `+24/+32/+40`, quarter nonce at `+48`, and owner path words.
     - **Nonces, leaf words, and upper/lower `siblings` (`5.7.4.7`, `5.7.4.9`, `5.7.4.10.1–5`)**: `Receipt.Traced` binds `l.r.pr.first` to the actual `Payment.Search` completions (`NonceLowerCallback2752.md`, `AuditReaderHead2752.md`).

---

## 4. Module Plan and Resource Forecast

### 4.1 Modules retired vs retained/added on the `90e738c019` → `int3-final-assembly` bridge

- **Retired from `Reader.bounds` (`11` `Uniform2752NonceReturn*.lean` modules on `90e738c019`, `-49,098 B` raw Measured)**:
  `Uniform2752NonceReturn{Choice,Prior,Population,Picks,Salts,Blocked,Winner,Single,Transfer,Shot,Supplier}.lean`
  (`4,140 + 4,211 + 3,395 + 4,524 + 3,557 + 3,960 + 5,090 + 5,118 + 4,391 + 5,574 + 5,128 = 49,098 B` Measured).
- **Retained / adapted (`6` existing modules on `90e738c019`, `29,144 B` raw Measured)**:
  `Uniform2752NonceDirectGate.lean` (`4,825 B`), `Uniform2752NonceReturn{Relation,Pack,Receipt,Fields,Bytes}.lean` (`24,319 B`),
  updating `ReturnReceipt`/`ReturnBytes` from `HeadAgreement` (`receiptOf`) to `ProducedAgreement` (`Receipt.Traced`, `tracedOf`).
- **New / updated bridge modules (`6` modules, `+24,000 to +34,000 B` raw Estimated; net vs `90e738c019`: `-15,000 to -25,100 B` raw, `-5` files Estimated; checked build+replay cost `+25 to +55 wall s` Estimated)**:

| Module | Census rows | Responsibility | Raw bytes (Estimated) |
|---|---|---|---:|
| `ReaderInstalledPanel2752.lean` (adapt) | `4.5.7.1`, `5.6` | Add `accepted` mask field in `Signing.digest`; keep `selector = none` (`reply = issue`) matching `panels_service` | `5,800–6,600 B` (vs `5,881 B` Measured) |
| `ReaderInstalledIssued2752.lean` (new) | `1.1.1.13.4.8.2,6`, `5.6.4.1` | Define `Signing.IssuedAt`, prove `Match.issue_advance`, wire `SignedRow.advance` on `selector = none` | `3,500–4,800 B` |
| `Uniform2752NonceOpeningWinner.lean` (new) | `1.1.1.13.4.8.3.1`, `4.5.7.2–5`, `5.6.4.2` | Strengthened `paidSplit` failure exclusions + `Past.winner` + `from_offer` + `message_eq` → `opening = some (issuedKey w m z)` | `5,000–7,200 B` |
| `Uniform2752NonceTracedReceipt.lean` (new) | `5.7.4.7.1.8`, `5.7.4.12` | Define `Receipt.Traced`, construct `tracedOf` keeping `ht2`/`ht1`/`ht0` `Payment.Search` completions, adapt `bytesOfHeads` to `ProducedAgreement` | `4,800–6,800 B` |
| `Uniform2752NonceCatalogMatch.lean` (new) | `1.1.1.13.4.8.3.2`, `5.6.4.3`, `5.7.2–4` | Compose `DirectGate` (`5.7.3`), `MarkRead` (`5.7.4.3.2`, `5.7.4.6`), `PaintedAt` (`5.7.4.3.3–4`), and `TreeEq` (`5.7.4.4–5,8,10`) into `(r.rows q).bind (·.pack q) = some z` | `6,500–9,500 B` |
| `Uniform2752ReaderAgreeStep2752.lean` (new) | `1.1.1.13.4.8.1,3.3,4–6` | Instantiate `DirectGate` + routed `r.rows` (`selector = none`) once to discharge both `BoundsOpenHypotheses.agreeStep` and `scannedPopulation` (`hI_pop`, `hKb`) | `4,200–5,700 B` |

### 4.2 Census Delta Summary

- **Struck**: legacy `returnInput` / `returnPrior` / `ReturnChoice.salt` / `Salts` / cross-trial `ShotTransfer` (`selector = some`) route on `90e738c019` (`11` files, `49,098 B` Measured), due to `ticket ≠ issue` service mismatch F1 against `panels_service` (`selector = none`).
- **Changed**:
  - `5.7.3.2`: `DirectGate` (`extraRecorded` for tag-`4` offers and fixed non-chain tag-`0` cells) is mandatory before `scanInput` (RV64 counterexample F2 without it).
  - `5.7.4` / `5.7.4.12`: replace untraced `HeadAgreement` with `Receipt.Traced` `ProducedAgreement` + `Matches.project` feeding `5.6.4.3` / `1.1.1.13.4.8.3.2`.
- **Added** (under `1.1.1.13.4.8.6`): `Uniform2752ReaderAgreeStep2752` bridging `Match.issue_advance` on the `selector = none` routed rows simultaneously to `BoundsOpenHypotheses.agreeStep` (`cdb84ff76b`) and `scannedPopulation`'s `PriorEvidence` (`hI_pop`, `hKb`).
