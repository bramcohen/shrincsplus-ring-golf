# Vacuity Audit 16 (`2,752` Submission): `Uniform2752ReaderLog*` Physical Reader Stack and `Uniform2752InteriorBand*` / `Sieve` Stack

This note audits two landed Lean stacks on `main` (`068919721e212bc63404a2a6241950e5c39f46d0`,
following `aefec792803e069967dbcb5514e004625e0e506b`) at the `2,752`-byte parameter point
(`K = 5713`, `T = 75723`):

1. **Part I (`Uniform2752Reader*` and `Uniform2752ReaderLog*` physical reader pricing and assembly stack, `cc7ba9ae4..b364e9d51`):**
   all `47` `src/Uniform2752Reader*.lean` modules on `main`, focusing on the `32` newly landed or
   updated modules in `eb36467e4..b364e9d51` (`Uniform2752ReaderLog`, `Uniform2752ReaderLogAssembly`,
   `Uniform2752ReaderLogPrice`, `Uniform2752ReaderWalkPrice`, `Uniform2752ReaderPanels`,
   `Uniform2752ReaderProjections`, `Uniform2752ReaderSites`, `Uniform2752ReaderSheet`,
   `Uniform2752ReaderEmpty`, `Uniform2752ReaderSeedFee`, `Uniform2752ReaderSeedBid`,
   `Uniform2752ReaderSelection`, `Uniform2752ReaderDecodedRows`, `Uniform2752ReaderCoverage`,
   `Uniform2752ReaderActual`, `Uniform2752ReaderLinks`, `Uniform2752ReaderBalance`,
   `Uniform2752ReaderProposal`, `Uniform2752ReaderIncidence`, `Uniform2752ReaderCounts`,
   `Uniform2752ReaderBill`, `Uniform2752ReaderKeyPrice`, `Uniform2752ReaderFibre`,
   `Uniform2752ReaderSource`, `Uniform2752ReaderAtoms`, `Uniform2752ReaderHistogram`,
   `Uniform2752ReaderCalm`, `Uniform2752ReaderSuffix`, `Uniform2752ReaderPriced`,
   `Uniform2752ReaderPopulation`, `Uniform2752ReaderPhysical`, and `Uniform2752ReaderAssembly`),
   checked against `src/Uniform2752SecurityImages2752.lean`, `src/SignLogImage2752.lean`,
   `src/Images2752.lean`, and `src/SecurityClose2752.lean`.
2. **Part II (`Uniform2752InteriorBand*` and `Uniform2752InteriorBandSieve*` stack, through `45451a850` / `aefec79280`):**
   all `553` `src/Uniform2752InteriorBand*.lean` modules on `main` (`447` proof/program/sieve-logic
   modules and `106` kernel-checked table, tick, and sieve data shards), checked against top-level
   consumers `src/LowBalance2752.lean`, `src/Uniform2752SecurityInputsBands.lean`, and
   `src/SecurityBands2752.lean`.

---

## Executive summary

* **Banned-token check:** Zero banned tokens (`sorry`, `admit`, `axiom`, `native_decide`,
  `bv_decide`, `implemented_by`, `extern`, `unsafe`, `elab`, `macro`, `syntax`, `initialize`,
  `#eval`) appear in non-comment code across all `600` audited `src/` modules (`47`
  `Uniform2752Reader*.lean` + `553` `Uniform2752InteriorBand*.lean`). Every finite table,
  interleaving, polynomial, limb-injection, and tick-schedule check uses `decide +kernel`.

### Part I (`Uniform2752Reader*` / `Uniform2752ReaderLog*`, `cc7ba9ae4..b364e9d51`)

1. **Blocking `main` compile/interface mismatch in `Uniform2752ReaderAssembly` and
   `Uniform2752ReaderPhysical` (`21aad1d4b`, `83eb76c74`, `aefec79280`) — DEFECT ON `main`
   (exact fix ready at `109caa7db4`):**
   * Earlier commits `0aac0c1c7` and `d22406776` on `main` updated `Reader2752` in
     `src/Uniform2752SecurityImages2752.lean:77–112` to require key-record factorization fields
     `K : Type`, `keyRec : SecretKey → K`, `Ut / Us / Ub / Uo : K → …` (`W2752rec`),
     `Bx : Type`, and `recMap : RecordMap Dm K Bx keyRec`.
   * Later commits `21aad1d4b` (`src/Uniform2752ReaderAssembly.lean:60–76`) and `83eb76c74`
     (`src/Uniform2752ReaderPhysical.lean:57–80`) landed pre-`0aac0c1c7` constructors of
     `Reader2752` that omit `K`, `keyRec`, `Bx`, and `recMap` and still pass
     `Ut / Us / Ub / Uo : RawTable → SecretKey → …` (`W2752`), and `aefec79280` registered
     `Uniform2752ReaderAssembly`, `Uniform2752ReaderPhysical`, `Uniform2752ReaderWalkPrice`,
     `Uniform2752ReaderPanels`, `Uniform2752ReaderLog`, `Uniform2752ReaderLogAssembly`, and
     `Uniform2752ReaderLogPrice` in `lakefile.toml`.
   * Because `ReaderLogAssembly` imports `ReaderPhysical` (which imports `ReaderAssembly`),
     **six `lakefile.toml` targets (`Uniform2752ReaderAssembly`, `Uniform2752ReaderPhysical`,
     `Uniform2752ReaderWalkPrice`, `Uniform2752ReaderPanels`, `Uniform2752ReaderLogAssembly`,
     `Uniform2752ReaderLogPrice`) fail to compile from scratch on `main`**, and `main` currently
     has no `LogReader a Q → Reader2752 a Q` converter.
   * **Fix:** Follow-on commit `109caa7db4` (`src/Uniform2752ReaderRecord.lean`,
     `src/Uniform2752ReaderLogRecord.lean` (`LogReader.ofRecord`), and updated
     `src/Uniform2752ReaderAssembly.lean` / `src/Uniform2752ReaderPhysical.lean`) supplies the
     missing `K`, `keyRec`, `Bx`, `recMap` fields and bridges `LogReader a Q` to `Reader2752 a Q`.
2. **Submission target alignment (`images2752` vs `SignerLog.sub` vs `80`-word capped signer):**
   * On `main` (`068919721`), `src/Images2752.lean:13` still binds `images2752` to the `72,816`-byte
     `Signer.image`, whereas `Uniform2752ReaderLog*` hardcodes `SignerLog.sub`
     (`src/SignLogImage2752.lean`, currently the unpatched `72,984`-byte `955d7e95…` image). Thus
     the identity premise `same : images2752 = SignerLog.sub` required by `LogReader.ofRecord` is
     currently **false on `main`** until `Images2752.images2752` is switched to the log-enabled
     submission.
   * **Zero-edit compatibility with the `80`-word capped signer (`eb9d8170…`,
     `docs/reduction/VacuityAudit13_2752.md`):** `Uniform2752ReaderLog`,
     `Uniform2752ReaderLogAssembly`, and `Uniform2752ReaderLogPrice` never inspect `SignerLog.code`
     instructions (they refer only to `SignerLog.sub`, `SignerLog.sub.sizes`, and
     `machinePrograms SignerLog.sub`). Updating `SignerLog.code` in-place to the `80`-word capped
     binary (`eb9d8170…`, commit `3573ac44a`) and rebinding `images2752 := SignerLog.sub` makes
     `same : images2752 = SignerLog.sub` hold by `rfl` with zero edits to `Uniform2752ReaderLog*`.
3. **`Log.retained_transfer` (`src/Uniform2752ReaderLogAssembly.lean:33–41`) — UNSATISFIABLE ON
   UNPATCHED `SignerLog.sub` AND DOMAIN-BLOWUP HAZARD, SAFELY BYPASSED BY `Log.physicalReader`:**
   * `Log.retained_transfer` demands `(complete : SignerLog.sub.Completeness)` and
     `(covers : ∀ sk, footprint (liftM (SignerLog.sub.everyMessageSucceeds sk)) ⊆ D)` for a domain
     `D` with `D.card ≤ M_2752 = 970,000,000`.
   * On unpatched `SignerLog.sub` (`955d7e95…`), `Completeness` is false (`12..25` paid visits
     exceed `2^{36}` cycles). Even on the `80`-word capped binary (`eb9d8170…`),
     `everyMessageSucceeds sk` sequences `sign sk m` across **all `2^{256}` messages
     `m : Message`**, so its `liftM` footprint contains multi-block tag-`2` message-compression
     queries across `2^{256}` messages and cannot fit inside `D.card ≤ 970,000,000`.
   * **No impact on `Log.physicalReader`:** `Log.preparedReader` (`L51`) and `Log.physicalReader`
     (`L112`) take `transfer : logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean X)` as a
     direct hypothesis and **do not call `Log.retained_transfer`**. Supplying `transfer` via the
     per-`(sk, m)` `installedWin_permuted` + `exists_issue_domain` route
     (`src/ReaderIssueMachine2752.lean`, `src/ReaderIssueDomain2752.lean`;
     `docs/reduction/VacuityAudit12_2752.md`) bypasses `Log.retained_transfer` completely.
4. **Short physical walk, seed-fee split, empty-coordinate panels, and discarded-bit RV64 limb
   projections (`eb36467e4..da18c7895` + `LogPrice`) — SOUND & NON-VACUOUS:**
   * `Uniform2752ReaderProjections` (`ordinary_fits`, `owner_fits`, `doubleTip_fits`,
     `guardWord_fits`) proves by explicit finite injections and `decide +kernel` that the discarded
     high limb bits (`121`, `120`, `119` bits mod `131` for rows `2`, `3`, `12`; `121` bits mod
     `135` for row `7`) stay within `2^{256} * physicalCap row`, matching the exact RV64 `128`-bit
     modular reductions in `SignerLog.image` and discharging `WalkTest`'s target-cardinality check.
   * `Uniform2752ReaderProposal` → `Balance` → `Links` (`prefix_of_links`) → `Actual` →
     `Coverage` (`views_eq`, `covers`) → `WalkPrice` (`walk_price`) → `LogPrice` (`Log.walk_price`,
     `Log.panels`), together with `SeedBid` / `SeedFee` (`seed_fee`), `Empty` (`Entry`, `Desk`),
     `Sheet` (`specialized`), `Sites` (`SitePlan.layer_eq`), `DecodedRows` (`decoded_rows`,
     `rows_mixture`), and `Selection` (`selected_rows`), have jointly satisfiable, non-vacuous
     hypotheses. Section 1.5 lists the remaining unlanded producer bridges into `Log.physicalReader`.

### Part II (`Uniform2752InteriorBand*` and `Sieve`, through `45451a850` / `aefec79280`)

1. **Top-level `2,752` band route and `4711.5` budget fit (`SecurityBands2752`,
   `Uniform2752SecurityInputsBands`, `LowBalance2752`, `InteriorBandAssembly`, `ProgramSound`,
   `Ticks_q4..q28`) — SOUND & NON-VACUOUS:**
   * `Uniform2752SecurityInputsBands.balance` verifies `1064.02 + 2503.3 + 1144 = 4711.32 ≤ 4711.5`
     (`0.18`-unit margin), while `LowBalance2752.images2752_low_bill_of_bands` and
     `SecurityBands2752.images2752_security_of_bands` consume
     `joint : 2^20 * totalCost exactRows ≤ 2530580843`
     (`2530580843 / 2^20 ≈ 2413.350 < 2503.3`).
   * Across all `25` `Uniform2752InteriorBandTicks_q4..q28` modules (`75` `(k, q)` pairs,
     `9,704` `TickRow` entries of which `9,695` carry positive numerators),
     `Ticks.joint_of_schedules` (`src/Uniform2752InteriorBandTicks.lean:45–63`) checks by
     `decide +kernel` that the certified integer ticks sum to `≤ 2,530,580,843` (`2,530,579,886`
     ticks, `957` ticks below cap).
2. **`Uniform2752InteriorBandSieve*` stack (`72f50b3f7..45451a850`, registered at `aefec79280`) —
   SOUND, UNCONDITIONAL, AND KERNEL-VERIFIED:**
   * **Physical minimal fibers → fast lookup → packed `agg` → `binsFast` (`57b3eb65e`,
     `8daa92fcf..b2e5b108a`):**
     `MinRef.physical_count` and `MinRef.weighted` (`src/Uniform2752InteriorBandMinRef.lean:87–108`)
     prove unconditionally that every physical minimal-set fiber `(m, g, a, z, e)` is bounded by
     `SieveRef.minimal m g a z e`. `minimal_fast` (`SieveMinimalLookup.lean:169`, `29,073` sparse
     entries in `MinimalTable0..6` plus `minimal_box`), `agg_look` (`SieveAggLookup.lean:180`,
     `72`-bit carry-free polynomial packing `encB 72 12` with max lane `< 2^{50} < 2^{72}`), and
     `bins_eq` (`SieveBinsLookup.lean:119`, `34` `SieveBinsData` shards) are proved for **all**
     natural arguments with zero open premises, and match `BinsPaid.row` (`row_eq`, `paid_row`) and
     `LongMass.longBill` (`long_mass`) definitionally (`rfl`).
   * **Pruned short chains & unconditional piecewise `extraRef` bound (`82285540b..45451a850`):**
     `shortSets_eq` (`SieveChains.lean:182`) proves the pruned `235,324`-chain scan `chainsA`
     equals the `42,806` `shortSets` (`m ≤ 5`, `gap ≤ 36`) of the `5,547,227`-chain reference
     `chains`; `ShortEntry.short_entry` and `ShortItem.item_mem` (`ShortItem.lean:17–34`) connect
     physical short completions `(S, E)` directly to `binKeys` and `menuOf caps (shortKey S E)`.
     `extra_le` (`SieveBound.lean:182`) and `extra0_le..extra20_le` (`SieveBoundAll.lean:95–152`)
     prove closed group-sum upper bounds on `extraRef q r caps i h c` across all `18` nonempty
     columns `c ∈ {0..7, 9..14, 17..20}` with **zero open hypotheses**.
   * **Combinatorial emptiness of skipped columns `c ∈ {8, 15, 16}` (minor convenience gap):**
     `SieveBoundAll.lean` omits `extra8_le`, `extra15_le`, and `extra16_le`. Since
     `colOf p = 7 * least p + lastAge1 p` satisfies `least p ≤ lastAge1 p - 1` whenever
     `lastAge1 p > 0`, the pairs `(least, lastAge1) ∈ {(1,1), (2,1), (2,2)}` (`c ∈ {8, 15, 16}`)
     have no chains; `pieces_cover` already verifies `ChOf 8 = ChOf 15 = ChOf 16 = []`, whence
     `entriesL c = []` and `extraRef q r caps i h c = 0`. Adding a `4`-line `extra_all_le (c : ℕ)`
     wrapper will simplify uniform `sieveRef` evaluation over `7 * f + z`.
3. **Physical block-recursion stack and remaining open producers for `joint_of_kernel`:**
   * All landed program, boundary, mixture, sweep, transport, and tariff theorems
     (`physical_program`, `Program.trace_pay`, `Boundary.Ends.checked`, `Shape.ends_of`,
     `first_check`, `group_advance`, `Encoded.grid_sweep`, `Catalog.grid_bill`, `Prices.paid`,
     `Fanout.physical_bill`, `Transport.transport_le_fast`, `Rates.rates_of_cert`) have
     satisfiable, non-vacuous hypotheses.
   * Five producer bridges remain to be landed on `main` to close `joint : 2^20 * totalCost exactRows ≤ 2530580843`:
     (i) `RecurTarget` (`ratValue ≤ value`), (ii) fast `mainH`/`sieveRef`/`upperRef` evaluation +
     bridge from `Catalog.grid_bill` (`upperRef`) via `FirstTerms.first_bound` to `MixFit`,
     (iii) bridge from `Core.core`/`Core.tail`/`Matrix.build` to `EntryFit`, (iv) interior schedule
     `PathsAt` (`cover` and `cost`) + `Fanout.Valid` / `Encoded.Sweep` instantiation, and (v)
     per-band certificate evaluations discharging `BandProof` (`roundedValue = some …`) and
     `Certified f` across `cases selected k q`.

---

## Part I: `Uniform2752Reader*` and `Uniform2752ReaderLog*` Physical Reader Stack

### 1.1 Module and theorem inventory (`cc7ba9ae4..b364e9d51`)

| Module (`src/`) | Main theorem / definition | Key hypotheses | Producer status on `main` (`068919721`) | Verdict |
|---|---|---|---|---|
| `Uniform2752ReaderLog` | `logPrograms`, `logWin`, `LogReader` | `Ut/Us/Ub/Uo : K → …` (`W2752rec`), `Bx`, `recMap : RecordMap Dm K Bx keyRec` | Consumed by `ReaderLogAssembly`; lacks `LogReader → Reader2752` bridge on `main` (ready at `109caa7db4`) | **SOUND** (needs `109caa7db4`) |
| `Uniform2752ReaderLogAssembly` | `Log.retained_transfer`, `Log.preparedReader`, `Log.physicalReader` | `GridBounds`, `UpperFacts`, `OwnerFacts`, `transfer`, `recMap` | **Fails to compile on `main`** via `ReaderPhysical` / `ReaderAssembly` mismatch (§1.2); `retained_transfer` bypassed (§1.3) | **`physicalReader` SOUND** once `109caa7db4` lands; **`retained_transfer` DEAD** |
| `Uniform2752ReaderAssembly` | `preparedReader` | Pre-`0aac0c1c7` `Ut/Us/Ub/Uo : RawTable → SecretKey → …` | **COMPILE DEFECT ON `main`:** constructs `Reader2752` without `K`, `keyRec`, `Bx`, `recMap` (`109caa7db4` fixes) | **BROKEN ON `main`** (fix at `109caa7db4`) |
| `Uniform2752ReaderPhysical` | `GridBounds`, `physicalReader` | `source`, `path`, `ft`, `fs`, `fb`, `fo` | **COMPILE DEFECT ON `main`:** inherits `ReaderAssembly` break (`109caa7db4` fixes) | **BROKEN ON `main`** (fix at `109caa7db4`) |
| `Uniform2752ReaderLogPrice` | `Log.walk_price`, `Log.panels` | `WalkTest (machinePrograms SignerLog.sub) sk`, `Calm`, `ReaderLeaf` | Imports `ReaderWalkPrice` & `ReaderPanels` (blocked by `ReaderPhysical` compile break until `109caa7db4`); logic clean | **LOGIC SOUND** (needs `109caa7db4`) |
| `Uniform2752ReaderWalkPrice` | `WalkTest`, `walk_price` | `Calm`, `covers`, `links` (`LinkWitness`), `fits` | Fed by `Coverage.covers`, `Links.prefix_of_links`, `Projections.*_fits` | **SOUND** |
| `Uniform2752ReaderPanels` | `ReaderLeaf`, `ReaderLeaf.physical` | `Desk images2752.sizes`, `Clean`, `fresh`, `disjoint` | Fed by `Sites.SitePlan`, `Empty.Desk`, `Sheet` (`sizes_same : SignerLog.sub.sizes = images2752.sizes := rfl`) | **SOUND** |
| `Uniform2752ReaderIncidence` | `Bid.guard`, `cap_le_hit` | `target`, `(univ.filter b.target).card ≤ 2^256 * cap`, `hit ≤ cap` | Discharged by `Uniform2752ReaderProjections` (`*_fits`) and `physicalCap` | **SOUND** |
| `Uniform2752ReaderProjections` | `ordinary_fits`, `owner_fits`, `doubleTip_fits`, `guardWord_fits` | None (`(121,131)`, `(120,131)`, `(119,131)`, `(121,135)` mod projections) | Unconditional theorems proved via finite injections + `decide +kernel` | **SOUND (UNCONDITIONAL)** |
| `Uniform2752ReaderProposal` .. `Coverage` | `Proposal.bound`, `Balance.step_le`, `prefix_of_links`, `Actual.bound`, `views_eq`, `covers` | `LinkWitness` (`zero`, `saved`, `once`), `Calm` (`4` launch padding steps), `6 ≤ Q` | Jointly satisfiable on `(Q-2)`-step `replayViews` / `(Q-6)`-step `walkViews` (§1.4) | **SOUND** |
| `Uniform2752ReaderSeedBid` / `SeedFee` | `seed_ne_padding`, `seed_first`, `other_bid`, `seed_fee` | `pkPos ≤ 3`, `Calm`, `seedQuery sk ∉ LaunchQueries` | Satisfiable: launch queries are tag-`0` PK words `0..3`; `seedQuery` has tag `1` (`1 ≠ 0`) | **SOUND** |
| `Uniform2752ReaderEmpty` / `Sheet` / `Sites` | `Desk`, `Sheet.specialized`, `SitePlan.deep_low`, `SitePlan.layer_eq` | `Entry.Clean`, `SitePlan.Clean`, `SitePlan.Fresh`, `Pairwise Disjoint` | Satisfiable on `Empty`-coordinate physical tags; `deep_low` mod `256 = 231` | **SOUND** |
| `Uniform2752ReaderDecodedRows` / `Selection` | `decoded_rows`, `rows_mixture`, `SelectorMass`, `selected_rows` | Partition of `Fin (2^64)` into `≤ 14` row fibers with caps `physicalCap` | Satisfiable (`∑ SelectorMass.count = 2^64`, exact equality via `sum_biUnion`) | **SOUND** |
| `Uniform2752ReaderCounts` .. `Population` | `GridTop.grid_top`, `Priced.priced_source`, `Population.path_bound` | Per-key `walk_price` average + `installedPath2752_gates_pop` + R9 + live fees | Consumed by `GridBounds.source` and `GridBounds.path` | **SOUND** |

---

### 1.2 Blocking `main` compile/interface mismatch (`21aad1d4b`, `83eb76c74`, `aefec79280`)

On `main` (`068919721`), `src/Uniform2752SecurityImages2752.lean:77–112` (landed via `0aac0c1c7` and
`d22406776`) defines `Reader2752` with key-record factorization:

```lean
structure Reader2752 (a : ℚ) (Q : ℕ) where
  Dm : Finset Query
  card : Dm.card ≤ M_2752
  K : Type
  keyRec : SecretKey → K
  Ut : K → W2752rec 0
  Us : K → W2752rec 1
  Ub : K → W2752rec 2
  Uo : K → W2752rec 3
  ...
  Bx : Type
  recMap : RecordMap Dm K Bx keyRec
```

where `W2752rec i` (`L68–70`) has no `RawTable` argument (`Ut k` depends only on the key record
`k : K`, enforced by `RecordMap Dm K Bx keyRec`).

However, `src/Uniform2752ReaderAssembly.lean:51–76` (landed at `21aad1d4b`) still takes
`(Ut : RawTable → SecretKey → W2752 0)` (and similarly `Us`, `Ub`, `Uo`) and constructs
`{ Dm := D, card := hD, Ut := Ut, Us := Us, Ub := Ub, Uo := Uo, … : Reader2752 a Q }` **without**
`K`, `keyRec`, `Bx`, or `recMap`. Because `lakefile.toml` (`aefec79280`) includes
`Uniform2752ReaderAssembly` and its downstream importers:

```text
Uniform2752ReaderAssembly
  └── Uniform2752ReaderPhysical
        ├── Uniform2752ReaderWalkPrice ──┐
        ├── Uniform2752ReaderPanels ─────┼── Uniform2752ReaderLogPrice
        └── Uniform2752ReaderLogAssembly
```

all six modules fail to build from scratch on `main`. Furthermore, while
`src/Uniform2752ReaderLog.lean:33–69` already defines `LogReader` with the updated `K`, `keyRec`,
`W2752rec`, `Bx`, and `recMap` fields, `main` does not yet include the converter from
`LogReader a Q` to `Reader2752 a Q`.

**Resolution (`109caa7db4`):** Follow-on commit `109caa7db4` introduces
`src/Uniform2752ReaderRecord.lean` and `src/Uniform2752ReaderLogRecord.lean`
(`LogReader.ofRecord (same : images2752 = SignerLog.sub) (R : LogReader a Q) : Reader2752 a Q`)
and updates `Uniform2752ReaderAssembly.lean` and `Uniform2752ReaderPhysical.lean` to pass `K`,
`keyRec`, `Bx`, and `recMap`. Landing `109caa7db4` restores compilation across all six targets and
bridges `Log.physicalReader` into `SecurityClose2752` / `SecurityBands2752`.

---

### 1.3 Submission identity (`images2752 = SignerLog.sub`) and `Log.retained_transfer`

1. **`images2752` vs `SignerLog.sub` vs the `80`-word capped signer (`eb9d8170…`):**
   * On `main`, `src/Images2752.lean:13` still points `images2752` at the `72,816`-byte
     `Signer.image`, whereas `src/Uniform2752ReaderLog.lean:22–28` defines
     `logPrograms := machinePrograms SignerLog.sub`. Consequently, `same : images2752 = SignerLog.sub`
     cannot be instantiated until `Images2752` switches to the failure-log submission.
   * Meanwhile, `src/SignLogCode2752.lean` on `main` still holds the unpatched `72,984`-byte
     `SignerLog.image` (`955d7e95…`), whose `12..25`-visit executions exceed `2^{36}` cycles
     (`docs/reduction/VacuityAudit10_2752.md`, `docs/reduction/VacuityAudit13_2752.md`).
   * Inspection of `Uniform2752ReaderLog.lean`, `Uniform2752ReaderLogAssembly.lean`,
     `Uniform2752ReaderLogPrice.lean`, and `Uniform2752ReaderPanels.lean` confirms **zero**
     dependency on the instruction array `SignerLog.code`: `Log.panels`
     (`src/Uniform2752ReaderLogPrice.lean:77–98`) uses only the definitional size equality
     `SignerLog.sizes_same : SignerLog.sub.sizes = images2752.sizes := rfl` (`PK_BYTES = 64`,
     `SIG_BYTES = 2752`). Updating `SignerLog.code` in-place to the `80`-word capped binary
     (`eb9d8170…`, commit `3573ac44a`) and setting `images2752 := SignerLog.sub` satisfies
     `same : images2752 = SignerLog.sub` by `rfl` with no changes to `Uniform2752ReaderLog*`.

2. **Why `Log.retained_transfer` (`src/Uniform2752ReaderLogAssembly.lean:33–41`) must stay bypassed:**
   `Log.retained_transfer` has signature:
   ```lean
   theorem retained_transfer (a : ℚ) (Q : ℕ) (D : Finset Query)
       (complete : SignerLog.sub.Completeness)
       (covers : ∀ sk, footprint (liftM (SignerLog.sub.everyMessageSucceeds sk)) ⊆ D) ... :
       logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean ...)
   ```
   * First, on unpatched `SignerLog.sub` (`955d7e95…`), `complete` is **false** (worst-case signing
     exceeds `CYCLE_LIMIT = 2^{36}`).
   * Second, even after `SignerLog.code` is updated to the `80`-word capped binary (`eb9d8170…`),
     `SignerLog.sub.everyMessageSucceeds sk` iterates over **every `m : Message`** (`2^{256}`
     messages, including arbitrary-length messages whose tag-`2` message-compression queries vary
     with `m`). Its lifted oracle footprint cannot fit inside a single finite domain `D` of
     cardinality `D.card ≤ M_2752 = 970,000,000`.
   * **Why `Log.physicalReader` is unaffected:** Neither `Log.preparedReader`
     (`src/Uniform2752ReaderLogAssembly.lean:51`) nor `Log.physicalReader` (`L112`) calls
     `Log.retained_transfer`; both accept
     `transfer : logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (Grid.gridTable …))`
     directly. The per-`(sk, m)` destination-exchange theorem `installedWin_permuted`
     (`src/ReaderIssueMachine2752.lean`) paired with `exists_issue_domain`
     (`src/ReaderIssueDomain2752.lean`, `D.card ≤ 964,536,577 ≤ 970,000,000`; audited in
     `docs/reduction/VacuityAudit12_2752.md`) supplies `transfer` without `Completeness` or
     `everyMessageSucceeds`.

---

### 1.4 Verification of newly landed walk-pricing, seed-fee, panel, and projection modules

1. **Discarded-bit limb projections (`Uniform2752ReaderIncidence`, `Uniform2752ReaderProjections`):**
   * `Bid.guard` (`src/Uniform2752ReaderIncidence.lean:33–53`) bounds single-draw target hit
     probability on `Fin (2^64)^4` (`(2^{64})^4 = 2^{256}` outputs) whenever
     `(univ.filter b.target).card ≤ 2^256 * cap` and `cap ≤ hit`.
   * `src/Uniform2752ReaderProjections.lean:45–138` proves four unconditional cardinality bounds by
     constructing explicit injections into `Fin (2^64) × Fin (2^{128-n}) × Fin ⌈2^64 / d⌉` and
     checking `2^{128-n} * ⌈2^64 / d⌉ ≤ physicalCap row` with `decide +kernel`:
     * `ordinary_fits` (row `2`, `(n, d) = (121, 131)`): `2^7 * 140814840257324810 ≤ 18024384000000000000 = physicalCap 2`;
     * `owner_fits` (row `3`, `(n, d) = (120, 131)`): `2^8 * 140814840257324810 ≤ 36048768000000000000 = physicalCap 3`;
     * `doubleTip_fits` (row `12`, `(n, d) = (119, 131)`): `2^9 * 140814840257324810 ≤ 72097536000000000000 = physicalCap 12`;
     * `guardWord_fits` (row `7`, `(n, d) = (121, 135)`): `2^7 * 136642548694144816 ≤ 17490342000000000000 = physicalCap 7`.
     These `(n, d)` pairs match the exact `128`-bit RV64 limb reductions mod `131` (ordinary Wagner
     node, owner, and doubled leaf tip) and mod `135` (guard word) in `SignerLog.image`.

2. **Linked amortised prefix budget and short physical walk (`Proposal` → `WalkPrice` → `LogPrice`):**
   * `Links.prefix_of_links` (`src/Uniform2752ReaderLinks.lean:45–81`) proves `PrefixBudget k (Q - 6)`
     (`∑_{i < m} k i ≤ m` for every prefix `m ≤ Q - 6`) from a `LinkWitness` in which every step with
     `k i > 1` (`k i ≤ m + 1`) maps injectively (`once`) to `k i - 1` strictly earlier steps
     (`saved : link i j < i`) whose tick count is `0` (`zero : k (link i j) = 0`). This hypothesis is
     non-vacuous and models multi-proposal steps (e.g. a double-tip or seed+proposal step) paid for
     by earlier cached, framed, or post-termination zero-proposal steps.
   * `Coverage.views_eq` and `Coverage.covers` (`src/Uniform2752ReaderCoverage.lean:38–88`) equate
     the `(Q - 2)`-step `replayViews` after `4` calm launch padding steps (`Calm P sk`, requiring
     `6 ≤ Q`) with `(Q - 6)`-step `walkViews` on `Panel.suffix u.2.2`, and `WalkPrice.walk_price` /
     `Log.walk_price` (`src/Uniform2752ReaderLogPrice.lean:51–73`) lift per-step bid bounds to the
     key's full source price.

3. **Seed-fee split, empty-coordinate panels, and decoded row mixtures (`SeedBid`, `SeedFee`,
   `Empty`, `Sheet`, `Sites`, `DecodedRows`, `Selection`):**
   * `SeedFee.seed_fee` (`src/Uniform2752ReaderSeedFee.lean:39–67`) splits out the tag-`1` seed
     hash query (`seedQuery sk`) before the physical panel walk; its disjointness premise from the
     `4` calm launch queries holds because launch queries are tag-`0` PK words (`pkQuery pk j`,
     `j < 4`) whereas `seedQuery` has tag `1`.
   * `SitePlan.Clean` (`src/Uniform2752ReaderSites.lean:42–53`) requires `other es r w = some w`
     only when `frame r ≠ none ∨ r = padding`. Because `frame r ≠ none` occurs only on tag-`2`
     message-block queries and `SitePlan` rules operate on non-padding tag-`0` queries, `Clean`,
     `Fresh`, and `Pairwise Disjoint` are jointly satisfiable.
   * `SitePlan.deep_low` (`src/Uniform2752ReaderSites.lean:88`) checks low byte `231` (`0xe7`, the
     exact domain-separator byte of deep Wagner/chain hashes) on `Empty`-coordinate physical tags.
   * `DecodedRows.decoded_rows` (`src/Uniform2752ReaderDecodedRows.lean:47–78`) and
     `Selection.selected_rows` (`src/Uniform2752ReaderSelection.lean:41–73`) partition `Fin (2^64)`
     into at most `14` row fibers (`Fin 14`) without overlap (`sum_biUnion`), matching `rowFee`.

---

### 1.5 Remaining unlanded producers for `Log.physicalReader` on `main`

Once `109caa7db4` (`Uniform2752ReaderRecord` / `Uniform2752ReaderLogRecord`) and the in-place
`80`-word capped `SignerLog.code` (`eb9d8170…`) + `Images2752` switch land, closing
`Log.physicalReader` requires four concrete producer packages:

1. **Key-record average from `Log.walk_price` + `SeedFee.seed_fee` to `GridBounds.source`:**
   summing `Log.walk_price` across `k : K` via `Priced.priced_source` and instantiating `WalkTest`
   (`Calm`, `LinkWitness`, and concrete `ReaderLeaf` / `SitePlan` / `Tags` rules for
   `machinePrograms SignerLog.sub`).
2. **Destination-exchange `transfer` and `GridBounds.path`:**
   connecting `PreservesInstalled` on `SignerLog.sub` (`eb9d8170…`) with `installedWin_permuted` +
   `exists_issue_domain` (for `transfer`) and `Population.path_bound` +
   `installedPath2752_gates_pop` + R9 + the `3,115,009`-call floor (`SignLogCallFloor2752`) + live
   fee expectations (`eD`, `eM`, `eA`) (for `GridBounds.path`).
3. **Concrete `UpperFacts` and `OwnerFacts` (`ft`, `fs`, `fb`, `fo`):**
   discharging the four static upper/owner weight-table checks on `Ut`, `Us`, `Ub`, `Uo : K → W2752rec i`.
4. **Concrete `RecordMap Dm K Bx keyRec`:**
   instantiating `Uniform2752MaskRecord` on the issue domain `Dm` (`Dm.card ≤ 970,000,000`).

---

## Part II: `Uniform2752InteriorBand*` and `Uniform2752InteriorBandSieve*` Stack

### 2.1 End-to-end architecture and theorem inventory

```text
SecurityBands2752.images2752_security_of_bands / LowBalance2752.images2752_low_bill_of_bands
  └── Uniform2752SecurityInputsBands.security_inputs_bands (balance: 1064.02 + 2503.3 + 1144 = 4711.32 ≤ 4711.5)
        └── joint : 2^20 * totalCost exactRows ≤ 2530580843   (2413.350 < 2503.3)
              └── InteriorBandAssembly.joint_of_kernel
                    ├── Ticks.joint_of_schedules (25 Ticks_q4..q28 shards, 9,704 TickRows, decide +kernel)
                    ├── PathsAt (A k q) k q (cover on interiorD ∧ Helpers.A; cost avg ≤ price)   [OPEN]
                    ├── Certified f (f k q c prev ≤ xOf (bandsAt k q) c)                         [OPEN]
                    └── ProgramSound.sound_of_programs (∀ k q c, BandProof)
                          ├── RecurTarget (ratValue ≤ value)                                     [OPEN]
                          ├── eval : inputs.roundedValue = some (f k q c prev)                   [OPEN]
                          └── PhysicalProgram.physical_program + TracePay.trace_pay
                                ├── Shape.ends_of + EndCheck.Ends.checked (checked by ShapeCheck pattern)
                                ├── EntryFit (Core.core/tail + Matrix.build → PhysicalRow)       [OPEN]
                                ├── MixFit (upperRef + FirstTerms.first_bound → MixFit)          [OPEN]
                                └── GridSweep.grid_sweep + PhysicalBill.physical_bill
                                      ├── Rates.rates_of_cert + Transport.transport_le_fast + Price.price
                                      └── GridBill.grid_bill + MixItem.Prices.paid
                                            ├── MinRef.physical_count / weighted → SieveMinimalLookup.minimal_fast
                                            ├── SieveAggLookup.agg_look → SieveBinsLookup.bins_eq (rfl with BinsPaid.row)
                                            └── SieveChains.shortSets_eq + ShortItem.item_mem → SieveBoundAll.extra0_le..extra20_le
```

| Layer / Module (`src/`) | Main theorem | Hypothesis / producer status on `main` (`068919721`) | Verdict |
|---|---|---|---|
| `Uniform2752SecurityInputsBands`, `LowBalance2752`, `SecurityBands2752` | `balance`, `security_inputs_bands`, `images2752_low_bill_of_bands`, `images2752_security_of_bands` | `4711.32 ≤ 4711.5` and `F = 1136` ledger check proved by `decide +kernel`; consumes `joint : 2^20 * totalCost exactRows ≤ 2530580843` | **SOUND** |
| `Uniform2752InteriorBandTicks` + `Ticks_q4..q28` (`25` shards) | `Ticks.joint_of_schedules`, `hT_k_q`, `total_ticks` | **Proved unconditionally (`decide +kernel`)** across all `75` `(k, q)` pairs (`4 ≤ q ≤ 28`, `k ∈ Fin 3`) and `9,704` `TickRow`s (`9,695` nonzero); sum `= 2,530,579,886 ≤ 2,530,580,843` | **SOUND (UNCONDITIONAL)** |
| `Uniform2752InteriorBandAssembly`, `ProgramSound`, `Schedule` | `joint_of_kernel`, `sound_of_programs`, `joint_of_paths` | Sound reduction from `joint` to `PathsAt`, `BandProof`, and `Certified f` | **SOUND** |
| `Uniform2752InteriorBandPhysicalProgram`, `PhysicalDate`, `PhysicalStep`, `TracePay` | `physical_program`, `Program.trace_pay`, `first_check`, `group_advance` | Sound `11`-block (`L < 11`) backward induction assuming `Ends`, `EntryFit`, `MixFit`, and trace `Step` witnesses | **SOUND** |
| `Uniform2752InteriorBandShape`, `Ends`, `EndCheck` | `Shape.ends_of`, `Ends.checked`, `Ends.mix` | Sound reduction of `Ends u q inputs guard` to decidable boolean `Shape.check` | **SOUND** |
| `Uniform2752InteriorBandGridSweep`, `GridBill`, `MixItem`, `MixMass`, `LongMass`, `ShortMass`, `BinsPaid` | `Encoded.grid_sweep`, `Catalog.grid_bill`, `Prices.paid`, `long_mass`, `short_mass`, `paid_row` | Sound physical contact-sieve pricing bound ending at `((upperRef q r j.val tr K).getD t 0 : ℚ) / 2^224` | **SOUND** |
| `Uniform2752InteriorBandPhysicalBill`, `Transport`, `Rates`, `UpperRoot`, `Price` | `Fanout.physical_bill`, `coeffFast_eq`, `transport_le_fast`, `rates_of_cert`, `upper_root` | Sound Pareto transport & root-eliminated slot tariff bound from `Rates.Cert` | **SOUND** |
| `Uniform2752InteriorBandMinRef` | `MinRef.physical_count`, `MinRef.weighted` | **Proved unconditionally:** bounds physical minimal-set fiber cardinality by `SieveRef.minimal m g a z e` | **SOUND (UNCONDITIONAL)** |
| `Uniform2752InteriorBandSieveMinimalLookup` + `MinimalTable0..6` | `minimal_fast` | **Proved unconditionally:** `∀ m g a1 z1 e, minimal m g a1 z1 e = minFast m g a1 z1 e` (`29,073` sparse entries + `minimal_box`) | **SOUND (UNCONDITIONAL)** |
| `Uniform2752InteriorBandSieveAggLookup` + `AggData0..6` | `agg_look` | **Proved unconditionally:** `72`-bit carry-free polynomial identity `encB 72 12` (`max < 2^50 < 2^72`) | **SOUND (UNCONDITIONAL)** |
| `Uniform2752InteriorBandSieveBinsLookup` + `BinsData0..33` | `bins_eq` | **Proved unconditionally:** `∀ i M eta' low col, bins i M eta' low col = binsFast i M eta' low col`; `rfl`-compatible with `BinsPaid.row` | **SOUND (UNCONDITIONAL)** |
| `Uniform2752InteriorBandSieveChains`, `ShortEntry`, `ShortItem` | `shortSets_eq`, `chunk_big`, `short_entry`, `item_mem`, `key_fields` | **Proved unconditionally:** `235,324` pruned `chainsA` yield the exact `42,806` `shortSets` of the `5,547,227`-chain `chains`; physical `(S, E)` maps into `binKeys` and `menuOf` | **SOUND (UNCONDITIONAL)** |
| `Uniform2752InteriorBandSieveComplete`, `Columns`, `Bound`, `ColAll`, `BoundAll` (+ `Pieces0..7`, `SetsData0..5`, `ColData0..16`) | `interleave_sound`, `extra_groups`, `extra_le`, `pieces_cover`, `extra0_le` .. `extra20_le` | **Proved unconditionally** across all `18` nonempty columns `c ∈ {0..7, 9..14, 17..20}`; `c ∈ {8, 15, 16}` have `ChOf c = []` (§2.2) | **SOUND (UNCONDITIONAL)** |

---

### 2.2 Detailed audit of the `Uniform2752InteriorBandSieve*` stack (`72f50b3f7..45451a850`)

1. **Exact alignment between physical contact fibers and `SieveRef` (`MinRef` → `BinsLookup`):**
   * `src/Uniform2752InteriorBandMinRef.lean:87–108` proves `physical_count` and `weighted` with
     no unproved hypotheses, mapping physical minimal arc sets in fiber `v = (m, g, a, z, e)` into
     `SieveRef.minList` (`width = 128`, `NA = 189` arcs across ages `0..5`).
   * `src/Uniform2752InteriorBandSieveMinimalLookup.lean:169` proves
     `minimal_fast (m g a1 z1 e : Nat) : minimal m g a1 z1 e = minFast m g a1 z1 e` for **all**
     `5`-tuples: inside `g ≤ 128 ∧ e ≤ 2 ∧ a1 ≤ 6 ∧ z1 ≤ 6` it looks up the `29,073` nonzero
     entries in `MinimalTable0..6` (verified by `tab_ok` via `decide +kernel`), and outside that
     box it applies `minimal_box` (`= 0`).
   * `src/Uniform2752InteriorBandSieveAggLookup.lean:180` proves `agg_look` by packing `12` terms
     into `72`-bit lanes (`encB 72 12`). Lane-overflow audit: each raw `minimal` count is bounded
     by `2^{34}`, multiplied by fee/age weights `≤ 8001 * 7`, giving lane sums `< 2^{50} ≪ 2^{72}`,
     so zero inter-lane carry can occur (`pack12_inj` proves injectivity rigorously from explicit
     per-lane bounds `hi < 2^B`, not by unchecked modular arithmetic).
   * `src/Uniform2752InteriorBandSieveBinsLookup.lean:119` proves
     `bins_eq (i M eta' low col : Nat) : bins i M eta' low col = binsFast i M eta' low col` for all
     `5`-tuples (`= 0` outside `i ≤ 7 ∧ M ≤ 33 ∧ eta' ≤ 2 ∧ low ≤ 128 ∧ col < 21`).
   * **Definitional (`rfl`) compatibility with `BinsPaid` and `LongMass`:**
     `src/Uniform2752InteriorBandBinsPaid.lean:39–55` proves `row_eq` and `paid_row` directly in
     terms of `Uniform2752InteriorBandSieveBinsRef.bins`, and
     `src/Uniform2752InteriorBandLongMass.lean:45–68` folds `paid_row` into `mainH` of
     `Uniform2752InteriorBandSieveUpperRef.lean:105`. Thus `bins_eq` rewrites `mainH` directly into
     `binsFast` with zero adapter glue.

2. **Pruned short-chain enumeration and physical-to-reference short-item bridge:**
   * `src/Uniform2752InteriorBandSieveChains.lean:182` (`shortSets_eq`) proves that pruning the
     `5,547,227`-chain depth-`5` tree `chains 5 0 0 false` by remaining-coverability (`chainsA`,
     `235,324` chains across chunks `0..23`, with `chunk_big` proving `chunkA arcsL j = []` for
     `j ≥ 24`) produces the **exact same list** of `42,806` `shortSets` (`m ≤ 5`, `gap ≤ 36`) in
     identical order.
   * On the physical side, `ShortEntry.short_entry` (`src/Uniform2752InteriorBandShortEntry.lean:37`)
     and `ShortItem.item_mem` / `key_fields` (`src/Uniform2752InteriorBandShortItem.lean:17–34`)
     prove without open premises that every valid physical short set `S` (`S.card ≤ 5`,
     `(missing S).card ≤ 36`, `¬(S.card = 3 ∧ (missing S).card = 0)`) and interior age-`≥ 3`
     deletion `E` produces `shortKey S E ∈ binKeys` with matching `(m, g, mandatory)` in
     `menuOf caps (shortKey S E)` and `colOf (encoded S) = Large.Profile.col S`,
     `Family.premium S = feeOf (encoded S) / 91`. This connects `ShortMass.short_mass` directly to
     `SieveUpperRef.extraRef`.

3. **Unconditional piecewise upper bounds `extra0_le..extra20_le` and empty columns `8, 15, 16`:**
   * `src/Uniform2752InteriorBandSieveBound.lean:182` (`extra_le`) relaxes `extraRef q r caps i h c`
     by taking the per-piece group maximum across `44` interleaving pieces (`Pieces0..7`, verified
     against `slOf 0..23` by `pk0..pk43` and `slOf_pieces`). Because `sum_max ≥ max_sum` on natural
     numbers (`mxOf_mono` / `le_piece_sum`), this upper relaxation is unconditionally sound for all
     `(q, r, caps, i, h)`.
   * `src/Uniform2752InteriorBandSieveBoundAll.lean:95–152` proves `18` closed, zero-premise
     theorems `extra0_le..extra7_le`, `extra9_le..extra14_le`, `extra17_le..extra20_le`:
     ```lean
     theorem extra{c}_le (q r : Nat) (caps : List Nat) (i h : Nat) :
         extraRef q r caps i h {c} ≤
           ((ChOf {c}).map fun ch =>
             (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum
     ```
   * **Audit of the three skipped columns `c ∈ {8, 15, 16}`:**
     In `src/Uniform2752InteriorBandSieveShortRef.lean:141`,
     `colOf p = 7 * least p + lastAge1 p`, where `least p = min([2] ++ ages p) ∈ {0, 1, 2}` and
     `lastAge1 p` is `0` if `lastHi 0 p < 128` and `age p_last + 1 ∈ {1..6}` if `lastHi 0 p = 128`.
     Whenever `lastAge1 p > 0`, `p_last ∈ p` forces `least p ≤ age p_last = lastAge1 p - 1`.
     Hence:
     * `c = 8` (`least = 1`, `lastAge1 = 1`, i.e. `age p_last = 0` vs `least = 1`),
     * `c = 15` (`least = 2`, `lastAge1 = 1`, i.e. `age p_last = 0` vs `least = 2`), and
     * `c = 16` (`least = 2`, `lastAge1 = 2`, i.e. `age p_last = 1` vs `least = 2`)
     are combinatorially empty! Indeed, `ChOf 8 = []`, `ChOf 15 = []`, and `ChOf 16 = []` in
     `SieveColAll.lean:27–49`, and `pieces_cover` (`SieveBoundAll.lean:87`, already proved by
     `decide +kernel`) verifies `pieces.all (fun x => (x.2.getD c []).isEmpty) = true` for
     `c ∈ {8, 15, 16}`. Instantiating `extra_le c pieces_cover` at `c = 8, 15, 16` (with `[]`
     witnesses, plus `c ≥ 21`) yields `extraRef q r caps i h c ≤ 0` immediately; packaging a
     `4`-line `extra_all_le (c : Nat)` wrapper is recommended so `sieveRef`
     (`SieveUpperRef.lean:133`, which sums `HRef q r caps h (7 * f + z)` over all `f < 3, z < 7`)
     can bound every column uniformly without special-casing `8, 15, 16`.

---

### 2.3 Remaining open producer bridges for `InteriorBandAssembly.joint_of_kernel`

Every theorem currently landed in `src/Uniform2752InteriorBand*.lean` is non-vacuous and has
satisfiable premises. To produce the closed theorem
`joint : 2^20 * totalCost exactRows ≤ 2530580843` consumed by `LowBalance2752` and
`SecurityBands2752`, five producer modules/families remain to be landed on `main`:

1. **`RecurTarget` (`src/Uniform2752InteriorBandTargets.lean:33–40`):**
   `Inputs.rounded` (`src/Uniform2752InteriorBandProgram.lean:28`) and `BandProof`
   (`src/Uniform2752InteriorBandProgramSound.lean:21`) require
   `RecurTarget inputs.den inputs.front inputs.T0 inputs.T4 inputs.blocks inputs.initial`, stating
   that whenever integer `value` returns `some x`, the exact rational backward recursion satisfies
   `ratValue … ≤ x` (ceiling-division soundness of `Uniform2752InteriorBandValue.blockStep` /
   `flagStep` / `advance` against `Uniform2752InteriorBandTargets.qblockStep` / `qflagStep` /
   `qadvance`). Currently `RecurTarget` is defined in `Targets.lean` and assumed in `Program`,
   `Traces`, and `ProgramSound`, with no producer theorem on `main`.
2. **Fast `upperRef` evaluator and `MixFit` producer (`SieveUpperRef` + `FirstTerms` → `MixFit`):**
   * `Catalog.grid_bill` (`src/Uniform2752InteriorBandGridBill.lean:88`) and `Encoded.grid_sweep`
     (`src/Uniform2752InteriorBandGridSweep.lean:82`) bound the physical first-date mixing rates by
     `((upperRef q r j.val tr K).getD t 0 : ℚ) / 2^224` (at `tr = false`, via `sieveRef` = `mainH`
     + `extraRef`; at `tr = true`, via the closed cubic formula).
   * Using `bins_eq` (for `mainH`) and `extra0_le..extra20_le` + `c ∈ {8, 15, 16}` (for
     `extraRef`), a fast computable upper bound `upperFast ≥ upperRef` needs to be connected to
     `FirstTerms.first_bound` (`src/Uniform2752InteriorBandMixShape.lean:64`) to discharge
     `MixFit inputs.front inputs.blocks H` (`src/Uniform2752InteriorBandEntryFit.lean:45`).
3. **`EntryFit` producer (`Core.core` / `Core.tail` / `Matrix.build` → `EntryFit`):**
   `PhysicalProgram.physical_program` (`src/Uniform2752InteriorBandPhysicalProgram.lean:60`) and
   `group_advance` (`src/Uniform2752InteriorBandGroupAdvance.lean:31`) assume
   `fit : EntryFit inputs.den inputs.blocks phys` (`src/Uniform2752InteriorBandEntryFit.lean:35`),
   connecting the integer matrix construction in `Uniform2752InteriorBandCore` (`masks`, `core`,
   `tail`) and `Uniform2752InteriorBandMatrix` (`build`), together with slot tariffs from
   `Rates.rates_of_cert`, to the physical step allowances `phys : PhysicalRow` consumed by
   `Fanout.physical_bill`.
4. **Physical interior-schedule `PathsAt` and sweep/fanout instantiation:**
   `joint_of_kernel` (`src/Uniform2752InteriorBandAssembly.lean:51`) requires
   `p : ∀ k q, PathsAt (A k q) k q` with `cover` (`1 ≤ ∑ a, (p k q).mass a w` on
   `w ∈ interiorD ∧ Helpers.A w`) and `cost` (`avg ((p k q).mass a) ≤ (p k q).price a`), together
   with concrete `Encoded.Sweep` and `Fanout.Valid` witnesses feeding `physical_program` and
   `Program.trace_pay` on each band fiber `(p k q).band selected c`.
5. **Per-band certificate shards (`BandProof` + `Certified f` across `cases selected k q`):**
   For each `(k, q)` (`k ∈ Fin 3`, `4 ≤ q ≤ 28`) and band `c ∈ cases selected k q` (`9,704`
   `TickRow`s in `Ticks_q4..q28`, `9,695` nonzero; sanity-checked on one band in
   `src/Uniform2752InteriorBandValueCheck.lean` and on `q = 28` building blocks in `MatrixCheck`,
   `CoreCheck`, `ShapeCheck`, `PriceCheck`, `FirstTermsCheck`, `TransportCheck`, `TransportCheckG`,
   and `RatesCheck`), kernel-evaluated certificate shards must supply
   `Shape.check = true` (`Ends`), `Rates.Cert` (`rates_of_cert`),
   `inputs.roundedValue = some (f k q c (previous k q c))`, and
   `f k q c (previous k q c) ≤ xOf (bandsAt k q) c` (`Certified f`).
