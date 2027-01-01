# `L.3.4.1`: 75-Pair Corrected-Kernel (`bookOf = 8`) Inequalities, Generate-Then-Check Architecture, and Physical `SourceCheck` Coverage (`2752`)

- **Target Leaf**: `L.3.4.1` (`Uniform2752InteriorPairAll75.pairBound_all_75`, owner: `astra-w22`) & `L.3.ASM` (`Uniform2752InteriorParamIntegrated.interior_joint_bound`, owner: `carbon-2`)
- **Addresses**: [JointLedgerDependencyAudit2752](JointLedgerDependencyAudit2752.md) (`#586`, §`L.3.4.1 — bridge SOUND, numerical premise UNCLEAR`)
- **Corrected Kernel Source**: `bramcohen/carbon-2-joint-glue` @ `6d36b31dc26d136689bb018ecdc241c2c947f2d5` (`bookOf b = if b = 0 then 0 else if b = 1 then 1 else if b < 8 then 2 else 8`) + `b85406219b:src/Uniform2752InteriorPairBridge2752.lean`
- **Verification Script**: [JointPairAll75Check2752.py](scripts/JointPairAll75Check2752.py) (`75/75` pairs PASS, `9,704/9,704` cases return `roundedValue = some v` with zero `.getD 0` fallbacks, `max(site) = 3,681 ≤ 65,536`, 75-pair table SHA-256 `3ec4f29ca0ff6a98d766fe8545ed4ad96606db26f150cf398214609ceff45fbc`, 9,704-case TSV SHA-256 `4b256c5af133bd0b61c96dee5ae4ffc5205f4a963a0173f8ae991e57f3260183`)

---

## 1. Executive Summary & Global Budget Totals

On the corrected canonical ledger (`bookOf b = 8` for `8 ≤ b`, giving `Paths.radix 8 = 2025` and `Paths.lookup 8 = last` at blocks `8, 9, 10`), evaluating `fastJointKernel` across all `75` priced pairs (`k ∈ Fin 3`, `q ∈ [4, 28]`, `3,825` `(u, q, j, branch)` groups, `9,704` bands `c ∈ cases selected k q`) establishes:

1. **Zero `.getD 0` fallbacks (`roundedValue = some v` on all `9,704 / 9,704` cases)**:
   - On every single one of the `9,704` cases `c ∈ cases selected k q` with `prev = previous k q c`, `(Dated.inputs k q c (fastJointData k q c prev)).roundedValue` evaluates to **`some v`** (`st.2.isEmpty = true`, matching the analytical proof `Dated.receipt` in `Uniform2752InteriorJointDated.lean:123`!), `Core.masks` returns `some tab`, `Core.core` returns `some rows` (`t.2.2 < 2^431`), `Core.tailExact = true`, and every arrival site satisfies `0 ≤ site ≤ 3,681 ≤ 65,536`.
2. **All `75 / 75` natural-number inequalities hold against the unchanged `cs75` ceiling table**:
   - For every `k : Fin 3` and `q ∈ 4..28`, using the coprime naturals `(a_{k,q}, b_{k,q})` (`0 < b_{k,q}`) already certified on `origin/main` by `theorem weight_<k>_<q> : W <k> <q> = (a_{k,q} : ℚ) / b_{k,q}` in `src/Uniform2752InteriorBandTicks_q4..q28.lean`,
     $$a_{k,q} \cdot \mathrm{pairY}\;\mathrm{fastJointKernel}\;k\;q \;\le\; \mathrm{cs75}\;k\;q \cdot \bigl(b_{k,q} \cdot ((16 \cdot 2^k)^q \cdot 2^{200})\bigr).$$
   - Summing the exact per-pair ceilings across all `75` pairs gives:
     - $\sum_{k,q} \lceil W(k,q) \cdot \mathrm{pairY}(\mathrm{fastJointKernel}, k, q) / ((16 \cdot 2^k)^q \cdot 2^{200}) \rceil = 2{,}209{,}045{,}034 \le 2{,}220{,}768{,}243 = \mathrm{tickSum}\;\mathrm{cs75}$ (**`+11,723,209` ticks** of extra headroom below `cs75`),
     - $\lceil 257 \cdot \mathrm{exactSum}\;\mathrm{fastJointKernel} \rceil = 567{,}724{,}565{,}387 \le 570{,}737{,}438{,}451 = 257 \cdot \mathrm{tickSum}\;\mathrm{cs75} \le 572{,}283{,}269{,}120$ (**`+4,558,703,733`** below the `unroundedJoint` / `integrated` cap `572,283,269,120`).

---

## 2. Generate-Then-Check Lean Architecture for `L.3.4.1` (`astra-w22`)

### 2.1 Target Binders & Exact Consumer Interface (`Uniform2752InteriorPairBridge2752`)

In `src/Uniform2752InteriorPairAll75.lean`, export **both** `PairBound` forms so downstream `L.3.ASM` can wire either `Dated.kernel (supplyOf jointLedgers)` or `fastJointKernel` directly:

```lean
/-- Primary L.3.4.1 target on the canonical Dated kernel (consumes pairBound_of_nat). -/
theorem pairBound_all_75 :
    PairBound (Dated.kernel (supplyOf jointLedgers)) cs75 := by
  intro k q lo hi
  obtain ⟨k_val, hk⟩ := k
  interval_cases k_val <;> interval_cases q
  -- 75 branches:
  -- exact pairBound_of_nat ⟨k_val, hk⟩ q a_kq b_kq (by decide) weight_<k>_<q> pair_nat_<k>_<q>

/-- Equivalent L.3.4.1 target on fastJointKernel via fastJointKernel_eq. -/
theorem fast_pairBound_all_75 :
    PairBound fastJointKernel cs75 := by
  rw [fastJointKernel_eq]
  exact pairBound_all_75

/-- Direct price premise for Uniform2752InteriorParamIntegrated.integrated. -/
theorem exactSum_fastJointKernel_price :
    257 * exactSum (Dated.kernel (supplyOf jointLedgers)) ≤ 572283269120 :=
  exactSum_le_of_pairBound pairBound_all_75
```

Note on `.getD 0` safety in `fastJointKernel`:
- Even though `fastJointKernel k q c prev` is defined with `.getD 0`, `Dated.receipt (supplyOf jointLedgers) k q c hc` (`Uniform2752InteriorJointDated.lean:123`) **already proves analytically in Lean** (via `Dated.through c a 11 (by omega) true` and `sourceRecur`) that for **every** `c ∈ cases selected k q`, `(Dated.inputs k q c (supplyOf jointLedgers k q c (previous k q c))).roundedValue = some (Dated.kernel (supplyOf jointLedgers) k q c (previous k q c))`, and `fastJointData_eq` transfers this identity to `fastJointData`. Thus `.getD 0` is **provably never reached** on any `c ∈ cases selected k q`! Still, generated per-case certificates should certify `(Dated.inputs k q c (fastJointData ...)).roundedValue = some y_c` directly so any evaluation mismatch fails loudly rather than returning `0`.

### 2.2 Critical Kernel-Reduction Bottleneck & Fast Generate-Then-Check Design

1. **Why naive `decide +kernel` on raw `bookProfiles` must NOT be run directly**:
   - In `Uniform2752InteriorJointLedgerBuild.lean:85`, `bookProfiles book` calls `Exact.rankToken book a` over `(List.finRange (Paths.radix book)).flatMap fun y => (List.finRange 16).map (rankAtom book a y r)`, which at `book = 8` (`radix 8 = 2025`) does **`2025 × 2025 × 16 × 5 = 328,050,000`** list operations!
   - **Fix (1-time shared precomputed `fastBookProfiles` table, `~120` LOC)**:
     Group the `radix book` 16-bit words `(word (lookup book) i)` into a multiplicities histogram `wordHist book : List (Fin 65536 × Nat)` (`255 → ≤255`, `1445 → 375` distinct words, `2025 → 315` distinct words!), compute `fastBookProfiles (book : Nat) : Profiles` in `315 × 315 = 99,225` integer steps (or emit the 4 constant `Profiles` literals `prof0, prof1, prof2, prof8` and prove `bookProfiles 0 = prof0`, `bookProfiles 1 = prof1`, `bookProfiles 2 = prof2`, `bookProfiles 8 = prof8` **once** via the histogram equivalence lemma `bookProfiles_eq_of_hist` + `decide +kernel`), and rewrite `buildMatIn` to `fastBuildMatIn`!
2. **Two Generate-Then-Check Caching Layers Shared Across the 75 Shards**:
   - **Layer A — Shared `MaskTab` dictionary (`4 × 48 = 192` `(book, sup, d)` tables)**: `Core.masks coreK prof_b (buildMaskIn b sup d)` depends **only** on `(bookOf b ∈ {0, 1, 2, 8}, sup ∈ 0..15, d ∈ 0..4)` (`192` valid triples total across all `9,704` bands!). Precomputing those `192` `MaskTab` values once and proving lookup agreement by `decide +kernel` eliminates `100%` of `Core.masks` work from all `9,704` bands.
   - **Layer B — Shared `sieveRef` table (`25` loads × `≤ 61` rates `r ∈ 0..2q+4` = `925` `(q, r)` evaluations)**: `upperRef q r first triple (Wave.Books.capsOf q)` calls `sieveRef q r (Wave.Books.capsOf q)` only when `triple = false`, and across all `9,704` bands `r = F.rate c cap` satisfies `0 ≤ r ≤ 2*q + 4 ≤ 60`! Emitting the `25` per-load lookup tables `sieveTab_q4 .. sieveTab_q28` (`r ∈ 0..2*q+4`, `3 × 7` naturals per `(q, r)`), certified once per load `q` against `sieveRef q r (Wave.Books.capsOf q)` by `decide +kernel`, eliminates `100%` of `HRef` / `partialRef` / `extraRef` sieve reduction from the band evaluator!
   - **Layer C — Per-load / per-pair shards (`25` files `Uniform2752InteriorPairAll75_q4..q28.lean`, `3` pairs per file)**:
     With `prof0..prof8`, the `192` `MaskTab`s, and `sieveTab_q` pre-certified, each of the `9,704` band evaluations does only `44`-slot `bandRates` integer arithmetic + `11`-block `Core.core`/`Core.tail`/`Matrix.matrix`/`Value.value` list folds:
     - **Estimated Lean footprint**: `28`–`32` modules (`1` fast-evaluator equivalence + `4` `prof`/`MaskTab` modules + `25` per-load `sieveTab` & 3-pair check modules + `1` top-level `Uniform2752InteriorPairAll75.lean`), **`3,500`–`5,500` total LOC** (`0.35`–`0.65` MB total source, estimated), **`4`–`12` minutes total 1-CPU build/replay time** across all `25` load shards (`10`–`30` s per shard, estimated from `Uniform2752InteriorBandRatesCheck` & `BandValueCheck` kernel timings).

---

## 3. Exact Independent Physical Coverage Input (`SourceCheck`)

As `JointLedgerDependencyAudit2752.md` (`#586`) emphasizes, `PairBound` and `fastJointKernel_eq` compare two expressions over the **same** `jointLedgers` operators and therefore cannot by themselves validate `jointLedgers` (or `bookOf`) against physical draws. The independent physical coverage obligation required by `Uniform2752InteriorParamIntegrated.integrated` (`Uniform2752InteriorParamIntegrated.lean:24`) is:

```lean
have data :
  ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
    ∃ (place : Bucket q → Ticket → Placement q) (menu : Finset Arc → ℕ),
      ∀ c ∈ cases selected k q,
        Nonempty (SourceCheck (physicalSource k q lo hi place menu) c
          (Dated.kernel (supplyOf jointLedgers)))
```

Equivalently, via `Uniform2752InteriorJointLedger.fixedOfLedgers` → `Uniform2752InteriorJointFixed.liveOfFixed` (or `FixedCase.source` on `varyingSource k q lo hi (traceMenu k q lo hi c pick)` where `varyingSource` is definitionally `physicalSource` with trace-selected placement & menu), **every `SourceCheck` field on live cases decomposes into two independent checklist leaves**:

1. **`LedgerTests jointLedgers` (`L.3.2`, `Uniform2752InteriorHistoryCertificate.source_check_dates_and_ledgers`, owner: `carbon-2`)**:
   For each `(k, q, lo, hi)`, `c ∈ cases selected k q` with `∃ a r, caseMass k q lo hi c a r ≠ 0`, and `l := jointLedgers k q c (previous k q c)`, supplies `LedgerProof l k q lo hi c hc`:
   - `needs := canonicalNeeds k c (previous k q c) (bandRates k q c)` and `live := canonicalNeeds_populated ...`,
   - **`paid : Dated.RawPaid c (l.data q c) needs`** (`M13` core + tail envelope fits `EntryFit`, requiring `bookOf_radix_eq` / `bookOf_lookup_eq` at blocks `0..10`, `exactTail` / `tailDivides` from `#588`, and `Core.core = some _` via `#589` + `site ≤ 65536`),
   - **`rows : ∀ t, fixedLive ... → ∀ i : Fin 11, Dispatch ...`** (`M14` first-date `FirstWitness` via `L.3.3.4` `firstNontriple` + triple row, and `M15` non-first-date `PhysicalDate` via `observed` / `physicalRank` at actual block `b.val`, which matches `bookOf b.val` **only** because `bookOf b = 8` for `b ≥ 8`!),
   - **`nn`, `dark`, `product`** (`M16` trace floor-price factorization feeding `Quoted` via `quoteFloor`).
2. **`Quoted` / `SourceCheck.slices` (`L.3.1`, `Uniform2752InteriorQuotedAssembly.QuotedSpec.toSlices`, owner: `neon-2`)**:
   Discharges the fiberwise `TokenSlice` / `Quoted` slice payment across live supported `11`-block traces (`sourceSlices`).
3. **`Ends`, `MixFit`, `RecurTarget`, and `eval` (already proved unconditionally in `Uniform2752InteriorJointDated` + `Uniform2752InteriorJointEnds` + `Uniform2752InteriorJointWindow`)**:
   - `Dated.fillRows` → `Dated.ends` & `Dated.mixPaid`,
   - `Dated.entryPaid` (from `paid`),
   - `Dated.receipt (supplyOf jointLedgers) k q c hc` → `RecurTarget` **and** `(Dated.inputs ...).roundedValue = some (Dated.kernel (supplyOf jointLedgers) k q c (previous k q c))`.

Combining `data` (`L.3.1` + `L.3.2` + `L.3.3.4`) with `exactSum_fastJointKernel_price` (`L.3.4.0` + `L.3.4.1`) in `Uniform2752InteriorParamIntegrated.integrated` yields `Ordinary2754.Triple.Repair.Lag.Physical.totalCost Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271 / 2` (`L.3.ASM`).

---

## 4. Complete 75-Pair Corrected-Kernel (`bookOf = 8`) Table

All 75 rows below are measured by exact arbitrary-precision integer arithmetic in [JointPairAll75Check2752.py](scripts/JointPairAll75Check2752.py) (`pairs_book8_sha256 = 3ec4f29ca0ff6a98d766fe8545ed4ad96606db26f150cf398214609ceff45fbc`):

| `k` | `q` | Cases | Lean `W k q = a / b` Theorem | `pairY fastJointKernel k q` (hex) | Exact Pair Ceiling | `cs75 k q` | Slack (`cs75 - ceil`) | `roundedValue = some` |
|---:|---:|---:|---|---:|---:|---:|---:|---:|
| `0` | `4` | `50` | `weight_0_4` | `0xa3b266d64a34ba824add7` | `2,628` | `2,967` | `+339` | `50/50` |
| `0` | `5` | `50` | `weight_0_5` | `0x5a473b3827b8cd7c8ca82b7` | `46,339` | `51,058` | `+4,719` | `50/50` |
| `0` | `6` | `50` | `weight_0_6` | `0x2522851899f87fa837bbd5a3e` | `507,923` | `551,535` | `+43,612` | `50/50` |
| `0` | `7` | `53` | `weight_0_7` | `0x95136b794d7ecec4ef429f61bb` | `2,910,818` | `3,212,286` | `+301,468` | `53/53` |
| `0` | `8` | `78` | `weight_0_8` | `0x93a466973e640a92ac5539f1b58` | `3,600,958` | `3,897,056` | `+296,098` | `78/78` |
| `0` | `9` | `98` | `weight_0_9` | `0xb1f31bcdd0b6022dc92c2c4f8af7` | `4,818,946` | `5,064,699` | `+245,753` | `98/98` |
| `0` | `10` | `114` | `weight_0_10` | `0xfe458dffcb0de73cc7f6b54692efd` | `6,880,862` | `7,022,851` | `+141,989` | `114/114` |
| `0` | `11` | `127` | `weight_0_11` | `0x1d698275cd99ac2a7d1c916e4820ee1` | `11,569,033` | `11,768,961` | `+199,928` | `127/127` |
| `0` | `12` | `146` | `weight_0_12` | `0x384e9c5a22442bbf47cee4f01b502398` | `18,443,793` | `18,612,618` | `+168,825` | `146/146` |
| `0` | `13` | `168` | `weight_0_13` | `0x70608b4a975ddb62544583776488a8e25` | `28,295,673` | `28,594,227` | `+298,554` | `168/168` |
| `0` | `14` | `184` | `weight_0_14` | `0xee5afc96cb403d567d31c8fe4f2ab2a038` | `42,838,800` | `43,254,278` | `+415,478` | `184/184` |
| `0` | `15` | `200` | `weight_0_15` | `0x1f3c771c9d1e9c436ec482e70fa6cff6b442` | `59,840,785` | `60,186,537` | `+345,752` | `200/200` |
| `0` | `16` | `212` | `weight_0_16` | `0x465c075c93c6fb1dccbba2789fada4970555d` | `84,186,038` | `84,648,084` | `+462,046` | `212/212` |
| `0` | `17` | `217` | `weight_0_17` | `0x9619cf64f879001c4bcce123f532ade2d41506` | `105,572,242` | `105,792,250` | `+220,008` | `217/217` |
| `0` | `18` | `226` | `weight_0_18` | `0x140dab4df6c6d2349c360e8cee03b387d450b2a9` | `125,285,341` | `125,578,544` | `+293,203` | `226/226` |
| `0` | `19` | `234` | `weight_0_19` | `0x2c62048daad7d95f7fed10baae6a6cf3d2088054b` | `145,838,585` | `145,946,976` | `+108,391` | `234/234` |
| `0` | `20` | `240` | `weight_0_20` | `0x61bf4a946c220e880739c37652c8ed077b08eb47c8` | `160,483,212` | `160,592,153` | `+108,941` | `240/240` |
| `0` | `21` | `241` | `weight_0_21` | `0xd896a53a31f4971e4ad3b3ed1caf9ad188e070a1e8a` | `169,215,192` | `169,350,537` | `+135,345` | `241/241` |
| `0` | `22` | `236` | `weight_0_22` | `0x1d08765cf34aef897b0495abbaeaf07a6b07a0435b6d8` | `164,851,268` | `164,986,658` | `+135,390` | `236/236` |
| `0` | `23` | `224` | `weight_0_23` | `0x3059282ac2d0a1af978f92aa8d3ac7fb853485ef2d5d1d` | `119,275,386` | `119,561,937` | `+286,551` | `224/224` |
| `0` | `24` | `220` | `weight_0_24` | `0x6a91717b64f47afb2de2efed860acf5f8620ce189fe6f37` | `109,467,255` | `109,612,373` | `+145,118` | `220/220` |
| `0` | `25` | `212` | `weight_0_25` | `0xd420c257bd497f3ca857214acc81280415d5fc019fa20b0f` | `87,098,959` | `87,253,211` | `+154,252` | `212/212` |
| `0` | `26` | `207` | `weight_0_26` | `0x1ae4ab92d85227dcb8109e60d2bac5129e79e1545636f4a791` | `67,905,202` | `68,062,300` | `+157,098` | `207/207` |
| `0` | `27` | `201` | `weight_0_27` | `0x3f69482a143cec1557a812e2b525718a510303f324dc4a9a1df` | `59,259,866` | `59,420,111` | `+160,245` | `201/201` |
| `0` | `28` | `199` | `weight_0_28` | `0x93d96a5fe8857759fd62ab87cba977310633974fa26ef54fad89` | `49,312,120` | `49,507,255` | `+195,135` | `199/199` |
| `1` | `4` | `51` | `weight_1_4` | `0x1f2c84833e7e786708ce58` | `105` | `125` | `+20` | `51/51` |
| `1` | `5` | `51` | `weight_1_5` | `0x23a8ba049b069bc707717d69` | `2,106` | `2,402` | `+296` | `51/51` |
| `1` | `6` | `51` | `weight_1_6` | `0x1e0556f0dd85d3bc5d9fb510be` | `25,996` | `28,989` | `+2,993` | `51/51` |
| `1` | `7` | `51` | `weight_1_7` | `0x148afe5511c11faabbb3c1044b25` | `223,604` | `246,342` | `+22,738` | `51/51` |
| `1` | `8` | `51` | `weight_1_8` | `0xbe38d1c04d810d76dd8d6fa7d2372` | `1,423,325` | `1,444,635` | `+21,310` | `51/51` |
| `1` | `9` | `64` | `weight_1_9` | `0x280632b25b24b8ee36cddea76d77f1b` | `2,927,932` | `3,047,211` | `+119,279` | `64/64` |
| `1` | `10` | `86` | `weight_1_10` | `0x3e3597f15b75d8fdf996d3adb03bd8c3` | `2,502,714` | `2,919,533` | `+416,819` | `86/86` |
| `1` | `11` | `99` | `weight_1_11` | `0x851dccca136f813e159700f273424366b` | `2,677,392` | `2,816,488` | `+139,096` | `99/99` |
| `1` | `12` | `102` | `weight_1_12` | `0x215fce7b129230c0a6e8ced4181e6ee95bd` | `4,922,166` | `5,031,196` | `+109,030` | `102/102` |
| `1` | `13` | `110` | `weight_1_13` | `0x7b664a81367bbf2281928e1d05286903128c` | `7,699,117` | `7,917,636` | `+218,519` | `110/110` |
| `1` | `14` | `124` | `weight_1_14` | `0x1a508239da1fa6201bcafd321c16b12b0713c9` | `10,319,054` | `10,388,030` | `+68,976` | `124/124` |
| `1` | `15` | `134` | `weight_1_15` | `0x641de946aff29a91454c9c8eca4046048c56853` | `14,394,170` | `14,482,458` | `+88,288` | `134/134` |
| `1` | `16` | `143` | `weight_1_16` | `0x195d6720bdb6db15575a37f275e23945cf7a705ac` | `20,055,691` | `20,427,540` | `+371,849` | `143/143` |
| `1` | `17` | `160` | `weight_1_17` | `0x6046bfcad1b5c81dc6764c9ba9073e24ed1dea8cd7` | `24,626,449` | `24,797,455` | `+171,006` | `160/160` |
| `1` | `18` | `171` | `weight_1_18` | `0x18f74f696a4bc869fb8692bcb177ebdddcb88267cbe8` | `31,218,016` | `31,502,097` | `+284,081` | `171/171` |
| `1` | `19` | `186` | `weight_1_19` | `0x6a931c9d81bd05d68b57552fb05779c65c10611143b46` | `38,572,828` | `38,805,614` | `+232,786` | `186/186` |
| `1` | `20` | `198` | `weight_1_20` | `0x1cae43050c94efaa216f9c082e4a688927d07e59e768c06` | `45,670,231` | `45,735,612` | `+65,381` | `198/198` |
| `1` | `21` | `203` | `weight_1_21` | `0x7f7c6d5df940f3cfa44452672a5c01d27b433b9d1dc75272` | `53,163,362` | `53,248,078` | `+84,716` | `203/203` |
| `1` | `22` | `205` | `weight_1_22` | `0x22614d9ae8abdfaa93bfd039dd18522c2d5bbadcdd98166dbe` | `57,342,931` | `57,546,385` | `+203,454` | `205/205` |
| `1` | `23` | `194` | `weight_1_23` | `0x7494ef0d237f708e3cced58fd10397d590e281f759bcd26ae51` | `46,494,488` | `46,661,788` | `+167,300` | `194/194` |
| `1` | `24` | `195` | `weight_1_24` | `0x2068c5ab4d05dcc189eb9e49c8cf433afc05ebd2f0fa1d49100cd` | `47,388,672` | `47,611,078` | `+222,406` | `195/195` |
| `1` | `25` | `191` | `weight_1_25` | `0x82b743239c2318eec9f4d93b7a21482f77dfb5e0ef5022d99db2d7` | `42,045,490` | `42,314,120` | `+268,630` | `191/191` |
| `1` | `26` | `191` | `weight_1_26` | `0x212f71bef16ae0ceab4e77c9127482150235bdc63a466c482c0c56b4` | `36,125,150` | `36,457,016` | `+331,866` | `191/191` |
| `1` | `27` | `190` | `weight_1_27` | `0x9d4ad6294456ed0b1c7f6cf5c480c49508970f62c801691da1b7ea317` | `34,876,515` | `35,299,189` | `+422,674` | `190/190` |
| `1` | `28` | `193` | `weight_1_28` | `0x2cde982891a0400c57312936f75d0e4f9591eb2e839d2fbe21739dae33a` | `31,265,443` | `31,753,215` | `+487,772` | `193/193` |
| `2` | `4` | `52` | `weight_2_4` | `0xa117ff7cfcf848b2ce391d` | `1` | `2` | `+1` | `52/52` |
| `2` | `5` | `52` | `weight_2_5` | `0x16310fd9fa847a4407d924147` | `19` | `22` | `+3` | `52/52` |
| `2` | `6` | `52` | `weight_2_6` | `0x248fcaa14388e4abed3a7bd5df2` | `230` | `258` | `+28` | `52/52` |
| `2` | `7` | `52` | `weight_2_7` | `0x313ae3b01d66adb03a5be5285f2ba` | `1,964` | `2,170` | `+206` | `52/52` |
| `2` | `8` | `52` | `weight_2_8` | `0x386ef85b98493b770981678f19e4d21` | `12,498` | `12,729` | `+231` | `52/52` |
| `2` | `9` | `52` | `weight_2_9` | `0x39c473e2cd147a65d4553dc1c05867275` | `63,149` | `64,359` | `+1,210` | `52/52` |
| `2` | `10` | `52` | `weight_2_10` | `0x34ba4aa845467532c2930806bd11ba00573` | `256,061` | `269,060` | `+12,999` | `52/52` |
| `2` | `11` | `52` | `weight_2_11` | `0x2d3da98c9bdebab5450bff2c93459eb7c49fb` | `887,292` | `965,926` | `+78,634` | `52/52` |
| `2` | `12` | `54` | `weight_2_12` | `0x211216695789d6d03941b3edc378412f1f2b933` | `2,401,200` | `2,612,666` | `+211,466` | `54/54` |
| `2` | `13` | `66` | `weight_2_13` | `0xd0e2aceae656eab4e78a902c73da476d67d5be90` | `3,239,386` | `3,603,951` | `+364,565` | `66/66` |
| `2` | `14` | `88` | `weight_2_14` | `0x224a473c9afe7641147bd8c15ec2ffccdcb7256846` | `1,687,439` | `1,872,417` | `+184,978` | `88/88` |
| `2` | `15` | `99` | `weight_2_15` | `0x517bd6af7fb4b785c6624ea813caaa6d8c867a50e9a` | `742,251` | `798,011` | `+55,760` | `99/99` |
| `2` | `16` | `102` | `weight_2_16` | `0x122c8cb4e10ce059a82639770731d862a9e3e58605f46` | `459,667` | `521,547` | `+61,880` | `102/102` |
| `2` | `17` | `102` | `weight_2_17` | `0xa4b4e35979377025eb2e563f54bae0fa2e1110d1a2803e` | `680,404` | `790,235` | `+109,831` | `102/102` |
| `2` | `18` | `103` | `weight_2_18` | `0x4f11f468d3581f3ac86b123fb69263542c393a5bfa650354` | `806,172` | `826,465` | `+20,293` | `103/103` |
| `2` | `19` | `103` | `weight_2_19` | `0x312d04c519f85a879083c995a628966298acb5660c4632c4ea` | `1,172,319` | `1,218,044` | `+45,725` | `103/103` |
| `2` | `20` | `104` | `weight_2_20` | `0x1c3213cb63f09ac59fd9a8fb131148ecf765bb7989eaa380f473` | `1,493,061` | `1,532,298` | `+39,237` | `104/104` |
| `2` | `21` | `106` | `weight_2_21` | `0xf8eff46528f5b2a14ef70e3e4be1bd06c1fcc037684986914fdaa` | `1,742,926` | `1,807,124` | `+64,198` | `106/106` |
| `2` | `22` | `109` | `weight_2_22` | `0x8274fbf7c7c14c387bc67f2c958fd117c82bdb05f21dc20f61d8314` | `1,844,446` | `2,052,805` | `+208,359` | `109/109` |
| `2` | `23` | `107` | `weight_2_23` | `0x39e70f31df12ec1bb132d8ce3997b0de6539d083c1ac3295ee13a09d0` | `1,581,251` | `1,765,689` | `+184,438` | `107/107` |
| `2` | `24` | `108` | `weight_2_24` | `0x22cf1d2e12c9fa2d8a6e4f2b2d321040c25bffffb7d907bad29a5a3dfaa` | `1,759,608` | `2,010,571` | `+250,963` | `108/108` |
| `2` | `25` | `112` | `weight_2_25` | `0xef4cfaccd13ce2abb09be218cce5c3877efdd21f431d2bf511d0c6588601` | `1,343,508` | `1,501,595` | `+158,087` | `112/112` |
| `2` | `26` | `113` | `weight_2_26` | `0x801370303b0ebfdc47c05db082a39121e7e2b93c1f18c0401e28b394c1847e` | `1,228,635` | `1,276,600` | `+47,965` | `113/113` |
| `2` | `27` | `114` | `weight_2_27` | `0x50344b6c4cf63c01dbcfbac86cc7a8cfbd43e0586f54721e9a8c8cc4e20802d2` | `1,265,964` | `1,307,753` | `+41,789` | `114/114` |
| `2` | `28` | `117` | `weight_2_28` | `0x242741021eed3bcaf7d490404f8b831160b5076cd46f09c4bcc3a81d2f9115e031` | `905,412` | `940,252` | `+34,840` | `117/117` |

---

## 5. Exact `(a, b, pairY)` Natural Inputs for `pairBound_of_nat` (All 75 Pairs)

For direct code generation in `Uniform2752InteriorPairAll75.lean`, here are the exact coprime `(a, b)` hex literals (matching `weight_<k>_<q>` in `src/Uniform2752InteriorBandTicks_q4..q28.lean`) and decimal `pairY fastJointKernel k q` values:

| `k` | `q` | `a` (`W k q` numerator, hex) | `b` (`W k q` denominator, hex) | `pairY fastJointKernel k q` (decimal) |
|---:|---:|---|---|---|
| `0` | `4` | `0x92b7f2f00d4d393e17bc4f2b1d148759cab1ae14488334c62a2e16b4612c8df32a1595850d` | `0x923f47dfc80000000000000000000000000000` | `12368586677515194921692631` |
| `0` | `5` | `0x24a748aa9256b842d0e521696b14f05264de6708b34a661ca8f0e2d6c30ad1630e96728661d` | `0x1247e8fbf900000000000000000000000000000` | `1746235267038507236965647031` |
| `0` | `6` | `0x1e85d22fa01b2ce30821627499262e56f17d19d40f274cedc398229fe7910b422349203e3c9` | `0x923f47dfc80000000000000000000000000000` | `183882837917048038545489222206` |
| `0` | `7` | `0x572543ea4c9bcef5e8e46eebd29e7cadd4427c80a6424197f29befa34b5889f01223201c0d5` | `0x1247e8fbf900000000000000000000000000000` | `11811006357710571801194094617019` |
| `0` | `8` | `0x6cdaac7a9368244dfd2160880abf75a426fafa95ea119e34f51472c84fefb3c9d87c352713f` | `0x1247e8fbf900000000000000000000000000000` | `187158711293910475056103777311576` |
| `0` | `9` | `0x78dcdde414e57ca79b1dde88b1c93a7e213ffc3bdd10f7e823013ba2a5afd9673a89f3c26a9` | `0x1247e8fbf900000000000000000000000000000` | `3609247548247979789250785971243767` |
| `0` | `10` | `0x3c63642e225ccd4b2ed0a584e61629abd53f62e88c6d41137f869dd516e1f8eeb2638bf6a9f` | `0x923f47dfc80000000000000000000000000000` | `82515883666597987271516257394437885` |
| `0` | `11` | `0xdb70ea71d404cc2bcf7c5b09758a4219370b1ea71790552a80da014c2c00805f3e71e600ff` | `0x248fd1f7f20000000000000000000000000000` | `2443465568405150737242440058376687329` |
| `0` | `12` | `0x2daf64d05743003d364b5bf3e9573779eef93b2522df72b69d51025c970a8709f4dcda930f1` | `0x923f47dfc80000000000000000000000000000` | `74844938115958705261935826615122535320` |
| `0` | `13` | `0x231e34ff86e1e915ca3bdedc9277f1a5c36039eaf8e894639342d6af39e27c849d54fd10d35` | `0x923f47dfc80000000000000000000000000000` | `2389997139055912919226809068433636494885` |
| `0` | `14` | `0x19111d8d8a3825664bf200fc6937f6606ffe1c37069404718dc4cd109c804d970cc4b588465` | `0x923f47dfc80000000000000000000000000000` | `81108145364076986241089623522338541838392` |
| `0` | `15` | `0x8598d7168e2b815bbd0255ea8a8d1a218fca30c973fff22a1b79edf4604521196a577f0587` | `0x491fa3efe40000000000000000000000000000` | `2721056132602397911648580051096151463998530` |
| `0` | `16` | `0xa6e159fc7ed3b6a103a00b85972f35a44eb7e47e660aeab03f6612cfebd0c8a4501f89d9a7` | `0x923f47dfc80000000000000000000000000000` | `98066812452232067011125014544741563232179549` |
| `0` | `17` | `0xc4317f85c2b8d84456bd345c2f600ee850b50eb3622882bf838aa9869b74fda6425b7b7f21` | `0x1247e8fbf900000000000000000000000000000` | `3347360159590783491385943878645836641264211206` |
| `0` | `18` | `0x3675d5d47d5834c676436b6a58076bcb2c123940806488ea076fc05027eefb6a1765a0c5bb` | `0x923f47dfc80000000000000000000000000000` | `114484647834716697715246531696698604223571473065` |
| `0` | `19` | `0x1ca4b5e5c1e9b31fbf836dbc2ec30e97fbb85cf8ab92598fb9ba15fa7abe6b494d1e1c8b69` | `0x923f47dfc80000000000000000000000000000` | `4054103417628030639753761185835348132974417151307` |
| `0` | `20` | `0x727e775fdaf1a5f596cff907d432119d4d6b570d32942c08be02a91b95bed0e7f5b187885` | `0x491fa3efe40000000000000000000000000000` | `142857739242883710411969177458026181784888180164552` |
| `0` | `21` | `0xd9eeaceb4e59c844d16ab32879863c546441436b1719a1be080bf9724026034e95aff3eb` | `0x1247e8fbf90000000000000000000000000000` | `5064710191545086401869878212446135803279781818670730` |
| `0` | `22` | `0x62fdc7f0e392ce6fba55118bc9abb7064f872bb24fb5ed1b2537a5fd17fbd28d30191c06b` | `0x1247e8fbf900000000000000000000000000000` | `173800894438665131869946006710026690436595639559501528` |
| `0` | `23` | `0x560505dcf63657c0d48d47d01e0201edb9563f6ae5ba5024457e9963a2881943884527e7` | `0x248fd1f7f20000000000000000000000000000` | `4630844180090238420733051386385205379328737862642130205` |
| `0` | `24` | `0x11e886ac4ae5c5c6404f25dee659e977dc12465ad3b452337e02efa3b150153dcdc8e8ca9` | `0x1247e8fbf900000000000000000000000000000` | `163315196050503868356055162176177971713365184312810303287` |
| `0` | `25` | `0x39444abedff2274fb3663c43d291be9b1005e81e49a4f8cdecf509b7d9e5e21dc1c6bd5d` | `0x923f47dfc80000000000000000000000000000` | `5201362577947423929005529824413540491990457528522631154447` |
| `0` | `26` | `0x2c055044ec813a2815853f625f361753ff1d124c8c110ce1d8ab751cde7d464e817c25fb` | `0x1247e8fbf900000000000000000000000000000` | `168811622340464043345105228935856378039351327307910884927377` |
| `0` | `27` | `0x82575cd2661ff35e1eee76b56cb9587c66076e12bb97d361ba4d1ad29ed3620f6b722d9` | `0x923f47dfc80000000000000000000000000000` | `6368622620985486712213565865117195048923472791916701446414815` |
| `0` | `28` | `0x2e84a2fb5638fc2e4b4364b0b844751e43b87393ddf3546ce5dedf12073923f4d43b9b7` | `0x923f47dfc80000000000000000000000000000` | `237584631881276629008002697066205374911451650550287275800898953` |
| `1` | `4` | `0xf558c44b2d74fcff47fa2627e526af2cdca6f85c4098cba4b6c54e267709871ab96cf36bd` | `0x491fa3efe40000000000000000000000000000` | `37686928960652821580533336` |
| `1` | `5` | `0x21bb4e3ad86bd62ca0c565826bd9c379694644aa924198b746c48eb2ab9ce822e8c602e489` | `0x491fa3efe40000000000000000000000000000` | `11035953326565912360430697833` |
| `1` | `6` | `0x3dd5be789d25d8c6b0a218e89339a578ee7e08d7adb06c8cb480908c74b791c5a773264d0b` | `0x491fa3efe40000000000000000000000000000` | `2378497405551853298601057128638` |
| `1` | `7` | `0x6128b85d2583ca64c359061b03de17bf526d0f13430140260d905befcd0fd3be22affcd805` | `0x491fa3efe40000000000000000000000000000` | `416660390535033909615341875776293` |
| `1` | `8` | `0x85946d41973b7ae699db26d5ea9bf9c95ad2a2fdf29e775a2fbfb19c7a5faf64e90b7eabcb` | `0x491fa3efe40000000000000000000000000000` | `61730552266262864479299547525096306` |
| `1` | `9` | `0xa33f4721890e4de6c923af304aee74fe5f64c449a8969b17cf53694cceb08a3af40054cd77` | `0x491fa3efe40000000000000000000000000000` | `3325081366490530283590767320210308891` |
| `1` | `10` | `0xb38d9da35f532f6031f29888be7b978a7005e1f2abafc1d4b9e322f81a472d1fa31dfb2119` | `0x491fa3efe40000000000000000000000000000` | `82690409238310052255096188386034833603` |
| `1` | `11` | `0xb388d3cb922214eb6ef5d67bd47911c83812ee181722c938045af167c7043451639cc1a98f` | `0x491fa3efe40000000000000000000000000000` | `2831072858719268963243349098911313966699` |
| `1` | `12` | `0x524796c46d5b470160c9cdf65cdcdcf190e3b2ad0b1701681eb7fe2c1fbc9815f3dcfcd475` | `0x248fd1f7f20000000000000000000000000000` | `181706670037618022412279662539494870914493` |
| `1` | `13` | `0x8b3b0b4f16b3c7a03506d08076a2ad2f0e6e1e93be578974e52c4e07359a8e9d7354d737ad` | `0x491fa3efe40000000000000000000000000000` | `10749619004815483231514050012420465519432332` |
| `1` | `14` | `0x6d62de737a0ecaea9322350a24e914b4be46cc1c5982dfdcb2a6364a71664de207614d5c59` | `0x491fa3efe40000000000000000000000000000` | `586832671642595134822516474027073126019830729` |
| `1` | `15` | `0x5035b127a67219bf6bb33c901c33cb610fefd20b6dafa549d2fc0e85f1602623dd2dbdfa9b` | `0x491fa3efe40000000000000000000000000000` | `35722882494337730950019709109218909690146416723` |
| `1` | `16` | `0x1b91db54b0e85a2770cd21af6ccd1a205f8919b7f7dda26c2eab68607a9543d685bf2fd8cb` | `0x248fd1f7f20000000000000000000000000000` | `2316923556491513305656930661400214474697910715820` |
| `1` | `17` | `0x11d675db2d95edf907d01af44d4f3b50a716b60072f34ccc9e5256e8acce168e04ae9c0475` | `0x248fd1f7f20000000000000000000000000000` | `140708063648099670495838502083122209060596591791319` |
| `1` | `18` | `0x57330524d7978db681240f054e50e4c730ea9405f1a47c3d8bb25ace21c4442b9fbbd3327` | `0x1247e8fbf90000000000000000000000000000` | `9340910325290631361455124501360937374676701447441384` |
| `1` | `19` | `0x64f582c3368c28a80be188d2fb8d10e78cdea94f17417e14b603db6aaee5ec22ac0c40859` | `0x248fd1f7f20000000000000000000000000000` | `637989000568950553069255280433610500812048177485331270` |
| `1` | `20` | `0x3785d2a702e8b3a704c43b8ab701cc6ff81f211edd349a6aaf472a00d8bd2269069d7286b` | `0x248fd1f7f20000000000000000000000000000` | `43953060398140982090537926249672169293145190189556468742` |
| `1` | `21` | `0x3a2967f47f614ef046720b8200b4e75c0028d7591ea290e7991dcb451a4cb983b88a12bcd` | `0x491fa3efe40000000000000000000000000000` | `3125948698565524340695560807809717303163425689405185544818` |
| `1` | `22` | `0x1d141202103b79c009b2a15e491c4afa96aab5569664e1b879d78ebfc22fa47670d463861` | `0x491fa3efe40000000000000000000000000000` | `215807325175651577910361197748371931664221952382003695742398` |
| `1` | `23` | `0x6f3f3d6aedd098bfd637c0bb3762a3f07ae28a14f4be5b961863390929acf6414399028d` | `0x248fd1f7f20000000000000000000000000000` | `11708730357016394174114971484767665781942939354259292294655569` |
| `1` | `24` | `0x32fbe02a24dd0126f4fb97e3b850f3686037b4f1f0713387c29bda69fcc01f958f7b82cd` | `0x248fd1f7f20000000000000000000000000000` | `833274925281223903678908889582933831401615877332133729547649229` |
| `1` | `25` | `0x59b959517f900e1e37edda2ea2aad2b8538afba7ef7eff282eb2393c977fcec9c6c95` | `0x923f47dfc80000000000000000000000000` | `53773389214007328400365394934467060074728029245777312834282959575` |
| `1` | `26` | `0x4be9f37fae78326e0864158b4f67daf805c874bdecf1848c9b0a99448d86fbfd0a08541` | `0x1247e8fbf90000000000000000000000000000` | `3494823086178782020331416831671625530160707041505204964408582493876` |
| `1` | `27` | `0x7bb3737d7bbed53267d0bc0b5b6c146621275f4bb483bd3d1986340840e0738f3b62e6b` | `0x491fa3efe40000000000000000000000000000` | `265037052320835907177386678128617247417966142039993602006177999135511` |
| `1` | `28` | `0x184bdd11206ca343bcf2c24ab015e6de0b6781911382ede289198001bfa64984c076c5b` | `0x248fd1f7f20000000000000000000000000000` | `19354873223517710358664200932255398890805980765955631385297593317385018` |
| `2` | `4` | `0xdf859916e67fe9c952c18970f8f594d4b929b6fac5f5a374dec546d023cb6be534990b2d` | `0x923f47dfc80000000000000000000000000000` | `194750384313146440858614045` |
| `2` | `5` | `0x3e0fce22aa39e10888fbfb3fecd32e86434e9f8146823c9b3b41ccc8062fd49eaf82cbe1d` | `0x1247e8fbf900000000000000000000000000000` | `109887719003569648322760294727` |
| `2` | `6` | `0x72e0c01edf2653bf3148a21c4c8ee6ed087c474a408f1d81aa618fc44fbd5edfc4556aa77` | `0x1247e8fbf900000000000000000000000000000` | `46347442743685287141746574974450` |
| `2` | `7` | `0xb643c120702e15ba0582522996f0ad358593c50cbe0880446afcf0199147dea50c33141f9` | `0x1247e8fbf900000000000000000000000000000` | `15976060320188409461207120717673146` |
| `2` | `8` | `0x7e842afb2c745a94a8eca538ccb16d642f71fbdc03aa06ecb7394103c7b749bacedd694a5` | `0x923f47dfc80000000000000000000000000000` | `4688309857054304264201106552612867361` |
| `2` | `9` | `0x1383f25ed4d14389c36a90d7d01ba1f589d07a8d096db97c1a0f2953757173be6537c1d08d` | `0x1247e8fbf900000000000000000000000000000` | `1228576582242421802775173219459497620085` |
| `2` | `10` | `0x15ac940a47974be28ef6873b0e20eb8adde3e76ed9930799ad2fcc68118fd96aab98db7ee9` | `0x1247e8fbf900000000000000000000000000000` | `287076914080091012662095132147580737160563` |
| `2` | `11` | `0x15e22081d0d148affa8ebe807e2493121cc26931dcd2192e8f6ce725b0d5d077b196d5a6ad` | `0x1247e8fbf900000000000000000000000000000` | `63056567374810497840405925986469719358327291` |
| `2` | `12` | `0x1440ee9f6cf9ab1d3bdd0338815e54171699798d1f7e76de3db0244aa4cce3b718aa431025` | `0x1247e8fbf900000000000000000000000000000` | `11800003822941113635996643278513261214302386483` |
| `2` | `13` | `0x114dad1bd4bc0c38e3c9e23db5dfe92b723996e62262b0c5ea67a931aec50a782a08983641` | `0x1247e8fbf900000000000000000000000000000` | `1192525111991654401109444371526976140434117869200` |
| `2` | `14` | `0xdba1deda048e2778b71e3fa9186ac0dbe1ecc5394d549219320b4bcae8bdefe923c331a11` | `0x1247e8fbf900000000000000000000000000000` | `50115109618679637351339100092473127373846090180678` |
| `2` | `15` | `0xa29f0878ae30979a9b11a6f43b435ba5a40a7b6ecb9244afc942b96c1f8de871fc072a21f` | `0x1247e8fbf900000000000000000000000000000` | `1905418018179089068626852153995259283813311199907482` |
| `2` | `16` | `0x70e21c9564be5467d7198ca11275eaee590a2616a6474cfe77b780c18f521c7321e0f7d51` | `0x1247e8fbf900000000000000000000000000000` | `108795342548960918146786499428899004027014197719097158` |
| `2` | `17` | `0x49bf99c0f91906976e8073ef864d28c4f71a2545d99b73c003401ab10a9817d82f10d7a95` | `0x1247e8fbf900000000000000000000000000000` | `15775757560998641029704145507249665188896957273297027134` |
| `2` | `18` | `0x2d811adb9bc3078330ba28ffadf52faccaf0300abc8b6b68a3d62143f4e6b0ddf5d0a20a1` | `0x1247e8fbf900000000000000000000000000000` | `1938794084607660282515686099670773580927512315258430882644` |
| `2` | `19` | `0x3532dfd02d7a8cdf15b16608238279a4bf5e726066807778979251f1a54080ef8f394343` | `0x248fd1f7f20000000000000000000000000000` | `308681838691661977271121442123507119479344518197020112110826` |
| `2` | `20` | `0xec5685042094f3e1401eb8d7580eb5435563b05501b6d7cd5aca4f0e0ae2204fa3b66b99` | `0x1247e8fbf900000000000000000000000000000` | `45308605685594601200768810007607921853994215093743823578264691` |
| `2` | `21` | `0x3e7f21de97d120e98d205f515de18d1c7f803d4dd2844a537032b0d25b8d85fba5dd26cd` | `0x923f47dfc80000000000000000000000000000` | `6400429677484504186368965274092896303436723493450182831904193962` |
| `2` | `22` | `0x3f19d9331496fff18fdfb0342f4cf18630a0b697131c74b538530ab9b884b3d896cbefd1` | `0x1247e8fbf900000000000000000000000000000` | `858670152866622933757900775364583095602099109189111982149802492692` |
| `2` | `23` | `0x79e1daf3fb52bdd754dd4d119fc9ce18acfa070a5645a161d313cc17031362b593cab1b` | `0x491fa3efe40000000000000000000000000000` | `97565646886583435125845178545992278397392773631129154144607372184016` |
| `2` | `24` | `0xe19c930d4431bf3572054192be385edc438c92b4d2fcad6e30c2cb7949adf62dc648237` | `0x1247e8fbf900000000000000000000000000000` | `15015197360058304072008522679767817404164224417973653046524809180340138` |
| `2` | `25` | `0x643aa481a72e8c5f4315ba285f3a51a55e20c6134720cd56a34f5ff8f987d54f95ba96f` | `0x1247e8fbf900000000000000000000000000000` | `1651592745159529991802235247443919658934819576926231432881180492747539969` |
| `2` | `26` | `0x2ad08e5bb12dabaeb0eac70cef99eefa75211688185f2e4a6d51f0ebdfcf364e8b1bd29` | `0x1247e8fbf900000000000000000000000000000` | `226290582065533829541820903970248428846101239053885966192199563227091272830` |
| `2` | `27` | `0x46725fc7207130894f307effad0968b2aaf1d4776ee26c7d5e8e309e7f7eb1681dffef` | `0x491fa3efe40000000000000000000000000000` | `36277424484785065524592538271455758300590646963420602876143262460368829022930` |
| `2` | `28` | `0x6fc5c8b3783744d0aa667c43d44524577eb3fccf1b0f33e3957ea0752358d85e3d4b7d` | `0x1247e8fbf900000000000000000000000000000` | `4186270273334615723446994436996309430562678511297843512588396574835541290639409` |
