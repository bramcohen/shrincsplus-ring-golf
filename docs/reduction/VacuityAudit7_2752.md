# Vacuity audit: four-layer chain placement (`PlaceLayers`) vs `Place T` and the 2,752 images

Audit against `main` at `b5d5963075a513e5445b5a8e61e26b25e505a170`, comparing:

1. `Uniform2752.Reader.PlaceLayers` (`src/Uniform2752ReaderPlaceLayers.lean`,
   together with `Uniform2752ReaderPlace.lean`, `Uniform2752ReaderSchedule.lean`,
   `Uniform2752ReaderProgram.lean`, and `Uniform2752ReaderPlaceTop.lean` on a
   worker branch at `42b8a3901bc46127e1c6f6fd533dcffe162378ee`), and
2. `Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Place` (`placeT`,
   `place_placeT`, `ReaderGateP`, `coupledFour2752_place` in
   `src/ReaderPlace2752.lean` on a worker branch at
   `da0151429e9a59ac7bdcc225c35941c37b6dee94`),

against `generators/ht3_image_2752.py`, `generators/keygen_image_2752.py`,
`generators/sign_image_2752.py`, and the installed 2,752 images
(`src/KeygenImage2752.lean`, `src/SignImage2752.lean`,
`src/VerifierImage2752.lean`).

---

## Summary verdict

| # | Audited component | File and commit | Verdict |
|---|---|---|---|
| 1a | `PlaceLayers.layerLeaves`, `allTrees`, `cls`, `good_all`, `allSched`, `all_placed` | `src/Uniform2752ReaderPlaceLayers.lean` (a worker branch, `42b8a3901bc46127e1c6f6fd533dcffe162378ee`) | **PASS** (zero banned tokens; non-vacuous across all `123,286,277,170,436` chain steps) |
| 1b | Widths, leaf/chain/tree counts, fold schedule, polynomial points, PRF calls vs generators & installed images | `generators/ht3_image_2752.py`, `src/KeygenImage2752.lean`, `src/SignImage2752.lean`, `src/VerifierImage2752.lean` | **PASS** (exact match across all four layers `l = 0, 1, 2, 3`) |
| 2 | Proof of `Seed.Place fams4 Δ bg sk T` (`da0151429e9a59ac7bdcc225c35941c37b6dee94`) for `T` built from `layerLeaves` / `allSched` | `src/ReaderPlace2752.lean` vs `src/Uniform2752ReaderPlaceLayers.lean` | **COMPATIBLE; BRIDGE NOT YET WRITTEN** — `Place T` holds mathematically for the `T` built via `(allSched sk).placeUpTo total`, subject to three structural constraints (§2.2) and six concrete missing Lean pieces (§2.3) |

All eight new Lean modules across both branches (`Uniform2752ReaderPlace`,
`Uniform2752ReaderSchedule`, `Uniform2752ReaderProgram`,
`Uniform2752ReaderPlaceTop`, `Uniform2752ReaderPlaceLayers`, `ReaderPlace2752`,
`ReaderMiddleGate2752`, `ReaderSignal2752`) contain **zero** banned tokens
(`sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`,
`extern`, `unsafe`, `#eval`) and include `#print axioms` probes.

---

## 1. Agreement of `PlaceLayers` widths, counts, and packets with `generators/ht3_image_2752.py` and the installed images

### 1.1 Byte-for-byte agreement between the Python generators and the installed Lean images

Direct regeneration checks against the committed modules on `main` confirm:

* `generators/keygen_image_2752.py` (calling `ht3_image_2752.tree(layer=3)`)
  reproduces `src/KeygenImage2752.lean` **byte-for-byte**.
* `generators/sign_image_2752.py` (calling
  `ht3_image_2752.tree(l, callback, marks=mark_buffer(l))` at lines `658–660`
  for all four layers `l ∈ {0, 1, 2, 3}`) reproduces `src/SignImage2752.lean`
  **byte-for-byte** (code SHA-256
  `e630c19ed85f6f5418311718c2673e8c75ec0f7f30905b6847806036c58da715`, data
  SHA-256 `e7bd7fd10419f30a8eaf81206573ab6ff5a2d9e343ee070a1e657e538db42e6b`).
* `src/VerifierImage2752.lean` (`src/VerifierImageData.lean:29–40`,
  `src/VerifierImageChains.lean:38–70`) takes its per-layer constants directly
  from `Uniform2752.CountScreen.layer i` (`src/Uniform2752CountScreen.lean:45`),
  the exact same `layer` definition imported by `PlaceLayers.pairL`.

### 1.2 Layer-by-layer geometry comparison (`l = 3, 2, 1, 0`)

| Layer `l` | Leaves `htN l` | Plain `plainL l` | Chains `chainsL l` | Marks `widthL l c` (`c = 0` / `c ≥ 1`) | HASH steps / leaf `perLeaf l` | HASH steps / tree `perTree l` | PRF groups `nGrps l` & calls / tree | Tree range `treesL l` | Chain classes in layer (`treesL l · perTree l`) |
|---:|---:|---:|---:|---|---:|---:|---|---:|---:|
| `3` (HT3) | `412` | `13` | `22` | `42` / `43` (`945` marks) | `41 + 21·42 = 923` | `380,276` | `35` groups, `447` calls | `1` | `380,276` |
| `2` (HT2) | `512` | `12` | `21` | `54` / `54` (`1,134` marks) | `21·53 = 1,113` | `569,856` | `43` groups, `555` calls | `412` | `234,780,672` |
| `1` (HT1) | `992` | `13` | `22` | `43` / `43` (`946` marks) | `22·42 = 924` | `916,608` | `83` groups, `1,075` calls | `512 · 412 = 210,944` | `193,352,957,952` |
| `0` (HT0) | `512` | `12` | `21` | `54` / `54` (`1,134` marks) | `21·53 = 1,113` | `569,856` | `43` groups, `555` calls | `1024 · 512 · 412 = 216,006,656` | `123,092,688,961,536` |

Total chain classes across all four layers:
`PlaceLayers.total = 380,276 + 234,780,672 + 193,352,957,952 + 123,092,688,961,536 = 123,286,277,170,436`.
At layer `3`, `perTree 3 + 447 = 380,276 + 447 = 380,723`, matching
`Top.leaves_calls` (`src/Top2752Leaves.lean:188`) and `PlaceTop.topSched_n`
(`380,276`).

### 1.3 Audit of five subtle implementation details

1. **HT3 chain-0 clip (`widthL 3 0 = 42` vs `43` or `54` elsewhere):**
   * `PlaceLayers.widthL` defines
     `if l % 2 = 0 then 54 else if l = 3 ∧ c = 0 then 42 else 43`, and `chainsLs`
     runs `widthL l c - 1` HASH steps (`st = 0 .. widthL l c - 2`).
   * In `generators/ht3_image_2752.py:198, 282–285, 297`, `leaves` sets
     `width = 43 if layer % 2 else 54`, `a.li(23, width - 1)`, and
     `if layer == 3: a.sltiu(20, 9, 1); a.sub(23, 23, 20)`, decrementing the
     step limit `x23` from `42` to `41` exclusively when `layer == 3` and chain
     `x9 == 0`, then branching out of the HASH loop at `a.beq(29, 23, 'endpoint')`.
     `sign_image_2752.py:488` (`TOP_COUNT = WIDTH[3] * LENGTH[3] - 1 = 945`)
     and `VerifierImageChains.lean:45` (`ltu 17 25 30; sub 15 15 17`) match
     this clip identically.
2. **Polynomial evaluation point `startOf co lf c` uses stride `22` even on 21-chain layers (`l = 0, 2`):**
   * `PlaceLayers.chainsLs` calls `Alias29.Images.FieldTree.startOf co lf c`,
     which evaluates the group polynomial at `L_MAX * (lf % 12) + c + 1 = 22 * (lf % 12) + c + 1`
     on **every** layer, even when `chainsL l = 21` (`l ∈ {0, 2}`).
   * Checking `generators/ht3_image_2752.py:268–271` confirms the RV64 assembly
     hardcodes `a.li(19, 22); a.mul(19, 19, 27); a.add(19, 19, 9); a.addi(19, 19, 1)`
     (`22 * (lf % 12) + c + 1`) unconditionally on all four layers, so `startOf`
     matches the installed binary verbatim.
3. **Absorbing-chain fold schedule, depth `widthL l c - 2 - st`, and odd-`plain` padding:**
   * For every absorbing chain (`plainL l ≤ c < chainsL l`), `c ≥ 12 > 0`, so
     `widthL l c = (layer l).width` (`54` for `l ∈ {0, 2}`, `43` for `l ∈ {1, 3}`).
     `PlaceLayers.pairL` reads
     `VerifyChains.Fold.fromList (layer l) ends ((layer l).schedule ⟨(c - plainL l) % 9, _⟩ (widthL l c - 2 - st))`.
   * In `ht3_image_2752.py:149–184` (`_fold`), `x21` starts at `(width - 2) - x29`,
     rotates with packed nibbles `0x420415320` (`pairs = 6`, `l ∈ {0, 2}`) or
     `0x630315420` (`pairs = 7`, `l ∈ {1, 3}`), and pads the right endpoint with
     `0` when `plain % 2 == 1` and `2 * p == plain - 1` (`plain = 13, p = 6`).
     By `VerifyChains.Fold.slot_eq` (`src/VerificationFoldSchedule.lean:77`) and
     `VerifyChains.Fold.prior` / `Prior.append` (`src/VerificationFoldPairs.lean:45, 78`),
     this agrees identically with `pairL`, and reading from the growing `ends`
     list of length `c ≥ plainL l + 2 * Row.delay (c - plainL l)` gives the same
     pair as reading from the `ENDS` buffer in memory.
4. **Tree-index range `treesL l` (`1`, `412`, `512 · 412`, `1024 · 512 · 412`) vs bit-shifted `place`:**
   * Both `sign_image_2752.py:42, 552–553` (`SHIFT = [9, 19, 28, 37]`,
     `ld x11, 4320-STATE(x2); srli x11, x11, SHIFT[l]`) and
     `VerifierImageChains.lean:20` / `VerifierImageData.lean:34` (`shifts := [9, 19, 28, 37]`)
     compute the layer-`l` tree index by right-shifting the 37-bit packed
     coordinate
     `place = leaf_0 + 2^9 · leaf_1 + 2^19 · leaf_2 + 2^28 · leaf_3`,
     where `leaf_0 < 512`, `leaf_1 < 992 < 1024 = 2^10`, `leaf_2 < 512 = 2^9`,
     and `leaf_3 < 412`.
   * Shifting right by `37, 28, 19, 9` yields:
     * `l = 3`: `t = 0 < 1 = treesL 3`;
     * `l = 2`: `t = leaf_3 < 412 = treesL 2`;
     * `l = 1`: `t = leaf_2 + 512 · leaf_3 < 512 · 412 = 210,944 = treesL 1`;
     * `l = 0`: `t = leaf_1 + 1024 · (leaf_2 + 512 · leaf_3) < 1024 · 512 · 412 = 216,006,656 = treesL 0`.
   * Note that because `leaf_1` occupies a 10-bit field (`2^10 = 1024` rather
     than `992`), valid `HT0` tree indices reach `216,006,623 > 992 · 512 · 412 = 209,256,448`.
     Taking `treesL 0 = 1024 * 512 * 412` is therefore **essential** to cover
     all reachable `HT0` trees (and matches `Alias29.U2754.Images.trees` on
     `main`, `src/Uniform2754ImagesLayout.lean:6`, verbatim).
5. **PRF group calls and 129-bit mark reduction:**
   * `refreshL` calls `coefsM (seed128 sk) l t (i / 12)` at `i % 12 = 0`
     (`min 12 (htN l - 12 * g) + 1` one-block queries `wirePrfHt l t g c (seed128 sk)`,
     extracting `2 * m + 1` base-`P_F` coefficients), and `chainL` reduces each
     256-bit answer via `chainNodeOf` (`121` low bits + `(w2 % 131) · 2^121`),
     matching `ht3_image_2752.py:209–250, 300–308` instruction-for-instruction.

### 1.4 Non-vacuity of `good_all` and `all_placed`

* `good_all (sk : SecretKey) : Good cls 0 total (allTrees sk)` has **zero**
  propositional hypotheses and proves that for **every** answer table
  `x : Query → BitVec 256` and every `sk : SecretKey`, `allTrees sk` asks
  exactly `total = 123,286,277,170,436` `.wotsChain`-classified queries in
  strict class order `0, 1, …, total - 1` (`idxL` is a strict bijection from
  `{(l, t, lf, c, st) | l < 4 ∧ t < treesL l ∧ lf < htN l ∧ c < chainsL l ∧ st + 1 < widthL l c}`
  onto `{0, …, total - 1}`).
* `all_placed (sk : SecretKey) (y : Query → BitVec 256) (k : ℕ) (hk : k < total)`
  is non-vacuous for every `sk`, every table `y` (e.g. `y := fun q => if q = (allSched sk).d0 0 then 0xdeadbeef#256 else 0#256`),
  and all `123,286,277,170,436` values of `k < total`, equating the placed
  physical table's value at its own adaptive `k`-th chain packet to
  `y ((allSched sk).d0 k)`.

---

## 2. Does `Place T` hold for the `T` built from `layerLeaves`, and what is missing for a Lean proof?

### 2.1 Current status on the two branches

There is **not yet** a Lean declaration connecting `Uniform2752ReaderPlaceLayers`
(`42b8a3901bc46127e1c6f6fd533dcffe162378ee`) to `Seed.Place` in
`src/ReaderPlace2752.lean` (`da0151429e9a59ac7bdcc225c35941c37b6dee94`):

* `PlaceLayers` constructs the chain-only adaptive schedule
  `allSched sk : Sched Query (BitVec 256)` and proves the triangular chain
  identity `all_placed` on `(allSched sk).placeUpTo (allSched sk).n y`.
* `ReaderPlace2752` defines the global non-free coupling predicate
  ```lean
  def Place (T : Query → BitVec 256) : Prop :=
    Prescribed Δ T ∧ TableWord fams T ∧
      ∀ q, deepAt Δ q = none → gateAt fams q = none → ¬ Gen sk q → T q = bg q
  ```
  on the **complete** pre-exchange physical table `T` (covering deep cells,
  quarter/middle/recorded owner cells, upper chain + upper tree/judge + key
  cells, installed `Gen sk` cells, and background `bg`), proving
  `coupledFour2752_place` from `ReaderGateP` and `place_placeT` for the
  canonical override `placeT`.

### 2.2 Mathematical compatibility check (and three structural requirements)

**YES:** `Place fams4 Δ bg sk T` holds mathematically for the physical
pre-exchange table `T` of [ReaderMixture2752 §2](ReaderMixture2752.md) whose
chain stage is `(allSched sk).placeUpTo total`, **and** it is compatible with
the `H²` pair-grid requirement `hΔ : ∀ ω a s, (G ω a s).Δ = Δω ω` of
`ReaderGrid2752.installedPath2752_gates` (`src/ReaderGrid2752.lean:160` on
`main`), **provided** the wiring respects three structural requirements:

1. **Ordering relative to PRF coefficient installation (`Images.install` before `allSched.placeUpTo`):**
   * `allTrees sk` computes each chain start `startOf co lf c` by querying
     `wirePrfHt l t (lf / 12) c' (seed128 sk)` against the table passed to
     `allSched.placeUpTo`.
   * Therefore, `(allSched sk).placeUpTo total` must be applied **after** (or
     to a table already carrying) the installed PRF answers
     `Alias29.U2754.Images.install (seed128 sk) Dm cover r` at `.prf` queries
     (`tag = 1`). If `placeUpTo` were applied to the un-installed source table
     `y`, `(allSched sk).tp k` would read un-installed placeholder words at
     `wirePrfHt` and place chain replies at the wrong packets.
   * Because `cls_prfL` proves `PlaceLayers.cls (wirePrf …) = none` (`tag = 1`),
     `Sched.placed_off` guarantees `(allSched sk).placeUpTo total` leaves every
     installed PRF answer untouched; and all remaining placement stages (upper
     tree/judge/key blocks with `kind ∈ {1, 9, 2}` or `tag = 4`, deep cells
     with `tag = 231, row ∈ 2..45`, owner cells with `tag = 231, row ≤ 1` or
     `tag = 0, kind ∈ {5, 6}` or `.offer 0`, salt seeds with `tag = 2`, and
     framed messages with `w0 = 3`) act on query sets disjoint from
     `.wotsChain` (`tag = 0, kind = 0`) and `.prf` (`tag = 1`), so they commute
     with and preserve `all_placed`.

2. **Full `.wotsChain`-class membership in `U.cells` (preventing a failure of `Place`'s third conjunct):**
   * Under `T = … ((allSched sk).placeUpTo total y_inst)`, at any class
     `k < total` where the displaced distinguished cell `d0 k` differs from
     `tp k T`, `swapStep` places `y_inst (tp k X)` at `d0 k`, and leaves
     independent uniform completion words `y_inst q` at all other cells
     `q` with `PlaceLayers.cls q = some k`, `q ∉ {d0 k, tp k T}`. None of those
     free completion words equals the exterior background `bg q`.
   * Every query `q` with `PlaceLayers.cls q = some k` has `q.1 = 0` and
     `tag = 0`, so `deepAt Δ q = none` and `¬ Gen sk q` always hold. By the
     third conjunct of `Place`
     (`deepAt Δ q = none → gateAt fams4 q = none → ¬ Gen sk q → T q = bg q`),
     **every** query `q` with `(PlaceLayers.cls q).isSome`—including arbitrary
     trailing payload words `w2..w7` and the unused `HT0` gap trees
     `992 ≤ t % 1024 < 1024`—**must** satisfy `q ∈ U.cells` (so
     `gateAt fams4 q ≠ none`), with `U.chain q ↔ (PlaceLayers.cls q).isSome`
     and `U.phys q ↔ ∃ k < total, q = (allSched sk).tp k T`
     (so off `tp k T`, `¬ U.Presc q` puts `q ∈ N1 fams4` and `Place` imposes no
     constraint on `T q`).
   * Because `PlaceLayers.cls q = some k` forces `classifyQuery q = .wotsChain …`,
     which requires `q.1 = 0` (`src/Uniform2752PacketClassifier.lean:88`),
     `{q : Query | (PlaceLayers.cls q).isSome}` is a finite subset of the
     one-block universe `Bank.book : Finset Query` (`|Bank.book| = 2^512`), so
     putting the entire classified chain domain into `U.cells : Finset Query` is
     well-typed and finite.

3. **`(a, s)`-independence of `U` across the `H²` pair grid (`ReaderGrid2752` compatibility):**
   * In `ReaderGrid2752.installedPath2752_gates`, `hΔ : ∀ ω a s, (G ω a s).Δ = Δω ω`
     and `ho : Δ.other = gateOther fams4 bg` require `U.phys` and `U.W` (inside
     `U.ans`) to depend **only on the exterior `ω`**, not on the secret-key
     halves `(a, s)` (`sk = key a s`, `seed128 sk = BitVec.ofNat 128 s.val`).
   * `PlaceLayers` satisfies this invariant cleanly:
     * Against the all-zero table `fun _ => 0#256`, every `wirePrfHt` query
       returns `0#256` regardless of `seed128 sk`, so `(allSched sk).d0 k` is
       independent of `sk` (`d0_sk = d0_0`).
     * Because `Alias29.U2754.Images.trees = ![1024*512*412, 512*412, 412, 1]`
       (`src/Uniform2754ImagesLayout.lean:6`) matches `PlaceLayers.treesL`
       identically, every PRF query `wirePrfHt l t g c (seed128 sk)` made by
       `allTrees sk` (`l < 4, t < treesL l, g < nGrps l, c < grpCalls l g`) is
       an installed address `Images.request (seed128 sk) addr` returning
       `r addr` (fixed on `ω`, independent of `sk`).
     * By induction on `k < total`, both the true packet
       `(allSched sk).tp k T` and its placed reply
       `T ((allSched sk).tp k T) = y (d0_0 k)` depend **only** on `(r, fun j => y (d0_0 j))`
       stored on `ω`, and are **invariant across all `2^256` pairs `(a, s)`**.

*(Note on `placeT` vs `allSched.placeUpTo`: under `GateDisj fams4 Δ`,
`Place fams4 Δ bg sk T` is equivalent to the fixed-point equation
`T = placeT fams4 Δ bg sk T` (`Tf := T`). However, R4/R8 cannot simply define
`T := placeT fams4 Δ bg sk Tf` from an unswapped uniform table `Tf` and skip
`allSched.placeUpTo`: overwriting `tp k` without swapping the displaced
distinguished cell `d0 k` to `Tf (tp k)` would destroy uniform marginal
invariance, whereas `Sched.placeUpTo` is an explicit `Equiv` preserving
table sums.)*

---

### 2.3 Six missing Lean pieces required to prove `Place T` (and wire R4/R7/R8) from `layerLeaves`

To go from `PlaceLayers.all_placed` (`42b8a3901b`) and `ReaderPlace2752.Place`
(`da0151429e`) to a proved `Place fams4 Δ bg sk T` (and `ReaderGateP` + uniform
marginal law) for the physical reader table `T`:

1. **Compose `(allSched sk).placeUpTo total` with the remaining placement stages of `T` ([ReaderMixture2752 §2](ReaderMixture2752.md)):**
   * Construct `T` by combining PRF installation (`Images.install (seed128 sk) Dm cover r`,
     `Gen sk` by `request_gen`), `(allSched sk).placeUpTo total` on `.wotsChain`
     classes, upper non-chain/key placement (`U.fixedP` on `.htLeafFirst`,
     `.htLeafAgain`, `.htMerkle`, `.offer 1..3`, `.pkMerge`, `.pkRepeat0/1`),
     deep representative lifts (`Δ.D l (Δ.U l)` on non-seed genuine `deepAt Δ q = some c`,
     supplying `Prescribed Δ T`), owner block prescriptions + `Rebase` (`Q`,
     `M`, `R`), genuine salt seeds (`SaltWire.seed`, `Gen sk` by `seed_gen`),
     and `bg` (carrying framed message options on `frame q = some _` and
     exterior background words elsewhere, supplying `Place.2.2`).
   * Prove tag/kind disjointness across stages so `Sched.placed_off` /
     `PlaceStep.equiv_off` preserve `T ((allSched sk).tp k T) = y ((allSched sk).d0 k)`.
2. **Concrete `U : UData sz` definition, `UpShape U`, and family disjointness for `TableWord`:**
   * Include `Bank.book.filter (fun q => (PlaceLayers.cls q).isSome)` in
     `U.cells`, set `U.chain q := (PlaceLayers.cls q).isSome`,
     `U.phys q := ∃ k < PlaceLayers.total, q = (allSched sk).tp k T`, and
     `U.W q := y ((allSched 0).d0 k)` when `PlaceLayers.cls q = some k`.
   * Prove `cls_shape : ∀ q, (PlaceLayers.cls q).isSome → Shape q` (`q.1 = 0`
     and `q.2.toNat % 256 = (unpackWord q.2 0).toNat % 256 = 0 ∉ {1, 2, 231}`)
     to discharge `UpShape U` (which `ReaderGateP` needs for `gate_disj4`).
   * Prove `R.cells ∩ U.cells = ∅` (together with `ring_low : tag = 231 ≠ 0`
     for `Q` and `M`) so `gateAt fams4 q` at `q ∈ U.cells` uniquely selects
     family `3` (`upper`), turning `all_placed` directly into the `U`-chain case
     of `TableWord fams4 T`.
3. **Explicit characterization of `(allSched sk).tp` and proof of `PhysLive U`:**
   * Prove the 4-layer analogue of `Top2752Leaves.leaves_shape` (every mark `x`
     produced by `layerLeaves` satisfies `x.toNat < 131 * 2^121`) and identify
     `(allSched sk).tp (idxL l t lf c st) tbl = stepL l t lf c st ends x`.
   * Using `hiMaskOf_bit` (`src/Alias29TreeFold.lean:72`) for bit `40` of word
     `0` and bits `0..120` of word `2`, prove `U.liveOp q = x = U.liveLab q` on
     `U.chain q ∧ U.phys q`, discharging `pl : PhysLive U` in `ReaderGateP`
     (and linking `tp` to the chain packets read in R9).
4. **Key-independence of `d0` and `tp` across the `H²` grid (`ReaderGrid2752` seam):**
   * Prove `(allSched sk).d0 k = (allSched 0).d0 k` and that on any table `tbl`
     satisfying `tbl (Images.request (seed128 sk) addr) = r addr` for all
     `addr : Images.Address` and `tbl ((allSched 0).d0 j) = w j` for all
     `j < total`, `(allSched sk).tp k ((allSched sk).placeUpTo total tbl)` is
     independent of `sk`. This lets `U` and `Δω ω` depend only on `ω` in
     `installedPath2752_gates`.
5. **Finite-domain restriction `Sched ↥Dm (BitVec 256)` for `Sched.sum_placeUpTo` (R4/R8):**
   * `ShrincsGolf.Query = (n : Nat) × Bytes (64 * (n + 1))` is infinite (no
     `[Fintype Query]`), so `(allSched sk).sum_placeUpTo` cannot be called at
     `D = Query`. Because every query asked by `allTrees sk` or classified by
     `PlaceLayers.cls` has `q.1 = 0` (`q ∈ Bank.book ⊆ runDomain2752 a ⊆ Dm` by
     `book_sub`, `src/Uniform2752RunDomain.lean:40`), restrict `allSched sk` to
     `↥Dm` (`[Fintype ↥Dm]`) so `Sched.sum_placeUpTo` proves uniform-law
     invariance on `↥Dm → BitVec 256` while matching `allSched.placeUpTo`
     extended by `bg` outside `Dm`.
6. **Downstream `ReaderGateP` adapter and lower-layer machine simulation (for R3/R9/R10):**
   * While `Place fams4 Δ bg sk T` itself is a pure table property (needing no
     RV64 execution proof), `ReaderGrid2752.installedPath2752_gates` on `main`
     currently takes `ReaderGateOff` rather than `ReaderGateP` (requiring a
     4-line `coupled_grid` variant using `coupledFour2752_place`, or a wrapper
     from `ReaderGateP` to `ReaderGateOff` via pairwise family disjointness),
     and R3/R9 require connecting the ideal `layerLeaves sk l t` at layers
     `l = 0, 1, 2` to RV64 execution of `Signer.image` (extending
     `HT3KeygenTriples2752` from `l = 3` to all four `tree(l)` routines).
