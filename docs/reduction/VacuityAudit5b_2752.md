# Vacuity audit: comparison-route near-image chain and named target average at 2,752

Audit against `main` at `ffbc4f1ed118de392256cfe37c75dfbdbd9e736c`. Each
audited declaration in the four-module comparison-route chain is checked for:

1. **Joint satisfiability of hypotheses by the actual images and endpoints**
   (no `False`-producing premise, no empty quantification domain, and no
   assumption refuted by physical pools), with an explicit concrete instance;
2. **Chain composition** (whether each theorem's conclusion composes with the
   next step in the chain with matching binders, supports, densities, and lane
   weights);
3. **No disguised conclusion** (whether any premise quietly assumes the target
   bound instead of a genuine structural input, together with non-triviality on
   concrete witnesses).

## Summary verdict

| # | Module / Declarations | File and commit | Verdict |
|---|---|---|---|
| 1 | `codesSmall`, `rankSmall`, `endpointRank`, `endpointImageQuiet` | `src/Uniform2754ChainThreeQuietRank.lean` (a worker branch, `79d110c9093b72a4798e18d71004fd739dc5c853`) | **PASS** |
| 2 | `imageSupport`, `imageLand`, `imageBounded`, `imageJourney`, `imageAway`, `imageGuide`, `imageGuideAccount`, `imageCard`, `imageEmpty` | `src/Uniform2754ChainThreeQuietPool.lean` (a worker branch, `70910b20eb823a9bba6d65cafc5fa5eae08d46ae`) | **PASS** (with two downstream seam notes: `T`-uniform `rate : ℚ` in `imageGuide` and full `nearSupport` vs row-trimmed `S ⊆ nearSupport`; see §2.2) |
| 3 | `peakBack`, `imagePeak`, `imageRateLe`, `imageRateAligned` | `src/Uniform2754ChainThreeQuietPeak.lean` (a worker branch, `433ede87d79a2825d6722532872aff8989cef9ea`) | **PASS** (tight on actual endpoints; needs `S ⊆ nearSupport` binder for subrow fee comparison in [Gone §2](ThreeGridGone.md); see §3.2) |
| 4a | `openingSplit`, `namedAvg` | `src/Uniform2754ChainThreeNamedAverage.lean` (a worker branch, `d8a71900181a3951d2bdf10fcb851e651318ff62`) | **PASS** |
| 4b | `namedRateHead`, `namedRateAvg`, `namedRateLe`, `openingAvgLe`, `rcutRateLe` | `src/Uniform2754ChainThreeNamedAverage.lean` (a worker branch, `d8a71900181a3951d2bdf10fcb851e651318ff62`) | **FAIL on physical pools for `m < 46`** (`joinHead` reverses chronological head and continuation on `Tape`, refuting `sameHead`; 2-identifier fix `joinHead`/`headSplit` → `append`/`headInner`; see §4.2) |

---

## 1. `Uniform2754ChainThreeQuietRank` (`79d110c9093b72a4798e18d71004fd739dc5c853`)

All declarations live in namespace
`Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project`.

```lean
theorem codesSmall {k : Fin 3} {u : Site} {c t : ℕ} (hc : c ≤ t+1) (S₀ : Finset Seed)
    (Y : Site) (lanes : ∀ x ∈ S₀, x ∈ OwnerCode.lanes k u)
    (land : ∀ x ∈ S₀, (play x).site c = Y) :
    (S₀.image (prefixCode c)).card ≤ 2^t

theorem rankSmall {k : Fin 3} {u : Site} {c t : ℕ} (hc : c ≤ t+1) (S₀ : Finset Seed)
    (Y : Site) (lanes : ∀ x ∈ S₀, x ∈ OwnerCode.lanes k u)
    (land : ∀ x ∈ S₀, (play x).site c = Y) {x : Seed} (hx : x ∈ S₀) :
    imageRank c S₀ x < 2^t

theorem endpointRank (hj : j.val ≤ 27) (s : Fin 3) (k : Fin 3) (u : Fin 64) (T : Directions)
    {x : Seed} (hx : x ∈ (endpoint hj s k u).support T) :
    imageRank (j.val+1+Ordinary2754.Triple.near s) ((endpoint hj s k u).support T) x <
      2^(j.val+1)

theorem endpointImageQuiet (hj : j.val ≤ 27) (s : Fin 3) (k : Fin 3) (u : Fin 64) (T : Directions)
    {x : Seed} (hx : x ∈ (endpoint hj s k u).support T) (e e' : Coins.Pair) :
    let S₀ := (endpoint hj s k u).support T
    ¬Coins.Account.near (play (rotate (nearImage j s T S₀ x) e)) (goal 0 (swapEnds T e'))
        (alignedStart j) ∧
      (remaining j = 0 → ¬Coins.Account.near (play (rotate (nearImage j s T S₀ x) e))
        (goal 0 (swapEnds T e')) (alignedStart j + 4))
```

### 1.1 Joint satisfiability by actual endpoints and concrete instance

* Take the aligned active date `j := ⟨11, by decide⟩` (`hj : 11 ≤ 27`,
  `t = j.val + 1 = 12`, `remaining j = 3 - 11 % 4 = 0`,
  `alignedStart j = 12`), triple shape `s := 2`
  (`Ordinary2754.Triple.near 2 = 1`, `c = 13`, `size 1 = 2`), width index
  `k := 0` (`Event.width 0 = 16`), owner `u := 0` (`root 0 0 = 0`), and target
  tape `T := fun _ => false`.
* At `T`, `frameAt 0 0 11 T` has `site = 1` and `reverse = true`, so
  `(markLocation 0 0 j.isLt 1 2).pos T = siteAt (2 * 1 + 1 - 1026) = 1026` and
  `(outward 0 0 j.isLt 1).pos T = step 1026 true = 4`.
* A seed `x = (x.1, x.2)` belongs to `S₀ := (endpoint hj 2 0 0).support T` iff
  `x.1.val < 16`, `(2^13 * x.1.val + lowBits x.2 13) % 2049 = 1026`, and
  `Coins.bitAt x.2 13 = true`. There are `64` solutions `(x.1.val, lowBits x.2 13)`
  (`(0, 1026), (0, 3075), (0, 5124), (0, 7173), (1, 1030), …`), each extending
  by `2^(46 - 14) = 2^32` suffix continuations, so `|S₀| = 64 * 2^32 = 2^38`
  and `(S₀.image (prefixCode 13)).card = 64 ≤ 4096 = 2^12`.
* Taking `x₆₃ ∈ S₀` with the largest of the `64` prefix codes and any
  `e, e' : Coins.Pair` gives `imageRank 13 S₀ x₆₃ = 63 < 4096 = 2^12`, and
  since `remaining ⟨11, _⟩ = 0`, **both** conjuncts of `endpointImageQuiet`
  (`¬near … 12` and `¬near … 16`) fire non-vacuously.

### 1.2 Composition with the next link in the chain

* **Upstream (`QuietImage`):** `endpointRank` discharges the explicit
  `rankSmall : imageRank (j.val + 1 + near s) S₀ x < 2^(j.val + 1)` premise of
  `nearImageQuiet` (`src/Uniform2754ChainThreeQuietImage.lean:199`) with exact
  binder match.
* **Downstream (`QuietPool`):** `QuietPool.imageLand`
  (`src/Uniform2754ChainThreeQuietPool.lean:127`) imports `QuietRank` and
  applies `endpointRank hj s k u T hx` directly with identical binders
  `(hj : j.val ≤ 27) (s k : Fin 3) (u : Fin 64) (T : Directions)` and
  `S₀ = nearSupport hj s k u T = (endpoint hj s k u).support T` (`rfl`).
* **Compatibility with trimmed subrows ([Changes §§2, 5](ThreeGridChanges.md)):**
  Because `nearImage j s T S₀ x` keeps the unfiltered `S₀ = (endpoint hj s k u).support T`
  as its common rank table across all subrows `S ⊆ S₀`, any `x ∈ S` satisfies
  `x ∈ S₀`, so `endpointRank` and `endpointImageQuiet` apply unchanged to every
  row-filtered seed.

### 1.3 Disguised-conclusion check

* None. `codesSmall` and `rankSmall` assume only the geometric landing and
  owner-window conditions (`c ≤ t + 1`, `S₀ ⊆ OwnerCode.lanes k u`,
  `(play x).site c = Y`), proving the cardinality bound from scratch via integer
  lifts in a window of length `64 · 2^c` modulo `2049`
  (`(64 * 2^c) / 2049 + 1 ≤ (128 * 2^t) / 2049 + 1 ≤ 2^t`). `endpointRank` and
  `endpointImageQuiet` assume only `hj : j.val ≤ 27` and `hx ∈ S₀`.

---

## 2. `Uniform2754ChainThreeQuietPool` (`70910b20eb823a9bba6d65cafc5fa5eae08d46ae`)

All declarations live in namespace
`Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project`.

```lean
abbrev nearSupport (hj : j.val ≤ 27) (s k : Fin 3) (u : Fin 64) (T : Directions) :=
  (endpoint hj s k u).support T

def imageSupport (hj : j.val ≤ 27) (s k : Fin 3) (u : Fin 64) (T : Directions) : Finset Seed :=
  (nearSupport hj s k u T).image (nearImage j s T (nearSupport hj s k u T))

def imageRate (t : ℕ) (E : Finset Seed) : ℚ :=
  ((Finset.univ.sup fun z : Density.Key t => (Density.fiber E z).card : ℕ) : ℚ) / 2^t

theorem imageBounded (t : ℕ) (E : Finset Seed) : Density.bounded t E (imageRate t E)

def imageJourney (hj : j.val ≤ 27) (s k : Fin 3) (u : Fin 64) (rate : ℚ) (hn : 0 ≤ rate)
    (bd : ∀ T, Density.bounded (j.val+1) (imageSupport hj s k u T) rate) : Journey (j.val+1)

def imageGuide (hj : j.val ≤ 27) (s k : Fin 3) (u : Fin 64) {a : ℕ} (ha : j.val+1 ≤ a)
    (rate : ℚ) (hn : 0 ≤ rate)
    (bd : ∀ T, Density.bounded (j.val+1) (imageSupport hj s k u T) rate) : Guide a

theorem imageGuideAccount (hj : j.val ≤ 27) (s k : Fin 3) (u : Fin 64) {a : ℕ}
    (ha : j.val+1 ≤ a) (rate : ℚ) (hn : 0 ≤ rate)
    (bd : ∀ T, Density.bounded (j.val+1) (imageSupport hj s k u T) rate) (T : Directions) :
    (imageGuide hj s k u ha rate hn bd).support T = imageSupport hj s k u T ∧
      (imageGuide hj s k u ha rate hn bd).hot = false ∧
      (imageGuide hj s k u ha rate hn bd).account T =
        .ordinary (.gone (j.val+1) (rate * 2^46))
```

### 2.1 Joint satisfiability by actual images and concrete instance

* Take `(j, hj, s, k, u) := (⟨11, by decide⟩, by decide, 2, 0, 0)` as in §1.1,
  cut `a := alignedStart j = 12` (`ha : 12 ≤ 12`; in general
  `j.val + 1 ≤ alignedStart j` holds for all `j.val ≤ 27` by
  `alignedBounds hj`), and
  `rate := (Finset.univ : Finset Directions).sup' Finset.univ_nonempty (fun T => imageRate 12 (imageSupport hj 2 0 0 T))`
  (or the closed-form uniform cap `rate := (2 * Event.width k : ℚ) / 2^(j.val + 1) = 32 / 4096`,
  valid across all `T` because `peakAt 12 (nearSupport hj 2 0 0 T) ≤ Event.width 0 = 16`
  and `QuietPeak.imagePeak` bounds every fiber of `imageSupport` at `t = 12` by
  `16 * 2^1 = 32`).
* Then `hn : 0 ≤ rate` and `bd : ∀ T, Density.bounded 12 (imageSupport hj 2 0 0 T) rate`
  hold simultaneously. At `T = fun _ => false`, `|imageSupport hj 2 0 0 T| = 2^38`
  (`imageEmpty` is false on both sides, `imageCard` holds with `2^38 ≤ 2^38`),
  every `z ∈ imageSupport hj 2 0 0 T` lands at `Sibling (goal 0 T) 11 = 1` at
  date `12` (`imageLand`) with `Released (play z) (goal 0 T) 12 2` (`imageAway`),
  and `imageGuide` produces a non-empty cold `Guide 12` with ready account
  `.ordinary (.gone 12 (rate * 2^46))`.

### 2.2 Composition with `QuietPeak` and downstream pool builders

* **Composition with `QuietPeak`:** `QuietPeak` imports `QuietPool` and bounds
  `QuietPool.imageRate (j.val + 1) (QuietPool.imageSupport hj s k u T)` directly
  with identical binders `(hj : j.val ≤ 27) (s k : Fin 3) (u : Fin 64) (T : Directions)`
  and definitions (`rfl`).
* **Seam note 1 (`T`-independent `rate : ℚ` in `imageJourney` / `imageGuide` vs `T`-dependent `imageRate`):**
  `imageBounded (j.val + 1) (imageSupport hj s k u T)` proves `Density.bounded`
  at `rate := imageRate (j.val + 1) (imageSupport hj s k u T)`, which depends on
  `T`. Because `imageJourney` and `imageGuide` route through `Journey (j.val + 1)`
  (`src/Uniform2754ChainThreeJourney.lean:37`), whose `mass : ℚ` field is a
  single scalar independent of `T`, `imageGuide` requires one `rate : ℚ`
  dominating **all** `T : Directions` (`bd : ∀ T, …`). By contrast, the local
  pricing expression of [Changes §3](ThreeGridChanges.md) and
  [Gone §2](ThreeGridGone.md) assigns
  `account T = .ordinary (.gone (j.val + 1) (massAt (j.val + 1) (E T)))` with a
  **`T`-dependent** mass (which `Guide.account : Directions → Coins.Account`
  permits directly if constructed without going through `Journey.mass`).
  (Note also that `Journey.departed` sets `Guide.rate _ := 0`; this satisfies
  `Guide.bound` because `.gone` is not `.fresh`, and `Pool.tighten (alignedStart j)`
  later replaces `Pool.density t i` by `exactRate (alignedStart j) (E t)` while
  preserving `.gone` on nonempty `E t`.)
* **Seam note 2 (full `nearSupport` vs row-filtered/trimmed subrows `S T ⊆ nearSupport`):**
  `imageSupport` maps the entire unfiltered `nearSupport hj s k u T`, whereas in
  [Changes §§2, 3, 5](ThreeGridChanges.md) and [Gone §2](ThreeGridGone.md) the
  row trace, inner-witness, and coldness filters select `S T ⊆ nearSupport hj s k u T`
  **before** applying `.image (nearImage j s T (nearSupport hj s k u T))`. One
  cannot apply `Guide.restrict` (`slice` / `row`) *after* `imageGuide`, because
  encoded seeds follow rank bits on `[0, j]` rather than the original helper's
  `recordView`. Parameterizing `imageSupport` and `imageGuide` by an arbitrary
  family `S : Directions → Finset Seed` with `S T ⊆ nearSupport hj s k u T`,
  `Coins.stable (S T)`, and `S (swapEnds T e) = S T` (keeping `nearSupport`
  inside `nearImage` for common rank indexing) reuses the exact same proofs of
  `imageStable`, `imageInvariant`, `imageLand`, `imageAway`, and `Account.ready`.

### 2.3 Disguised-conclusion check

* None. In `imageJourney` and `imageGuide`, `bd` is only the raw fiber-density
  cap `Density.bounded (j.val + 1) (imageSupport … T) rate`; rotation stability
  (`imageStable`), terminal-bit invariance (`imageInvariant`), sibling landing
  (`imageLand`), radius-2 release (`imageAway`), and subset readiness
  (`Account.ready` for `.ordinary (.gone …)`) are all proved from the encoding
  geometry.

---

## 3. `Uniform2754ChainThreeQuietPeak` (`433ede87d79a2825d6722532872aff8989cef9ea`)

All declarations live in namespace
`Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project`.

```lean
def peakAt (b : ℕ) (S : Finset Seed) : ℕ :=
  Finset.univ.sup fun z : Density.Key b => (Density.fiber S z).card

theorem peakBack {b c : ℕ} (hb : b ≤ 46) (hc : c ≤ 46) (S : Finset Seed) (Y : Site) (w : ℕ → Bool) :
    (S.filter fun x => (play x).site c = Y ∧ ∀ d, c ≤ d → d < 46 → Coins.bitAt x.2 d = w d).card ≤
      peakAt b S * 2^(c-b)

theorem imagePeak (hj : j.val ≤ 27) (s k : Fin 3) (u : Fin 64) (T : Directions) {b : ℕ}
    (hb : b ≤ 46) (z : Density.Key (j.val+1)) :
    (Density.fiber (imageSupport hj s k u T) z).card ≤
      peakAt b (nearSupport hj s k u T) * 2^(j.val+1+Ordinary2754.Triple.near s - b)

theorem imageRateLe (hj : j.val ≤ 27) (s k : Fin 3) (u : Fin 64) (T : Directions) {b : ℕ}
    (hb : b ≤ 46) :
    imageRate (j.val+1) (imageSupport hj s k u T) * 2^(j.val+1) ≤
      (peakAt b (nearSupport hj s k u T) : ℚ) * 2^(j.val+1+Ordinary2754.Triple.near s - b)

theorem imageRateAligned (hj : j.val ≤ 27) (s k : Fin 3) (u : Fin 64) (T : Directions) :
    imageRate (j.val+1) (imageSupport hj s k u T) * 2^(j.val+1) ≤
      (peakAt (alignedStart j) (nearSupport hj s k u T) : ℚ) * 2^(Ordinary2754.Triple.near s)
```

### 3.1 Joint satisfiability by actual images/endpoints and tightness on concrete instance

* `imagePeak` and `imageRateLe` take only `hj : j.val ≤ 27` and `hb : b ≤ 46`;
  `imageRateAligned` takes **only** `hj : j.val ≤ 27`.
* On the concrete instance `(j = ⟨11, _⟩, s = 2, k = 0, u = 0, T = fun _ => false)`
  of §§1.1–2.1 (`b = alignedStart 11 = 12`, `near 2 = 1`, `c = 13`):
  * The `64` valid 13-step source prefixes in `nearSupport hj 2 0 0 T` split
    evenly into `32` prefixes reaching `(site 12 = 513, bit 12 = 0)` and `32`
    prefixes reaching `(site 12 = 1537, bit 12 = 1)` (with `bit 13 = 1` forced
    by `outward`), so `peakAt 12 (nearSupport hj 2 0 0 T) = 32`.
  * Under `nearImage 11 2 T S₀`, every encoded seed lands at `site 12 = 1` with
    `bit 12 = false` and `bit 13 = false` while copying suffix turns `14..45`,
    merging both 32-element preimage classes into one `64`-element key fiber at
    `t = 12`. Hence `peakAt 12 (imageSupport hj 2 0 0 T) = 64` and
    `imageRate 12 (imageSupport hj 2 0 0 T) = 64 / 4096`.
  * `imageRateAligned` evaluates to **`64 ≤ 32 * 2^1 = 64`**: strictly positive
    and **exact** on the actual physical endpoint.

### 3.2 Composition with upstream and downstream links

* **Upstream (`QuietPool`) and `Tight` (`src/Uniform2754ChainThreeTight.lean:38`):**
  `imageRate` and `imageSupport` match `QuietPool` by `rfl`. Moreover,
  `QuietPeak.peakAt b S` is definitionally equal (`rfl`) to `Tight.peak b S`, so
  dividing `imageRateAligned` by `2^(alignedStart j)` yields
  `imageRate (j.val + 1) (imageSupport hj s k u T) ≤ 2^(alignedStart j - (j.val + 1) + near s) * exactRate (alignedStart j) (nearSupport hj s k u T)`
  with matching weights (`massAt (j.val + 1) E = imageRate (j.val + 1) E * 2^46`).
* **Downstream seam note (trimmed subrow `S ⊆ nearSupport` vs full `nearSupport`):**
  In [FirstUse §3](Uniform2754WorkerThreeFirstUse.md) ("Use the same bounds after
  trimming, even when actual idle is smaller"), the nominal unfiltered bound on
  `nearSupport` suffices. However, for the [Gone §2](ThreeGridGone.md) subrow
  comparison `peak t E ≤ 2^g · peak b S` (bounding `E = S.image (nearImage j s T S₀)`
  against the *trimmed subrow's* own `peakAt b S` rather than `peakAt b S₀`),
  `imagePeak`, `imageRateLe`, and `imageRateAligned` should add a sub-support
  argument `(S : Finset Seed) (hS : S ⊆ nearSupport hj s k u T)`. Their existing
  proof via `peakBack hb _ S` and `stepBitInj` already applies verbatim under
  `hS`.

### 3.3 Disguised-conclusion check

* None. Zero density or injectivity assumptions appear in the premises; key-fiber
  collapse is derived from `stepSiteInj` (`2` is invertible mod `2049`),
  `stepBitInj` (forced outward turn at `c`), and `imageBitLate` (agreement of
  source and encoded turns after `c`).

---

## 4. `Uniform2754ChainThreeNamedAverage` (`d8a71900181a3951d2bdf10fcb851e651318ff62`)

All declarations live in namespace
`Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierEncode`.

```lean
theorem openingSplit (Nm : Finset (Fin n)) (Rf : Fin n → Lane → ℚ) (d : Fin n → ℚ)
    (S : Fin n → Finset Seed) (c : Fin n → Account) (s : ℕ) (a : Lanes n) :
    Named.opening Nm Rf d S c s a =
      (∏ i ∈ Nm, Named.debit Nm Rf d S c s i (a i)) *
        ∏ i ∈ Nmᶜ, Named.debit Nm Rf d S c s i (a i)

theorem namedAvg {Y : Type} [Fintype Y] (Nm : Finset (Fin n)) (Rf : Y → Fin n → Lane → ℚ)
    (d : Y → Fin n → ℚ) (S : Y → Fin n → Finset Seed) (C : Y → Fin n → Account) (s : ℕ)
    (H : Fin n → Bool) (w : Lanes n → ℚ) (r0 : Fin n → Lane → ℚ)
    (same : ∀ y, ∀ i ∉ Nm, Named.debit Nm (Rf y) (d y) (S y) (C y) s i = r0 i) :
    avg (fun y => ∑ a ∈ startSet H, Named.opening Nm (Rf y) (d y) (S y) (C y) s a * w a) =
      ∑ a ∈ startSet H, avg (fun y => ∏ i ∈ Nm, Named.debit Nm (Rf y) (d y) (S y) (C y) s i (a i)) *
        ((∏ i ∈ Nmᶜ, r0 i (a i)) * w a)

theorem namedRateAvg {m : ℕ} (hm : m ≤ 46) (Nm : Finset (Fin n)) (Rf : Tape → Fin n → Lane → ℚ)
    (d : Tape → Fin n → ℚ) (S : Tape → Fin n → Finset Seed) (C : Tape → Fin n → Account)
    (H : Fin n → Bool) (s : ℕ) (L : ℕ → Rolling.Step) (r0 : (Fin m → Bool) → Fin n → Lane → ℚ)
    (sameHead : ∀ p y, ∀ i ∉ Nm, Named.debit Nm (Rf (joinHead p y)) (d (joinHead p y))
      (S (joinHead p y)) (C (joinHead p y)) s i = r0 p i) :
    namedRate Nm Rf d S C H s L = ...

theorem rcutRateLe {m : ℕ} (hm : m ≤ 46) (Nm : Finset (Fin n)) (Rf : Tape → Fin n → Lane → ℚ)
    (d : Tape → Fin n → ℚ) (S : Tape → Fin n → Finset Seed) (C : Tape → Fin n → Account)
    (H : Fin n → Bool) (s : ℕ) (L : ℕ → Rolling.Step) (cut : Bool)
    (r0 : (Fin m → Bool) → Fin n → Lane → ℚ)
    (sameHead : ∀ p y, ∀ i ∉ Nm, Named.debit Nm (Rf (joinHead p y)) (d (joinHead p y))
      (S (joinHead p y)) (C (joinHead p y)) s i = r0 p i)
    (G : (Fin m → Bool) → Lanes n → (Fin (46-m) → Bool) → ℚ)
    (le : ∀ p, ∀ a ∈ startSet H, ∀ y, ∏ i ∈ Nm, Named.debit Nm (Rf (joinHead p y))
      (d (joinHead p y)) (S (joinHead p y)) (C (joinHead p y)) s i (a i) ≤ G p a y)
    (wnn : ∀ p, ∀ a ∈ startSet H, 0 ≤ (∏ i ∈ Nmᶜ, r0 p i (a i)) *
      ((Colors.scale (census a):ℚ) * SuffixBound.cutTable L (cutCount cut Nm a) s (census a))) :
    rcutRate Nm Rf d S C H s L cut ≤
      avg (fun p : Fin m → Bool => ∑ a ∈ startSet H, avg (fun y => G p a y) *
        ((∏ i ∈ Nmᶜ, r0 p i (a i)) *
          ((Colors.scale (census a):ℚ) * SuffixBound.cutTable L (cutCount cut Nm a) s (census a))))
```

(`namedRateHead`, `namedRateLe`, and `openingAvgLe` use the exact same
`joinHead p y : Tape` split as `namedRateAvg` and `rcutRateLe`.)

### 4.1 `openingSplit` and `namedAvg`: PASS

* `openingSplit` has zero propositional premises, and `namedAvg` is parametric in
  any finite index type `Y`.
* When `Y := Fin (46 - alignedStart j) → Bool` is wired to `Tape` via
  **`Opening.append p y`** (at fixed chronological head
  `p : Fin (alignedStart j) → Bool`), `TargetAverage.headPrefix`
  (`src/Uniform2754ChainThreeTargetAverage.lean:115`) proves
  `samePrefix (alignedStart j) (append p y) (append p y')`, so every non-named
  label `i ∉ Nm` in an actual trimmed/tightened physical pool satisfies `same`
  with `r0 i := Named.debit Nm … (append p (fun _ => false)) … s i`, and both
  sides evaluate to strictly positive charges on reachable profiles.

### 4.2 Why `namedRateAvg`, `namedRateLe`, `openingAvgLe`, and `rcutRateLe` FAIL satisfiability on physical pools for `m < 46`

`Tape` (`src/Uniform2754ChainRepairCoins.lean:22`) is `Fin 46 → Bool`, and
chronological turn `t < 46` is indexed **from the top down** by
`Coins.bitAt (a : Tape) (t : ℕ) := a ⟨45 - t, _⟩`
(`src/Uniform2754ChainRepairRewind.lean:16`, matching
`turnTape x i = Event.turn x (45 - i.val)` and `swapEnds` on indices `0, 1` =
dates `45, 44`):

* In `TargetBits.lean:37` and `TargetAverage.lean:71`, `Opening.append p q`
  reverses the head index (`if h : 45 - i.val < d then p ⟨45 - i.val, h⟩ else q ⟨i.val, _⟩`)
  so that `Coins.bitAt (append p q) t = p ⟨t, ht⟩` for `t < d` (`TargetBits.first`).
* `Opening.joinHead` (`TargetAverage.lean:77`,
  `if h : i.val < m then p ⟨i.val, h⟩ else y ⟨i.val - m, _⟩`) does **not**
  reverse `45 - i.val`; in `TargetAverage.chargeLeSplit` (`line 199`) it splits
  an already-chronological `HeadBits` vector *inside* `append (joinHead a y) q`.
* `NamedAverage.lean` (`lines 85–185`) instead applies `joinHead p y` **directly
  at `e = 46` as a `Tape`**. Therefore, for `p : Fin m → Bool` and
  `y : Fin (46 - m) → Bool`:
  * `Coins.bitAt (joinHead p y) t = p ⟨45 - t, _⟩` for **`46 - m ≤ t ≤ 45`**
    (so `p` fixes the **last `m` chronological turns at the end of the game**,
    starting with the two terminal bonus bits at `t = 45, 44`);
  * `Coins.bitAt (joinHead p y) t = y ⟨45 - t - m, _⟩` for **`0 ≤ t ≤ 45 - m`**
    (so the inner averaged variable `y` varies the **chronological head**, and in
    particular **`Coins.bitAt (joinHead p y) 0 = y ⟨45 - m, _⟩` for every
    `m ≤ 45`**!).

Consequently, although `sameHead` is abstractly satisfiable by `Tape`-constant
dummy functions (or at the degenerate `m = 46` where `Fin 0 → Bool` has size `1`
and performs no continuation averaging), **no nontrivial split `m ≤ 45` (such as
the intended `m = alignedStart j = 12` of [FirstUse §3](Uniform2754WorkerThreeFirstUse.md))
satisfies `sameHead` on the actual physical pools:**

* Evaluating `sameHead p y i hi` at `Lane.none` forces
  `((S (joinHead p y) i).card : ℚ) = r0 p i .none` (independent of `y`) for
  every `i ∉ Nm`, and on active lanes forces `Idle.debit` to be independent of
  `y`.
* **Concrete physical counterexample 1 (aligned cell `j = 11, s = 12, k = 0, u = 0`, any `m ≤ 45`, including `m = 12`):**
  Let `i₀ ∉ Nm` be an ordinary non-role helper whose profile trace `V i₀` is the
  12-step trace of `(x.1 = 0, prefix12 = 0b100000000001)` against
  `T₀ = fun _ => false` (`visit = True` at `d = 0`, no visits or sends on
  `d = 1..11`). Fix `p := fun _ => false : Fin m → Bool`.
  * For `y₀ := fun _ => false` (`T₀ = joinHead p y₀`, `bitAt T₀ 0..11 = false`),
    any seed in `OwnerCode.lanes 0 0` (`x.1 < 16`) visiting `Sibling T₀ 0 = 1`
    at `d = 0` must have `x.1 = 0` and `bitAt x.2 0 = true`; the unique valid
    12-bit prefix `0b100000000001` lands at `(2048 * 1 + 1) % 2049 = 0 = (goal 0 T₀).site 12`.
    Thus the hot trimmed support (`lit i₀ = true`) has `|S T₀ i₀| = 2^34`
    (`debit = 2^34 > 0` on `.none` and `.a`), and the cold trimmed support
    (`lit i₀ = false`) has `|S' T₀ i₀| = 0`.
  * Flipping only `y₁ ⟨45 - m, _⟩ := true` (`T₁ = joinHead p y₁`, **same `p`**,
    `bitAt T₁ 0 = true`, `bitAt T₁ 1..45 = false`) moves `Sibling T₁ 0` to `0`
    (forcing `x.1 = 0, bitAt x.2 0 = false`, so `(play x).site 12 ∈ [0, 2048)`)
    and moves `(goal 0 T₁).site 12` to `2048 % 2049 = 2048`. Hence the hot
    trimmed support becomes empty (`|S T₁ i₀| = 0`, `debit = 0` on all lanes),
    while the cold trimmed support jumps to `|S' T₁ i₀| = 2^34` (via `prefix12 = 0`),
    refuting `sameHead` in both hot and cold branches for every `m ≤ 45`.
* **Concrete physical counterexample 2 (unaligned cell `j = 8, s = 12, k = 0, u = 0` of [ThreeQuiet2752](ThreeQuiet2752.md), inserted carrier `i = 0 ∉ Nm`, any `m ≤ 36`, including `m = 12`):**
  On the `Project.Holds` witness of `scripts/ThreeQuiet2752.py` at
  `T₀ = fun _ => false`, `Holds.inRow` gives `|S T₀ 0| = 2^36 > 0` with
  `(V 0 ⟨9, _⟩).visit = True` (carrier child at `d = 9` is `1 = Sibling T₀ 9`).
  Flipping `bitAt T₁ 9 = true` (`T₁ ⟨36, _⟩ = y₁ ⟨36 - m, _⟩ = true`, same `p`)
  leaves `force 0 0 8 T₁` on `0..9` unchanged (carrier child at `d = 9` is still
  `1`) while moving `Sibling T₁ 9` to `0`, so `S T₁ 0 = ∅` (`|S T₁ 0| = 0`),
  again refuting `sameHead`.

### 4.3 Exact repair, binder/weight composition with `RPool.price`, and disguised-conclusion check

* **2-identifier repair:** In `src/Uniform2754ChainThreeNamedAverage.lean:85–185`,
  open `(append headInner)` in place of `(joinHead headSplit)` and replace every
  `joinHead p y` by `append p y` and `headSplit hm` by `headInner hm`. Then `p : Fin m → Bool`
  is the true chronological head (`bitAt (append p y) t = p ⟨t, ht⟩` for `t < m`)
  and `y : Fin (46 - m) → Bool` is the chronological continuation (`t ≥ m`), so
  at `m = alignedStart j` (`4 ≤ m ≤ 28`), `TargetAverage.headPrefix` makes
  `sameHead` hold for every non-named label of every actual physical pool. (For
  the two-stage `b = 8` restart split with `m < 8`, split `p : Fin 8 → Bool`
  further via `joinHead a u` *inside* `append (joinHead a u) y`, matching
  `TargetAverage.chargeLeSplit`.)
* **Composition with `RPool.price` and `namedRate` (binders and weights):**
  Once `joinHead` is replaced by `append`, `rcutRateLe` composes directly with
  `RPool.price` (`src/Uniform2754ChainThreeNamedRevisedBins.lean:199`) and
  `rcutRate` (`line 59`): the LHS `rcutRate Nm Rf d S C H s L cut`, lane domain
  `startSet H`, opening product `Named.opening`, and suffix weight
  `(Colors.scale (census a) : ℚ) * SuffixBound.cutTable L (cutCount cut Nm a) s (census a)`
  match `NamedRevisedBins` by `rfl` (and `namedRateLe` matches `namedRate` in
  `src/Uniform2754ChainThreeNamedBins.lean:40` with weight
  `rescale (rolled L) s a` by `rfl`).
* **Disguised-conclusion check:**
  None. `le` bounds only the 3-role named product
  `∏ i ∈ Nm, Named.debit … s i (a i) ≤ G p a y` at fixed `(p, a, y)` (satisfied
  reflexively by `G :=` that product), while the theorem performs the Fubini
  head/continuation split and factors `(∏ i ∈ Nmᶜ, r0 p i (a i)) * w a` outside
  the inner continuation mean `avg_y (G p a y)`—preserving the mean of the joint
  3-role product rather than a product of marginal means.
