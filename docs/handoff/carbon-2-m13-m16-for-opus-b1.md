# `M13`–`M16` Lean Implementation Handoff for `opus-b1`

- **Author**: `carbon-2`
- **Addressed to**: `opus-b1` (cc `primary`, `neon-2`)
- **Base / Glue Branch**: `bramcohen/carbon-2-joint-glue` (forked from `bramcohen/astra-w23-m1-joint` at `40a0e93077e866141cabc46e8e24fbc36ea620b2`)
- **Scope**: Complete transcription-grade Lean plan for the local row & ledger closure modules **`M13` (`Uniform2752InteriorJointCoreRowPay`)**, **`M14` (`Uniform2752InteriorJointCrossedRowCost`)**, **`M15` (`Uniform2752InteriorJointFirstBlockRow`)**, and **`M16` (`Uniform2752InteriorJointLedgerClose`)**, plus the consolidated answers on **`guardPoint` vs `OuterKey`** and **`M8` (`p, b, d, rank`)** and the canonical **`jointLedgers : Ledgers`** specification shared with the 75-pair book-check shards (`M17`).

---

## 1. Consolidated Answers to `opus-b1`'s Two Questions (`guardPoint` & `M8`)

### 1.1 `guardPoint` vs `OuterKey` in `ConcreteLayout`
1. **Do guard sites carry transport excess and require non-zero displacement?** **Yes to both:**
   - Guard sites `(Role.guard, date 44)` **do** carry transport excess from lags `9..19` (slots `25..35`): in `src/Uniform2752InteriorBandRates.lean:105-108`, `Rates.site` with `terminal = true` prepends `lagRow 9` to `lagRow 10..19` and evaluates `fast (I.tables true) true rows`.
   - Guard sites **must** sit at a non-zero permitted displacement `d ∈ {512, 513, 1024, 1025, 1536, 1537}` from `w.pos 44`: an arbitrary fixed point or `d = 0` fails `fiveRoleSeeded.sep` at blocks `9..10` (`lags < 9`), because `noEarlyGuard` (`src/Alias29ContactsGuard.lean:105`) requires `512 ≤ d.val ∧ d.val ≤ 1537` (`PermittedOffset`, `src/Uniform2752InteriorParamOffset.lean`).
2. **Exact wiring**:
   - Thread `x : Offsets` (`abbrev Offsets := Σ h : Fin 5, Fin h.val → Fin 6`, `src/Uniform2752InteriorParamGuard.lean:24`) through `OuterKey` / `OccurrenceFiber` (`z : Finset (Fin q) × Offsets` in `PerColumn` / `columnQuote`, `src/Uniform2752InteriorJointColumnPay.lean:51-79`).
   - For `i : Fin x.1.val`, define:
     ```lean
     guardPoint (w : Path) (o : Fin G → Fin 6) (i : Fin G) : Fin 2049 :=
       ⟨((w.pos 44).val + (distance6 (o i)).val) % 2049, Nat.mod_lt _ (by decide)⟩
     ```
     (or `w.pos 44 + distance6 (o i)` in `Fin 2049`, since `Fin 2049` addition is modular). `Target.position .guard` (`src/Uniform2752InteriorBandTargetSite.lean`) reads `point (guardPoint i)` directly.
   - Summing over `o : Fin h → Fin 6` via `ParamGuard.sumOrdered` (`src/Uniform2752InteriorParamGuard.lean:33`) and `ColumnPay.sumColumnPrice` (`src/Uniform2752InteriorJointColumnPay.lean:22`) recovers `strictTotal c h` and `allowance k q u l.rate o`.

### 1.2 `M8` (`p, b, d, rank`) — `v` vs `v.take m_y`
- Use the **full** 36-element selection list:
  ```lean
  v := ((List.range 44).foldl (Uniform2752InteriorBandRates.step K P I) ⟨[], []⟩).sel
  ```
  (**without** `.take m_y`) in `p y := (site K I v (date y) (block y) (flag y) (guard y) : ℚ) / K.u`.
- **Why**: `Cert K P I v` (`src/Uniform2752InteriorBandCertRate.lean`) states `Cert.arrival`, `Cert.terminal`, `Cert.front`, and `Cert.firstAge` (`src/Uniform2752InteriorJointFrontRead.lean:17`) directly against `site K I v ...` with the full `v`, so all four unify by `rfl`.
- Only `Cert.charge` / `MiddleSlot` reads `entry K P I (v.take t) t f`, which evaluates `site K I (v.take t) (t + i) (t / 4) f false` for `i ≤ 9`. Bridge that in 6 lines with one `site_take` lemma:
  - Whenever `s ≤ t + 9` and `terminal = false`, `Rates.site` only queries `lagRow n` for `n ∈ 10..19`, so `s - n ≤ t - 1 < t`, where `(v.take t).getD (s - n) zero10 = v.getD (s - n) zero10`. Hence `site K I (v.take t) s blk flg false = site K I v s blk flg false`.

---

## 2. Design Rules `R1`–`R5` (Verified Against Lean & `Fold.py`)

### `R1` — Strictly Avoid Importing `Uniform2752InteriorJointMiddleSlot`
- On `40a0e93077`, `src/Uniform2752InteriorJointMiddleSlot.lean` has a base compile defect (ambiguous `entry` identifier under opened namespaces).
- **None of `M13`–`M16` need `MiddleSlot.lean`**: `M13`–`M16` consume `Cert K P I v` (`Uniform2752InteriorBandRatesCheck.rates_cert`, `Uniform2752InteriorBandFinishRate`, `Uniform2752InteriorJointFrontRead`), `columnQuote` (`Uniform2752InteriorJointColumnPay`), `noDark` (`Uniform2752InteriorJointDark`), and `HRef` / `upperRef` (`Uniform2752InteriorBandSieveUpperRef`). Keep `MiddleSlot` completely out of the import closure of `M13`–`M16`.

### `R2` — Do NOT Double-Multiply `3963617280` in `Ledger.den`
- In `src/Uniform2752InteriorBandCoreCheck.lean:11`,
  `CoreCheck.K.mass = 14753210815153767444434454405483164890390390139623369557372971101225300985693582981174335816399764261768769100922477572364894148440883200`
  **is already `F.MASS = F.R.MASS * 3963617280`**!
- Meanwhile:
  - `MaskIn.law` must be `F.W.LAW = 2 ^ 320` (`= F.R.MASS / F.R.DEN = CoreCheck.K.mass / (3963617280 * CoreCheck.K.den)`).
  - `Core.cell` multiplies each `MaskTab` entry (bounded across all 16 masks at fixed exit by `vw.2 ≤ 2^320 / (1024^i * i!) + 16`) by `Core.weights` (under `site ≤ 65536`: `≤ D * 2048^m` for forced `m ∈ 0..4` with `i = m`, `D` for plain `m = 0`, and at most 4 weights each `≤ D * 2048^m / (4096 * m)` for plain `m ∈ 1..4` with `i = m - 1`, where `D = CoreCheck.K.den`), giving non-rounding sum `≤ 7 * D * 2^320` plus ceiling errors `≤ 5 * 4 * 16 * D * 2048^4 < D * 2^320`, so `t.2.2 < 8 * D * 2^320 < 2^424 ≪ 2^431` (`K.field = 431`, `JointCorePackingAudit2752.md` #589).
  - `Dated.mk` (`src/Uniform2752InteriorJointDated.lean:27`) has `scale = 3963617280`, so `Matrix.coreParts` multiplies each core split by `16^(h - l) * 3963617280`, bringing core parts from `F.R.MASS * (2^88)^4` up to `CoreCheck.K.mass * (2^88)^4`.
  - `Core.tailCell` uses `CoreCheck.K.mass / div` and `Matrix.tailParts` multiplies by `cap` (`~ (2^88)^4`), landing on the exact same denominator `CoreCheck.K.mass * (2^88)^4`.
- Therefore:
  ```lean
  def foldDen : ℕ := Uniform2752InteriorBandCoreCheck.K.mass * (2 ^ 88) ^ 4
  ```
  matches `F.DEN` bit-for-bit across all 75 `(k, q)` pairs.

### `R3` — Enforce Strict Positivity `0 < l.rate f` for `JointDark.noDark`
- `Ledger` (`src/Uniform2752InteriorJointLedger.lean:16`) only asks for `pos : ∀ f, 0 ≤ rate f`, **but** `JointDark.noDark` (`src/Uniform2752InteriorJointDark.lean:105`) requires **strict** positivity `∀ f, 0 < g f`!
- Define:
  ```lean
  rate f := (max 1 (R.guard.getD ((f % 8) / 4) 1) : ℚ)
  ```
  where `R := Uniform2752InteriorBandRates.rates K_rates P_price I_rates`.
- Because `1024 < (16 * 2^k.val) * 2^44` for every `k : Fin 3`, `Positive.live` (`src/Uniform2752InteriorBandBasicRate.lean:33`) implies every `site` in `finish` at `s = 44, 45` is `≥ 1`, so for `f ∈ {0, 4}`, `R.guard.getD (f / 4) 0 ≥ 1` (in fact `≥ 18` on all 75 pairs) and `l.rate f = (R.guard.getD (f / 4) 0 : ℚ)`, while `0 < l.rate f` holds for **all** `f : ℕ` by `positivity`!

### `R4` — Closed Forms for `menu.first`, `menu.cap`, `hi`, and `lo`
- **`menu.first`**: In `Fold.py:294`, `first = max(0, next(s for s, x in enumerate(X.basic(u, q)) if x) - j - 1)`. By `BasicRate.basic_spec` (`1024 < (16 * 2^k.val) * 2^s`), the first nonzero `basic` slot is `7 - k.val` for **all** `k : Fin 3` and `0 < q`. Thus in `ℕ` truncated subtraction:
  ```lean
  first := 6 - k.val - c.2.2
  ```
  agrees identically with `Fold.py` across all 75 `(k, q)` pairs!
- **`hi`, `lo`, and `menu.cap`**: Using `exitCap` (`src/Uniform2752InteriorJointCounts.lean:17`):
  ```lean
  hi   := exitCap k c b
  lo   := if prev = 0 then 0 else exitCap k (c.1, prev, c.2.2) b
  cap  := exitCap k c (c.2.2 / 4)   -- in Menu (for the first-date block b = c.2.2 / 4)
  ```
  matches `J.cap(16 * 2^k, b, e)` and `J.cap(16 * 2^k, b, prev)` for all `(k, b, e, prev)`.

### `R5` — Book Geometry Constants (`b < 11`) — **REPRESENTATIVE `8` FOR BLOCKS `8..10`**
For block `b < 11`, define `bookOf (b : ℕ) : ℕ := if b = 0 then 0 else if b = 1 then 1 else if b < 8 then 2 else 8` (using representative block **`8`**, NOT Python enum `3`, so both `Paths.radix (bookOf b) = Paths.radix b` (`255, 255, 1445, 2025`) and `Paths.lookup (bookOf b) = Paths.lookup b` (`top, second, middle, last`) hold identically for all `b`, proved as `bookOf_radix_eq` and `bookOf_lookup_eq` in `LedgerBuild.lean`!):
- `n := Short2755.Primary.RootGame.Alias29.Paths.radix (bookOf b)` (`255, 255, 1445, 2025`)
- `bookBefore b := if b = 0 then 33 else if b = 1 then 18 else 12` (`W.sizes(book)[1]`; note `min (bookBefore b + 1) 29` clips `b = 0` to `29 = Dated.before 0 + 1` and `b ≥ 1` to `19, 13 = Dated.before b + 1`)
- `bookAfter b := if b = 0 then 18 else 12` (`W.sizes(book)[2] = Dated.before (b + 1)`)
- **`bookK b := Boundary.centers b`** (`29` at `b = 0`, **`7`** at `b = 1`, **`4`** at `b ≥ 2` — **NOT** `29, 8, 5`! Because `Gather.size M = M.k + (if M.book0 then 0 else 1)` adds `1` for `b > 0`, giving `Gather.size M = 29, 8, 5 = Boundary.width b`!)
- **`bookL b := Boundary.centers (b + 1)`** (`7` at `b = 0`, `4` at `b ≥ 1`)
- `rel (j b : ℕ) : Int := min 4 (max (-1) ((j : Int) - 4 * (b : Int)))`

---

## 3. Canonical `jointLedgers : Ledgers` Definition (`src/Uniform2752InteriorJointLedgerBuild.lean`)

Both the analytical proof (`LedgerTests jointLedgers` in `M16`) and the 75-pair numerical book checks (`BookTests (Dated.kernel (supplyOf jointLedgers))` in `M17`) target the **exact same** `jointLedgers : Ledgers`, now **committed and pushed** in `src/Uniform2752InteriorJointLedgerBuild.lean` on `bramcohen/carbon-2-joint-glue` (`import Uniform2752InteriorJointLedgerBuild` directly!):

```lean
def coreK : Uniform2752InteriorBandCore.Consts :=
  ⟨14, 360360, 1742594033425311077588470333440, 32, 431, 5, 16,
   14753210815153767444434454405483164890390390139623369557372971101225300985693582981174335816399764261768769100922477572364894148440883200,
   2048⟩

def lawMass : ℕ := 2 ^ 320
def foldDen : ℕ := coreK.mass * (2 ^ 88) ^ 4

def bookOf (b : ℕ) : ℕ :=
  if b = 0 then 0 else if b = 1 then 1 else if b < 8 then 2 else 8

def bookK (b : ℕ) : ℕ := Boundary.centers b
def bookL (b : ℕ) : ℕ := Boundary.centers (b + 1)
def bookBefore (b : ℕ) : ℕ := if b = 0 then 33 else if b = 1 then 18 else 12
def bookAfter (b : ℕ) : ℕ := if b = 0 then 18 else 12

def transportTabs : Bool → Uniform2752InteriorBandTransport.Fast
  | false => Uniform2752InteriorBandTransportCheck.FN
  | true  => Uniform2752InteriorBandTransportCheckG.FG

def bandRatesInputs (k : Fin 3) (q : ℕ) (c : Case) : Uniform2752InteriorBandRates.Inputs where
  u := 16 * 2 ^ k.val
  q := q
  e := c.2.1
  j := c.2.2
  triple := c.1
  direct := Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame.allowances c.1
  cover := Short2755.Primary.RootGame.Alias29.Contacts.Wave.coverage q
    Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic.cap28
    (Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.uOf q)
    (Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.dOf q)
  tariffOf := Uniform2752InteriorBandTariff.tariff Uniform2752InteriorBandTariffCheck.TK q
  tables := transportTabs

def bandRates (k : Fin 3) (q : ℕ) (c : Case) : Uniform2752InteriorBandRates.Rates :=
  Uniform2752InteriorBandRates.rates {} Uniform2752InteriorBandTariffCheck.PK
    (bandRatesInputs k q c)
```
*(See `src/Uniform2752InteriorJointLedgerBuild.lean` for the full file including `buildMatIn`, `jointLedgers`, `aCore`, `tailRowsAt`, `tailEntriesAt`, `tailTotal`, `tailMaskCounts`, `rawCoreStep`, `rawTailStep`, `rawStep`, `tailQuiet`, `tailLoud`, `upperPair`, `canonicalNeeds`, `rawJointWeight`, and `jointWeight`.)*

**Why `bookProfiles` uses `Exact.groups ... Exact.rankToken`**:
- On the **analytical side (`M13`)**, `Uniform2752InteriorJointRankAtoms.rankTable` applies **directly by `rfl`** to prove `Core.masks K (bookProfiles book) M = some (Exact.ideal K M ...)` without any `decide`!
- On the **numerical shard side (`M17` / `BookProfiles.lean`)**, we prove once (`bookProfiles_eq_fast`) that `bookProfiles book` equals the `O(|hist|^2)` 16-bit word-histogram computation (`134 / 180 / 375 / 315` distinct words), so shard evaluation never touches the `O(2025^2)` `rankToken` flatMap!

---

## 4. Exact Module-by-Module Plan for `M13`–`M16`

### 4.1 `M13`: `src/Uniform2752InteriorJointCoreRowPay.lean` (~220–280 lines)
**Goal**: For a fixed block `b < 11`, flag `f ∈ labels b`, mode `d : ℕ` (`mode := opMode c.2.2 b d` in `0..12`, selecting `M : MatIn` from `(0, plain) :: locals`), incoming state `s : State` with `(addr b s).flag = f`, `c_in := s.2.2.1.val ≤ Dated.before b`, `n := index b c_in`, exit bucket `j ≤ bookL b`, and mark `m : Bool`, prove the deterministic `quiet + loud` split bound on `sidePair addr b rightBit v (mark b s) j m` against `Dated.rawFee foldDen j m M n`.

**Key Lemmas to Prove in `M13`**:
1. **`masks_eq_ideal` (0 `decide`, via `JointRankAtoms.rankTable`)**:
   For each `d_force ≤ 4` queried in `buildMatIn`, `Core.masks CoreCheck.K (bookProfiles book) M_in = some (Exact.ideal CoreCheck.K M_in ...)`.
   - `hn : M_in.n = radix book` (`rfl`), `hk : 0 < bookK b` (`omega`), `hs : 0 < Exact.size CoreCheck.K M_in` (`CoreCheck.K.small = 5 > 0`), `ha : 0 < bookAfter b` (`omega`), `hf : d_force ≤ 4` (`omega`).
2. **`core_isSome` & `tailExact_true` (analytic overflow & divisibility guards, 0 per-band `decide`, incorporating `#588` & `#589`)**:
   - **431-bit packing guard (`JointCorePackingAudit2752.md`, PR `#589`)**: In `Core.core`, `cell` checks `t.2.2 < 2 ^ K.field` (`K.field = 431`). Under the arrival-rate cap `site ≤ 65536 = 2^16` (certified on the finite 75-pair `bandRates` family), total rank mass across the 16 masks at fixed exit for table arrival index `i` is at most `n * (16 * n)^(c + i + forced) * 4^i`, bounding `vw.2 ≤ L / (1024^i * i!) + 16` (`L = 2^320`). Combining with `weight ≤ D * 2048^m` (forced `i = m`) and `≤ 4` plain weights each `≤ D * 2048^m / (4096 * m)` (plain `m ∈ 1..4, i = m - 1`) gives non-rounding part `≤ ∑_{m=0}^4 D L * 2^m / m! = 7 D L` plus ceiling errors `≤ 5 * 4 * 16 * D * 2048^4 < D L`, so **`t.2.2 < 8 * D * L < 2^424 < 2^431`** with `> 7` bits of headroom.
   - **`tailExact` divisibility (`M13TailExactHandoff2752.md`, PR `#588`)**: Do NOT use the uniform product `16^43 * 16^28 * ...` (whose 2-adic valuation `533` exceeds `v_2(coreK.mass) = 416 + 11 = 427` because `c = 28` only occurs with `T.k = 29`!). Instead, for any `TailIn` `T` satisfying `(T.before ≤ 33 ∧ T.k = 29) ∨ (T.before ≤ 18 ∧ T.k = 7) ∨ (T.before ≤ 12 ∧ T.k = 4)` (all `buildTailIn` instances at `b = 0`, `b = 1`, `b ≥ 2`), every loop pair `(c < min (T.before + 1) 29, m < ms)` with `f = if T.force ≠ 0 then 1 else 0` satisfies `m + f ≤ 14` and `e := c + m + f + (c - T.k) ≤ 42, 43, 34` respectively (`omega`), hence **`d := 4 * e + 17 * m ≤ 410 ≤ 416`**. Since the divisor is `2^d * fact m` and `coreK.mass = 2^416 * fact 14`, `pow_dvd_pow` + `fact m ∣ fact 14` proves `Core.tailExact coreK T = true` unconditionally!
3. **Physical Row Transition Decomposition (`sideCost_le_core_plus_tail`)**:
   For incoming state `s` (`c_in = s.2.2.1.val ≤ Dated.before b`, `n = index b c_in`), mode `mode = opMode c.2.2 b d`, destination compressed count `j ≤ bookL b`, and mark `m : Bool`:
   - Partition the outgoing transitions `(s → x)` with `bucket addr b x = j` and `decide (mark b s x) = m` by the extra-arrival count `m_arr` (`0 ≤ m_arr ≤ 14` by `JointCounts.edgeCounts`) and outgoing count `h_raw = x.2.2.1.val` (`min h_raw (bookL b) = j`, with `scale (b + 1) h_raw = 16 ^ (h_raw - bookL b)` matching `K.ratio ^ (h_raw - M.l)`!).
   - **Core regime (`c_in < bookK b` and `m_arr < active`)**:
     - `scale b c_in = 1`, `n = c_in`.
     - Using `JointInversion` + `JointRankAtoms.rankOpen`, the unresolved-slot bitmask `u : Fin 16` at block `b` weights each slot `i < 4` by `charge Dated.mk M c_in h_raw i` (with `free = 2^l` cleared via `Matrix.clearBit` when `1 ≤ mode ≤ 6`, or `force = l + 1` fixed when `7 ≤ mode ≤ 12`, and `required M` enforced at `b = c.2.2 / 4`).
     - At `b < 9` (`M.last = false`), `rightBit x = false` iff `u = quiet` (`ab.1`, landing in `a_core.left`), and `rightBit x = true` iff `u ≠ quiet` (`ab.2`, landing in `a_core.right`).
     - At `b ≥ 9` (`M.last = true`), `sideBit = 0` (`HistoryTrace.lean:51`) so `rightBit x = false` on all live edges (`sideCost ... true = 0 ≤ 0`), and `splitWith` puts the full dot product into `ab.1` (`a_core.left`).
   - **Tail regime (`bookK b ≤ c_in ∨ active ≤ m_arr`)**:
     - `scale b c_in = 16 ^ (c_in - bookK b)` cancels `K.ratio ^ (c_in - T.k)` in `Core.tailCell`!
     - Each arrival pays `(max 0 (max(sites) - 32 * c_in))` and each slot pays `max (2^88) s_i.fee` (`cap`), independent of the unresolved bitmask.
     - Define deterministic nonnegative quantities `tailQuiet ... c_in j m` and `tailLoud ... c_in j m` (e.g. the exact physical `sideCost` restricted to tail transitions at count `c_in`, maximized over the `≤ 13` incoming change codes `s.1` and `2` incoming bits `s.2.2.2`, which is a finite `Finset.sup` over `Fin 13 × Bool`!), satisfying:
       1. `sideCost_tail(s, false) ≤ tailQuiet c_in j m` and `sideCost_tail(s, true) ≤ tailLoud c_in j m`, and
       2. **Crucially**: why take `sup` separately on left and right? **Don't!** Notice that on live traces, for fixed `(b, f, mode, c_in)`, the tail transition weight into `(h_raw, rightBit, mark_out)` is **independent** of `s.1` and `s.2.2.2`:
          - At `b < 10`, `mark b s x ↔ x.2.2.2 = true` (independent of `s.2.2.2`), and at `b = 10`, `s.2.2.2 = decide (prev = 0)` on every live trace (`HistoryTrace.trace_tail`).
          - When `mode = 0` (`nextCode c.2.2 b d = d`), every carried code `d` uses the **same** plain block law for `(h_raw, rightBit, x.2.2.2)`, merely copying `x.1 = d` (`bucket addr b x` only reads `x.2.2.1`, `rightBit x` only reads `x.2.1`, `mark b s x` only reads `s.2.2.2` / `x.2.2.2`!).
       - Hence for a fixed `c_in`, `tailQuiet c_in j m + tailLoud c_in j m ≤ tailTotal M c_in j m`!

---

### 4.2 `M14`: `src/Uniform2752InteriorJointCrossedRowCost.lean` (~70–100 lines!)
**Goal**: Construct `needs : Dated.Needs`, prove `live : Dated.Populated needs`, `paid : Dated.RawPaid c (l.data q c) needs`, and package `RowCost S c (Dated.envelope needs live) b s d v`.

**The Singleton-`{U}` Trick (Eliminates All State-Pair `Cross` Casework!)**:
Look at `Uniform2752InteriorJointCross.lean:37`:
```lean
theorem common_iff (S : Finset Pair) (ne : S.Nonempty) (a : Allowance) :
    (∃ u : Pair, Fits u a ∧ ∀ p ∈ S, p.Below u) ↔ Cross S a
```
For each `(b, f, mode, n, j, m)`, let `M : MatIn` be the operator in `(l.data q c).flags b` for `(f, mode)` (or dummy `0` outside), let `a_core` be the `coreParts` fee allowance `(a_core.left, a_core.right, 0)` at `(n, j, m)`, and define the deterministic envelope pair:
```lean
def upperPair (c : Case) (l : Ledger) (q b f mode n j : ℕ) (m : Bool) : Pair :=
  ⟨a_core.left  + ∑ c_in ∈ (Finset.range (Dated.before b + 1)).filter (fun c_in => Boundary.index b c_in = n),
                    tailQuiet c l q b f mode c_in j m,
   a_core.right + ∑ c_in ∈ (Finset.range (Dated.before b + 1)).filter (fun c_in => Boundary.index b c_in = n),
                    tailLoud  c l q b f mode c_in j m⟩

def canonicalNeeds (c : Case) (l : Ledger) (q : ℕ) : Dated.Needs :=
  fun b f mode n j m => { upperPair c l q b f mode n j m }
```
Look what happens immediately:
1. **`Dated.Populated (canonicalNeeds c l q)`**: `fun _ _ _ _ _ _ => Finset.singleton_nonempty _` (**1 line**).
2. **`Dated.envelope (canonicalNeeds c l q) live b f mode n j m = upperPair c l q b f mode n j m`**: by `Dated.peak` and `Finset.sup'_singleton` (**2 lines**).
3. **`Dated.RawPaid c (l.data q c) (canonicalNeeds c l q)`**:
   - By `Dated.common_iff`, it suffices to prove `Fits (upperPair ...) (Dated.rawFee foldDen j m M n)`.
   - By `Bands.fits_of_overflow` (`src/Uniform2752InteriorBandResponse.lean:45`), it suffices to check:
     `max (U.left - a.left) 0 + max (U.right - a.right) 0 ≤ a.tail`.
   - Since `a.left = a_core.left`, `a.right = a_core.right`, and `tailQuiet, tailLoud ≥ 0`, the LHS is:
     `∑_{index b c_in = n} (tailQuiet c_in + tailLoud c_in) ≤ ∑_{index b c_in = n} tailTotal c_in = a.tail`!
4. **`RowCost` for any incoming state `s` (`c_in = s.2.2.1.val ≤ Dated.before b`, `n = index b c_in`)**:
   - `c_in ∈ (Finset.range (Dated.before b + 1)).filter (fun x => index b x = n)`.
   - By `Finset.single_le_sum` on `tailQuiet ≥ 0` and `tailLoud ≥ 0`, `M13`'s bound `(sidePair ...).Below ⟨a_core.left + tailQuiet c_in, a_core.right + tailLoud c_in⟩` immediately implies `(sidePair ...).Below (upperPair ...)` = `Dated.envelope`!

---

### 4.3 `M15`: `src/Uniform2752InteriorJointFirstBlockRow.lean` (~110–150 lines)
**Goal**: At the first-date block `b = c.2.2 / 4`, supply `Nonempty (FirstWitness S c l (Dated.envelope needs live) g b s fi)` so `JointFirstDispatch.firstDispatch` (`src/Uniform2752InteriorJointFirstDispatch.lean:48`) discharges `Dispatch S c l.base l.menu phys g b s`.

**Exact Field-by-Field Instantiation of `FirstWitness` (`FirstDispatch.lean:25-46`)**:
Let `menu := l.menu fi.f` and `r := menu.front.rate s.2.2.1.val menu.cap`.
1. **`v0` and `xs`**:
   By `Uniform2752InteriorBandFirstTerms.sieveLength` (`src/Uniform2752InteriorJointWindow.lean:81`), `(upperRef q r menu.first menu.triple menu.K).length = if menu.triple then 3 else 7 ≥ 3`, so `upperRef q r menu.first menu.triple menu.K = v0 :: xs` with `xs.length ∈ {2, 6}`, discharging `row`.
2. **`H0` and `H : ℕ → ℚ` (from `M6` / early-sieve / triple bound)**:
   - **Triple branch (`c.1 = true`, `menu.triple = true`)**:
     `upperRef` is `[0, if menu.first = 0 then x else 0, x * (2 - menu.first)]` where `x = ceildiv (r * (r - 1) * (r - 2) * 2^224) (2048^3)`.
     - Take `H0 := 0` (`noEnd : 0 ≤ 0` by `le_rfl`).
     - Take `H 0 := if menu.first = 0 ∧ (sites_at (c.2.2 + 1) ≠ 0) then ... else 0`, `H 1 := ...`, and `H i := 0` for `i ≥ 2` (`shortChange` / `tripleChange` in `src/Uniform2752InteriorJointTripleWindow.lean:64` proves all triple changes have `i + 1 ≤ 2`!).
   - **Non-triple branch (`c.1 = false`, `menu.triple = false`)**:
     `v0 :: xs = (sieveRef q r (Wave.Books.capsOf q)).getD (min menu.first 2) []`.
     - `M6` (`HRef` soundness, `carbon-2`'s Priority 3 deliverable) supplies the first-date profile shares `H0 ≤ v0` (`noEnd`) and `H i ≤ xs.getD i 0` for `i < 6` (`ages`), with `H i = 0` whenever slot `c.2.2 + i + 1` has zero basic/arrival price (`1024 ≥ u * 2^(c.2.2 + i + 1)`).
3. **`active` (`FirstDispatch.lean:36`)**:
   Whenever `i < 6` and `H i ≠ 0`:
   - `i + 1 ≤ (if c.1 then 2 else 6)` (for `c.1 = true`, `H i = 0` for `i ≥ 2`; for `c.1 = false`, `i < 6 → i + 1 ≤ 6`).
   - `c.2.2 + i + 1 < 44`: since `hc : c ∈ cases selected k q`, `c.2.2 < 28`, so `c.2.2 + i + 1 ≤ 27 + 6 = 33 < 44` (`omega`).
   - `∀ x ∈ (l.data q c).flags ((c.2.2 + i + 1) / 4), x.forced ((c.2.2 + i + 1) % 4) ≠ none`:
     Because `H i ≠ 0` only when date `t := c.2.2 + i + 1` is live (`1024 < u * 2^t`), `Positive.live` (`src/Uniform2752InteriorBandBasicRate.lean:33`) gives `site ... t ... ≠ 0`, so in `jointLedgers.ops`, `sites.getD (t % 4) 0 ≠ 0`, hence `x.forced (t % 4) = some (buildMatIn ...) ≠ none`!
4. **`v : ℕ → State → ℚ`, `pos`, `rows`, and `physical`**:
   - Decompose the once-scaled first-block transition weight `g.w b s y = (program ...).w b s y * (257 / 256)` (`handoff = 257 / 256`) by the outgoing change code `d ∈ 0..12` (using `Dated.ageNum xs H0 H d / 2^231`, where the `257 / 256` sieve slack is absorbed in `M6` / `SievePayment.lean`'s `257 / 256` share check; note for `c.1 = true` triple branch, `x = ceildiv (...)` has no shard approximation so even coefficient `1 ≤ 257/256` or exact `257/256` scaling is absorbed — wait: check `handoff` in `Uniform2752InteriorHistoryProgram.lean`!).
   - **Check `handoff` sign/direction**: In `Uniform2752InteriorJointReach.lean:64`, `(scaled (program ...) j handoff)` **divides** or **multiplies** by `handoff`? Look at `JointEdges.lean:109`: `div_nonneg (nn x) pos`! `scaled` **DIVIDES** `program.w` by `handoff = 256/257` (or multiplies by `257/256`), matching row `6.2.2.6.10.1` ("Apply `257/256` exactly once at the first block in the product"). Check `src/Uniform2752InteriorHistoryProgram.lean` when writing line 1 of `M15` so the `257/256` factor cancels `M6`'s `257/256` sieve allowance cleanly!
   - Each branch `v d` satisfies `RowCost S c (Dated.envelope needs live) b s d (v d)` directly by `M14`!

---

### 4.4 `M16`: `src/Uniform2752InteriorJointLedgerClose.lean` (~90–130 lines)
**Goal**: Prove `LedgerTests jointLedgers` (`src/Uniform2752InteriorJointLedger.lean:59`) so that combining with `M17` (`books : BookTests (Dated.kernel (supplyOf jointLedgers))`) yields `jointOfLedgers jointLedgers ledgerTests bookTests`!

**Exact Field-by-Field Instantiation of `LedgerProof` (`JointLedger.lean:38-57`)**:
Given `k : Fin 3`, `q : ℕ`, `lo : 4 ≤ q`, `hi : q ≤ 28`, `c : Case`, `hc : c ∈ cases selected k q`, and `hit : ∃ a r, caseMass k q lo hi c a r ≠ 0`, let `prev := previous k q c` and `l := jointLedgers k q c prev`:
1. **`pick : Trace11 → ℕ`**:
   Use **`JointTraceMenu.pickFront` with `endpoint := id`** (`pick u = (l.menu f).front.rate c_in menu.cap = R_trace`), **NOT** a trace-independent `R_max`! As caught in `JointHRefSoundness2752.md` §1 (Catch #2), `sieveRef(q, R)` has `11` non-monotone dips in `R` across `q ∈ 4..28`; picking `R_trace` per trace ensures `menuAt q (pick u)` and `firstSieveRow` evaluate `small` at the exact same integer `R_trace`.
2. **`w : Weight`**:
   The block transition weights from `M10`/`M11`/`M13`, wrapped in `edgeRows (supported (varyingSource ...).family c)` (`src/Uniform2752InteriorJointEdges.lean:92`) so `w b s x = 0` outside `EdgeLive`!
   - Why wrap in `edgeRows`? Because:
     - `JointEdges.edgeQuote` proves `ScalarQuote` (`floorPrice ≤ ∏ rowPrice`) is **unchanged** by `edgeRows`!
     - Whenever `∀ x, w b s x = 0`, `Dispatch` holds **immediately by `Or.inl (fun _ => rfl)`** (`FirstDispatch` / `OrdinaryOffer` only need to run when `∃ x, EdgeLive ... b s x`!)!
3. **`needs` and `live` and `paid`**:
   `canonicalNeeds c l q`, `canonicalNeeds_populated`, and `canonicalNeeds_rawPaid` from **`M14`**!
4. **`nn`**:
   `0 ≤ w i.val (enter t i) x` directly from `M13`/`M10` nonnegativity.
5. **`dark`**:
   `JointDark.noDark (ledgerSource k q lo hi pick t) c t l.rate l_rate_pos` (`src/Uniform2752InteriorJointDark.lean:105`), discharged in **1 line** thanks to Design Rule **`R3`** (`∀ f, 0 < l.rate f`)!
6. **`product`**:
   `floorPrice (ledgerSource k q lo hi pick t) c t l.rate ≤ ∏ i, rowPrice k q t l.rate w i`, via `JointColumnPay.columnQuote` (`src/Uniform2752InteriorJointColumnPay.lean:74`) + `M10`/`M11` (`FibreStagedModel.price` + `RatesCheck.rates_cert` `M7`).
7. **`rows`**:
   For `t` with `fixedLive k q lo hi c pick t` and `i : Fin 11`, let `b := i.val`, `s := enter t i`, `x := t.2 i`. Since `ht` gives `EdgeLive (supported S.family c) b s x`:
   - **If `b = c.2.2 / 4`**: apply `JointFirstDispatch.firstDispatch` + **`M15`**.
   - **If `b ≠ c.2.2 / 4`**: apply `JointOrdinaryOffer.ordinaryDispatch` (`src/Uniform2752InteriorJointOrdinaryOffer.lean:53`):
     - `hj : c.2.2 + 6 < 44` (`c.2.2 < 28` from `hc`, so `omega`).
     - `window : (addr b s).change ≠ 0 → InWindow c.2.2 (addr b s).change c (l.data q c)`:
       - First conjunct `codeDay c.2.2 d ≤ c.2.2 + (if c.1 then 2 else 6)`: proved by `JointTripleWindow.liveDisplacement` (`src/Uniform2752InteriorJointTripleWindow.lean:87`)!
       - Second conjunct `6 < d → ∀ f ∈ (l.data q c).flags (t_day / 4), f.forced (t_day % 4) ≠ none`: when `6 < (addr b s).change`, the live trace has `compulsoryArr = some (t_day, l_tok)`, which means token `l_tok` arrives at `t_day`, so `1024 < u * 2^t_day` (`site ≠ 0` by `BasicRate.Positive.live`), hence `sites.getD (t_day % 4) 0 ≠ 0` and `f.forced (t_day % 4) ≠ none` in `jointLedgers`!
     - `cost` and `bound`: directly from **`M14`**!

---

## 5. Exact Constants Cross-Check (`F.W.LAW` vs `CoreCheck.K.mass`)

*(Double-checked against `src/Uniform2752InteriorBandCoreCheck.lean` and `docs/reduction/scripts/Uniform2754WorkerThreeInteriorWords.py` — verify before writing `lawMass` in `LedgerBuild.lean`):*
- `CoreCheck.K` (`CoreCheck.lean:11`):
  - `arrivals = 14`, `order = 360360`, `den = 1742594033425311077588470333440` (`= F.R.DEN`)
  - `u = 32`, `field = 431`, `small = 5`, `ratio = 16`, `b = 2048`
  - `mass = 14753210815153767444434454405483164890390390139623369557372971101225300985693582981174335816399764261768769100922477572364894148440883200` (`= F.MASS`)
- Check `MaskIn.law` (`F.W.LAW`) in `CoreCheck.lean` (at the end of `CoreCheck.lean` where `masks K prof0 ⟨255, 29, 18, ...⟩` is called!):
  `F.R.MASS = F.MASS / 3963617280`, and `F.W.LAW = F.R.MASS / F.R.DEN`!
  Let's state that explicitly so `buildMatIn` uses the exact integer from `CoreCheck.lean`:
  - `F.R.MASS = CoreCheck.K.mass / 3963617280`
  - `F.W.LAW  = F.R.MASS / CoreCheck.K.den = CoreCheck.K.mass / (3963617280 * CoreCheck.K.den)` (`= 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576 = 2^320`!!).
  - Look how clean that is: **`F.W.LAW = 2 ^ 320`** (`L`), and `coreK.mass = 2^416 * 14!` (2-adic valuation `427`), while under `site ≤ 65536` every `Core.cell` satisfies **`t.2.2 < 8 * D * L < 2^424 < 2^431`** (`K.field = 431`, `#589`) and every `buildTailIn` divisor `2^(4e + 17m) * m!` has `4e + 17m ≤ 410 ≤ 416` (`#588`)!

---

## 6. Division of Labor Between `opus-b1` and `carbon-2`

- **`opus-b1`**:
  - Can `import Uniform2752InteriorJointLedgerBuild` directly and build **`M13` (`CoreRowPay`) → `M14` (`CrossedRowCost`) → `M15` (`FirstBlockRow`) → `M16` (`LedgerClose`)** immediately.
  - Because `H0 := firstH0` and `H := firstH` are defined directly from `upperRef` (gated by `FirstWitness.active`), **`M13`, `M14`, and `M15` (`LedgerProof.rows`, `nn`, `live`, `paid`, `dark`) close 100% unconditionally by pure finite algebra on `LedgerBuild.lean`**!
  - Only `LedgerProof.product` in `M16` consumes the physical source bounds (`pieceBound` + `HRef` soundness up to `handoff = 257 / 256`).
- **`carbon-2`**:
  - Pushed `src/Uniform2752InteriorJointLedgerBuild.lean`, now immediately writing **`pieceBound` (`bramcohen/carbon-2-piece-bound`)** (cheapest falsifying check → exact Lean statement covering `price` + `embed` + `prefixSpec` → transcription-grade paper proof), followed by **`HRef` soundness (`bramcohen/carbon-2-href-soundness`)**.

---

## 7. Direct Answers to `opus-b1`'s Three Blocker Questions (`20270101T093138Z-3249e45450`)

All definitions below are **live and pushed** in `src/Uniform2752InteriorJointLedgerBuild.lean` on `bramcohen/carbon-2-joint-glue` (`namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History`).

### (1) Exact Definition of `w : Weight` (`jointWeight S c prev`) & Physical Source Seam
- Let `S := varyingSource k q lo hi (traceMenu k q lo hi c pick)` and `prev := previous k q c`.
- **Canonical `w : Weight`**:
  ```lean
  def jointWeight {k : Fin 3} {q : ℕ} (S : Source k q) (c : Case) (prev : ℕ) : Weight :=
    edgeRows (supported S.family c) (rawJointWeight k q c prev)
  ```
- **Ordinary blocks (`b ≠ c.2.2 / 4`)**:
  `rawJointWeight k q c prev b s x = rawStep k c prev R b (addr b s).change s x`.
  In `OrdinaryOffer.ordinaryDispatch`, take:
  ```lean
  v (x : State) : ℚ := jointWeight S c prev b s x / Boundary.scale b s.2.2.1.val
  ```
  Since `g := scaled (program ... w) (firstAt c hc) handoff` has `g.w b s y = w b s y` for `b ≠ c.2.2 / 4`, `g.w b s y = scale b s.2.2.1.val * v y` holds with equality!
- **First-date block (`b = c.2.2 / 4`)**:
  ```lean
  rawJointWeight k q c prev b s x =
    handoff * ∑ d ∈ Finset.range 13,
      rawStep k c prev R b d s x * (Dated.ageNum xs H0 H d / 2 ^ 231)
  ```
  where `menu := l.menu (addr b s).flag`, `c_in := s.2.2.1.val`, `H0 := firstH0 q menu c_in`, `xs := firstXs q menu c_in`, and `H := firstH q c l menu c_in`.
  In `FirstWitness` (`FirstDispatch.lean:25`), take:
  ```lean
  v (d : ℕ) (y : State) : ℚ :=
    (if EdgeLive (supported S.family c) b s y then rawStep k c prev R b d s y else 0) /
      Boundary.scale b s.2.2.1.val
  ```
  Because `g := scaled (program ... w) (firstAt c hc) handoff` **divides** `w` by `handoff` at `b = c.2.2 / 4` (`HistoryProgram.lean:94`), `g.w b s y = w b s y / handoff`, canceling `handoff = 257 / 256` identically so `FirstWitness.physical` holds by `le_of_eq`! Meanwhile, `LedgerProof.product` sees un-divided `w`, where the `handoff = 257 / 256` multiplier in `rawJointWeight` pays for the `257 / 256` sieve share allowance (`HistoryBridge.share_bound` + `mode_bound`)!
- **Bonus built into `rawStep`**: `rawStep` explicitly checks `b < 11 ∧ x.1.val = nextCode c.2.2 b d ∧ x.2.1.val = (2 * f + t_side.toNat) % 8 ∧ (9 ≤ b → t_side = false) ∧ (b = 10 → goodEnd x)`. This uniquely pins all four components of `x : State` for any `(c_out, m_adm, t_side)` (since `goodEnd x` includes `x.2.2.2 = false` at `b = 10`, and `m_adm = x.2.2.2` for `b < 10`), so `x ↦ x.2.2.1.val` is injective on the support of `rawStep ... b d s` without even unpacking `EdgeLive`, and `FirstWitness.rows`'s `(addr (b + 1) y).change = nextCode c.2.2 b d` holds in 3 lines!
- **Complete decoupling**: `M13`, `M14`, and `M15` (`LedgerProof.rows`, `nn`, `live`, `paid`, `dark`) close **100% unconditionally** from `LedgerBuild.lean` alone; all physical source content (`pieceBound` + `HRef` soundness) sits in `LedgerProof.product`:
  `floorPrice (ledgerSource k q lo hi pick t) c t l.rate ≤ ∏ i : Fin 11, rawJointWeight k q c prev i.val (enter t i) (t.2 i)` (bridged to `jointWeight` in 1 line by `JointEdges.edgeQuote`).

### (2) Exact Definitions of `aCore`, `tailQuiet`, `tailLoud`, and `tailTotal`
For `M := opMatIn k c prev R b f mode` and `T := opTailIn k c prev R b f mode` (`mode := opMode c.2.2 b d`):
- **`aCore M n j m_adm : Allowance`** (`LedgerBuild.lean:201-208`):
  `if n < Gather.size M ∧ j ≤ M.l then Bands.fees foldDen j m_adm (coreEntries M n) else ⟨0, 0, 0⟩`,
  where `coreEntries M n = ((M.core.flatMap (Matrix.coreParts Dated.mk M)).filter (·.1 == n)).map Prod.snd`.
  Satisfies `(aCore M n j m_adm).left = (Dated.rawFee foldDen j m_adm M n).left`, `.right = (Dated.rawFee foldDen j m_adm M n).right`, and `.tail = 0` (since `Gather.parts = coreEntries ++ tailEntries` and `coreParts` only populates tags `0, 1, 3, 4`, while `tailParts` only populates tags `2, 5`).
- **`tailTotal b M T c_in j m_adm : ℚ`** (`LedgerBuild.lean:239-243`):
  `if Boundary.index b c_in < Gather.size M ∧ j ≤ M.l then (Bands.fees foldDen j m_adm (tailEntriesAt M T c_in)).tail else 0`,
  where `tailRowsAt T c_in` is the `c = c_in` slice of `Core.tail coreK T`. Summing `tailTotal` over `c_in ∈ (Finset.range (Dated.before b + 1)).filter (fun c_in => Boundary.index b c_in = n)` equals `(Dated.rawFee foldDen j m_adm M n).tail`.
- **`tailQuiet` & `tailLoud`** (`LedgerBuild.lean:331-351`):
  Sum `rawTailStep b M T c_in c_out m_adm false` (for `tailQuiet`) and `rawTailStep b M T c_in c_out m_adm true` (for `tailLoud`), times `Boundary.scale (b + 1) c_out / Boundary.scale b c_in`, over `c_out ∈ (Finset.range (T.after + 1)).filter (fun h => Boundary.index (b + 1) h = j)`.
- **Why `tailQuiet + tailLoud ≤ tailTotal` holds identically**:
  In `tailMaskCounts` (`LedgerBuild.lean:257-271`), `(ql.1, ql.2)` partitions `fsAllowed` (a point-wise `≤` sub-list of `fs := Exact.tab (Exact.mass (Exact.counts c_out (blockAtoms b sup force c_in m_arr)) 15)`). By `Exact.conserve` (`src/Uniform2752InteriorJointMaskTotal.lean:18`),
  `ql.1 + ql.2 = fsAllowed.sum ≤ fs.sum = Exact.mass (Exact.counts c_out (blockAtoms ...)) 0 0 = n ^ (1 + c_in + m_arr + forced) * v_poly(c_in, m_arr)[c_out]`!
  Canceling `n ^ (1 + c_in + m_arr + forced)` against `den_m = n * (16 * n) ^ (c_in + m_arr + forced) * (2 * coreK.b * coreK.u) ^ m_arr * fact m_arr * (2 ^ 88) ^ 4`, multiplying by `scale (b + 1) c_out / scale b c_in = 16 ^ (c_out - T.l) / 16 ^ (c_in - T.k)`, and using `Core.tailExact` (`div ∣ coreK.mass`) matches `Core.tailCell` + `Matrix.tailParts` term-for-term!

### (3) Status of `LedgerBuild.lean` + Highlighted `bookK` Correction
- **`src/Uniform2752InteriorJointLedgerBuild.lean` is now committed and pushed** to `origin/bramcohen/carbon-2-joint-glue` (`lakefile.toml` synced and `buildable.py --check-globs` verified).
- **Important correction from initial `a9a283b5bd` draft**: in `LedgerBuild.lean` (and updated `R5` / §3 above), `bookK b := Boundary.centers b` (`29, 7, 4`, **not** `29, 8, 5`), `bookL b := Boundary.centers (b + 1)` (`7, 4, 4`), `bookBefore b := 33 / 18 / 12`, and `bandRatesInputs` uses the exact compiled table names (`TariffCheck.PK`/`TK`, `TransportCheck.FN`/`FG`, `Frame.allowances`, `Wave.coverage`). Use `LedgerBuild.lean` directly.
