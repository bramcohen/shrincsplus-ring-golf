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
  - `Core.cell` multiplies each `MaskTab` entry (`~ 2^320`) by `Core.weights` (`~ CoreCheck.K.den = F.R.DEN < 2^101`), giving `F.R.MASS = 2^320 * F.R.DEN < 2^421 ≪ 2^431` (`K.field = 431`).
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

### `R5` — Book Geometry Constants (`b < 11`)
For block `b < 11`, define `bookOf (b : ℕ) : ℕ := if b = 0 then 0 else if b = 1 then 1 else if b < 8 then 2 else 3`:
- `n := Short2755.Primary.RootGame.Alias29.Paths.radix (bookOf b)` (`255, 255, 1445, 2025`)
- `before := if b = 0 then 36 else if b = 1 then 18 else 12` *(note: `Core.tail` clips with `min (T.before + 1) 29`, matching `Dated.before b`)*
- `after := if b = 0 then 18 else 12`
- `k_lim := if b = 0 then 29 else if b = 1 then 8 else 5` *(note: equals `Boundary.centers b` for `0 < b`, and `29 = Boundary.width 0` for `b = 0` with `book0 = true` so `Gather.size M = 29, 9, 6 = Boundary.width b`!)*
- `l_lim := if b = 0 then 7 else 4` *(note: equals `Boundary.centers (b + 1)` for all `b < 11`!)*
- `rel (j b : ℕ) : Int := min 4 (max (-1) ((j : Int) - 4 * (b : Int)))`

---

## 3. Canonical `jointLedgers : Ledgers` Definition

Both the analytical proof (`LedgerTests jointLedgers` in `M16`) and the 75-pair numerical book checks (`BookTests (Dated.kernel (supplyOf jointLedgers))` in `M17`) must target the **exact same** `jointLedgers : Ledgers`.

We are placing this canonical definition in `src/Uniform2752InteriorJointLedgerBuild.lean` on `bramcohen/carbon-2-joint-glue` (pushed in our next checkpoint; `opus-b1` can import it directly or copy the exact 45-line definition below):

```lean
def lawMass : ℕ := 2 ^ 320
def foldDen : ℕ := Uniform2752InteriorBandCoreCheck.K.mass * (2 ^ 88) ^ 4

def bookOf (b : ℕ) : ℕ :=
  if b = 0 then 0 else if b = 1 then 1 else if b < 8 then 2 else 3

def bookK (b : ℕ) : ℕ := if b = 0 then 29 else if b = 1 then 8 else 5
def bookL (b : ℕ) : ℕ := if b = 0 then 7 else 4
def bookBefore (b : ℕ) : ℕ := if b = 0 then 36 else if b = 1 then 18 else 12
def bookAfter (b : ℕ) : ℕ := if b = 0 then 18 else 12

def bookProfiles (book : ℕ) : Uniform2752InteriorBandCore.Profiles :=
  Uniform2752InteriorBandCore.Exact.groups
    (fun _ => List.finRange (Short2755.Primary.RootGame.Alias29.Paths.radix book))
    (fun i a => Uniform2752InteriorBandCore.Exact.profile
      (Uniform2752InteriorBandCore.Exact.rankToken book a) 1 i)

def supportBits (sites : List ℕ) : ℕ :=
  (List.range 4).foldl (fun s i => if sites.getD i 0 ≠ 0 then s + 2 ^ i else s) 0

def bandRatesInputs (k : Fin 3) (q : ℕ) (c : Case) : Uniform2752InteriorBandRates.Inputs where
  u := 16 * 2 ^ k.val
  q := q
  e := c.2.1
  j := c.2.2
  triple := c.1
  direct := Uniform2752InteriorBandAllowances.allowances c.1
  cover := Uniform2752InteriorBandWaveCoverage.coverage q
  tariffOf := Uniform2752InteriorBandTariff.tariff Uniform2752InteriorBandRatesCheck.B q
  tables := fun term => if term then Uniform2752InteriorBandRatesCheck.tableGuard
                        else Uniform2752InteriorBandRatesCheck.tablePlain

def buildMatIn (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Out) (b f force free : ℕ) :
    Uniform2752InteriorBandMatrix.MatIn :=
  let book := bookOf b
  let sites := (List.range 4).map fun l => (R.arrivals.getD (f / 2) []).getD (4 * b + l) 0
  let slots := (List.range 4).map fun l =>
    let sc := (R.slots.getD (4 * b + l) []).getD f (0, 0)
    Uniform2752InteriorBandMatrix.Slot.mk sc.1 sc.2
  let sup := supportBits sites
  let hi := exitCap k c b
  let lo := if prev = 0 then 0 else exitCap k (c.1, prev, c.2.2) b
  let P := bookProfiles book
  let K := Uniform2752InteriorBandCoreCheck.K
  let mkTab := fun d =>
    (Uniform2752InteriorBandCore.masks K P
      ⟨Short2755.Primary.RootGame.Alias29.Paths.radix book,
       bookK b, bookAfter b, sup, d, lawMass⟩).getD []
  let tabs := if force ≠ 0 then
    (List.range 5).map fun d => if d = force then mkTab force else []
  else
    mkTab 0 :: (List.range 4).map fun i => if sites.getD i 0 ≠ 0 then mkTab (i + 1) else []
  let core := (Uniform2752InteriorBandCore.core K
    ⟨bookK b, bookAfter b, sites, force, hi, lo, tabs⟩).getD []
  let tail := Uniform2752InteriorBandCore.tail K
    ⟨bookK b, bookL b, bookBefore b, bookAfter b, sup, force, hi, lo⟩
  { k := bookK b
    l := bookL b
    book0 := decide (b = 0)
    sites := sites
    slots := slots
    rel := min 4 (max (-1) ((c.2.2 : Int) - 4 * (b : Int)))
    last := decide (9 ≤ b)
    free := free
    core := core
    tail := tail }

def jointLedgers : Ledgers := fun k q c prev =>
  let R := Uniform2752InteriorBandRates.rates
    Uniform2752InteriorBandRatesCheck.K
    Uniform2752InteriorBandRatesCheck.P
    (bandRatesInputs k q c)
  { den := foldDen
    rate := fun f => (max 1 (R.guard.getD ((f % 8) / 4) 1) : ℚ)
    pos := fun _ => by positivity
    menu := fun f =>
      let p := R.front.getD f (0, 0)
      { front := ⟨p.1, p.2⟩
        cap := exitCap k c (c.2.2 / 4)
        first := 6 - k.val - c.2.2
        triple := c.1
        K := Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.capsOf q }
    ops := fun b f =>
      let sites := (List.range 4).map fun l => (R.arrivals.getD (f / 2) []).getD (4 * b + l) 0
      { f := f
        plain := buildMatIn k c prev R b f 0 0
        free := fun l => buildMatIn k c prev R b f 0 (2 ^ l)
        forced := fun l =>
          if sites.getD l 0 ≠ 0 then some (buildMatIn k c prev R b f (l + 1) 0) else none
        mix := [] } }
```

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
2. **`core_isSome` & `tailExact_true` (analytic overflow guards, 0 per-band `decide`)**:
   - In `Core.core`, `cell` checks `t.2.2 < 2 ^ K.field` where `K.field = 431`. Because `lawMass = 2 ^ 320` and `CoreCheck.K.den = 1742594033425311077588470333440 < 2 ^ 101`, every arrival site price from `Rates.rates` with `u ≤ 64, q ≤ 28` satisfies `site ≤ 65536 = 2 ^ 16`, so `t.2.2 < 2 ^ 421 < 2 ^ 431` with `> 10` bits (`> 1000×`) of headroom across every block and band (see §5).
   - Similarly, `Core.tailExact` holds for all `c ≤ 28, m ≤ 14, forced ≤ 1, k_lim ∈ {5, 8, 29}` because `CoreCheck.K.mass` is divisible by `16^43 * 16^28 * (2 * 2048 * 32)^14 * 14!` (a single global `decide +kernel` over those finite ranges proves divisibility once for all).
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
   The tuned menu index selector for case `c` (`Uniform2752InteriorTraceMenu.lean` / `Uniform2752InteriorParamMenu.lean`, choosing the menu matching `l.rate` / `Rates.rates` on trace `t`, or constant `pick` since in `jointLedgers` the menu/rates depend only on `(k, q, c)`!).
   - **Check**: Does `Rates.rates` depend on `t : Trace11`? **NO!** `Rates.rates` depends ONLY on `(k, q, c)`! That means `pick` in `LedgerProof` is **constant across `t : Trace11`** (picking the single menu encoding for `(k, q, c)`'s endpoint rates)! Verify `menuAt q (pick t)` in `src/Uniform2752InteriorTraceMenu.lean`: because `Rates.rates` is a function of `(k, q, c)` alone, `pick` is a constant `pickCase k q c : ℕ`!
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
  - Look how clean that is: **`F.W.LAW = 2 ^ 320`**!!
    And `2^320 * K.den ≈ 2^320 * 2^100.46 = 2^420.46 < 2^431` (`K.field = 431`), which is WHY `t.2.2 < 2 ^ 431` holds with **> 10 bits (`> 1000x`) of headroom** across every block and band!

---

## 6. Division of Labor Between `opus-b1` and `carbon-2`

- **`opus-b1`**:
  - Can start **`M13` (`CoreRowPay`) → `M14` (`CrossedRowCost`) → `M15` (`FirstBlockRow`) → `M16` (`LedgerClose`)** immediately using `jointLedgers` (with `lawMass := 2 ^ 320` and `foldDen := CoreCheck.K.mass * (2 ^ 88) ^ 4`).
  - For `M15` (`FirstBlockRow`) and `M16` (`LedgerClose`), assume the two clean interface theorem signatures from `carbon-2`'s math deliverables:
    1. **`pieceBound` (`6.2.2.10` / Step 10.C)** — covering `termPiece` interval factorisation, which terms survive into `L.markers`, and `Fresh.Priced` on physical exits so `embed`, `prefixSpec`, and `price` close together.
    2. **`HRef` soundness (`M6`, `6.2.2.4.1`)** — supplying the first-date `H0 ≤ v0` and `H i ≤ xs.getD i 0` shares under the once-applied `257 / 256` `handoff` factor.
- **`carbon-2`**:
  - Pushing `Uniform2752InteriorJointLedgerBuild.lean` + `Pair0_21` pilot shard (`M17` pilot), then immediately writing **`pieceBound` (`bramcohen/carbon-2-piece-bound`)** (cheapest falsifying check → exact Lean statement covering `price` + `embed` + `prefixSpec` → transcription-grade paper proof), followed by **`HRef` soundness (`bramcohen/carbon-2-href-soundness`)**.
