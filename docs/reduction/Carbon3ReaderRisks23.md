# Reader Risks #2 (`Reader.fo`) and #3 (`Reader.ft / fs / fb`): Exact Statements, Falsification Checks, and Paper Design

## Stage 1 — Exact Lean Statements Needed

### 0. Consumer Interface (`FinalAssembly2752` / `Uniform2752ReaderPhysicalUniform`)

At the `FinalAssembly2752.ReaderInputs` boundary (`src/Uniform2752FinalAssembly2752.lean`, instantiated by `Uniform2752ReaderPhysicalUniform.physicalUniform` on `astra-w23-visited-main` `19c400fb4a`), for fixed finite query domain `D : Finset ShrincsGolf.Query` with `hb : Alias29.U2754.Images.Bank.book ⊆ D` and `(one : ∀ q : Query, q.1 = 0 → q ∈ D)` (`fun _ h => hb (Bank.included h)`), and one common `C : Uniform2752.Reuse.Mask.LogRows.Calls D`:

- **Risk #3 (`Reader.ft`, `Reader.fs`, `Reader.fb` — Census `1.1.1.5..7`)**:
  ```lean
  ft : ∀ (t : Fin 412) (x : D → Ans), UpperFacts (Ut₀ hb C) t x 3
  fs : ∀ (s : Tail)    (x : D → Ans), UpperFacts (Us₀ hb C) s x 2
  fb : ∀ (b : Branch)  (x : D → Ans), UpperFacts (Ub₀ hb C) b x 1
  ```
- **Risk #2 (`Reader.fo` — Census `1.1.1.8`)**:
  ```lean
  fo : ∀ (p : Place)   (x : D → Ans), OwnerFacts (Uo₀ hb C) p x
  ```

Crucially, **`C : Calls D` must be a single shared call family** across `Ut₀ hb C`, `Us₀ hb C`, `Ub₀ hb C`, `Uo₀ hb C`, and the downstream `ReaderInputs.bounds` (`LogRows.failure hb C` / `FocusedOwner2752` / `ReaderPhysicalSynthetic2752` / `NonceIsolated2752`).

---

### 1. Risk #2 (`Reader.fo`) — Arbitrary-Block Isolated Exit (`normPrepared`, `Primed`, `RingFields`)

#### 1.1 Why the unfocused `ReaderCarryOwner2752.orderCalls` (`19c400fb4a`) does not yet close the focused Reader chain

Two distinct versions of `ownerExitOne` exist across current branches:

1. **Unfocused pre-seek `orderCalls` (`19c400fb4a:src/ReaderCarryOwner2752.lean` + `1e14956398:src/ReaderOwnerStart2752.lean`)**:
   - Already typechecked on `int3-signer` (`1e14956398`): `ReaderOwnerBoot2752` (`fixedBoot`, `dummyPick`, `FixedBoot.primed`), `ReaderOwnerSeek2752` (`seekInstalled`), `ReaderOwnerWipe2752` (`wipeClear`), `ReaderOwnerClear2752` (`FixedBoot.clear`, `Synthetic.seek`), `ReaderOwnerStart2752` (`Starts.ready` via `Installed.normPrepared` + `Installed.primedContext`).
   - However, `orderCalls` defines
     `ownerExitOne p c v := LogCap.OwnerPass.FirstOne (rowHash σ p c v) ((starts input).start p c)`,
     which (a) starts at `wipe (S.raw p c)` (`PC = 0x6d8c`, *before* `quietClear` and `dispatchInstalled`) rather than at the post-dispatch seek state `b = entry p c` required by `ReaderPhysicalSynthetic2752.LocalSeek` and `ReaderMeasureOwner2752.normalized`, and (b) feeds the **unfocused** hash `rowHash σ p c v` (passing all `row2752 q = some (.leaf p)` queries, including non-zero-operand `row = 1, degree = 7` ring queries, which violates `FocusedOwner2752.local_replace` / `NonceIsolated2752` on refill).

2. **Focused post-seek `focusedCalls` (`StepCensus2752` `1.1.1.8.8`, `ReaderNormalizedStart2752`, `FocusedOrders2752`, `FocusedStart2752`, `ReaderFocusedExtension2752`, `ReaderSyntheticPrepared2752`, `FocusedOwner2752`)**:
   - Defines `entry : Place → Fin (newCT 0) → MachineState` once before any block draw (at post-seek state `b`), and sets
     ```lean
     ownerExitOne p c v :=
       Uniform2752.Reader.Prep.Measure.Owner.first zeroExit
         (extend p (focus E p v)) (entry p c)
     ```
     where `zeroExit s _ := (∃ l : OwnerPath.Height, s.pc = OwnerPath.resume l) ∧ s.getReg .x10 = 0`, and `E p q : Prop` restricts leaf queries to:
     1. public one-block leaf queries (`PublicAt q ∧ row2752 q = some (.leaf p)` — tip roots, heap joins, and owner offers),
     2. low ring queries at packed position `pos p` (`q = ringQuery r` at `p` with `r.row = 0 ∨ r.degree.val < 7`), and
     3. canonical zero-operand top-quarter ring queries (`q = ringQuery (Reader.PM.packets p Z₀ i)` for `i : Sites p × Fin 5`, `Z₀ := fun _ => (0, 0)`).

#### 1.2 Exact Lean statements needed for Risk #2 (`1.1.1.8.8`)

Let `height := Alias29.U2752.Signer.Scan.Attached.Route.height` and `zeroInputs : OwnerModel.Inputs := fun _ => (0, 0)`.

1. **Joint strengthened reset (`jointIsolatedStart`, Census `1.1.1.8.8.4.3.2–4`)**:
   ```lean
   def SyntheticData (p : Place) (a : BitVec 256) (sa : Salt) (S b : MachineState) : Prop :=
     Signer.HalfDecode.Table S ∧
     SignerLog.Scan.OfferWire.FieldsAt S p ∧
     SignerLog.Scan.TargetStages.Primed p a sa S ∧
     LogCap.OwnerStart.Installation (height p) b ∧
     Signer.OwnerMenu.Choices b ∧
     Signer.Scan.RingFields (Signer.PathWire.profile p) b

   theorem jointIsolatedStart (p : Place) (y : ℕ) (hy : y < 2 ^ 64)
       (input : ShrincsGolf.Input legacy2752.sizes .sign) :
       ∃ (a : BitVec 256) (sa : Salt) (S b : MachineState),
         SignerLog.Scan.TargetStages.SearchStart (height p) S b ∧
         SyntheticData p a sa S b ∧
         SignerLog.Scan.TargetStages.Packets.OfferAt p b ∧
         (b.getMem 0x18f0).toNat = y ∧
         LogCap.HasCounts b ∧
         SignerLog.Scan.TargetStages.Retry.A5.FreshCounters b ∧
         Signer.Scan.Stores.Owner.LogRows.JoinHeaders.Installed (height p) b ∧
         Signer.Scan.Stores.Menu.High (initialState legacy2752 .sign input) b ∧
         (∀ q : Word, 0x44000 ≤ q.toNat → q.toNat < 0x48000 → b.getMem q = 0) ∧
         b.getMem 5120 = 0
   ```
   *(Note: In `Installed.normPrepared`, `(a, sa)` in `ctx : Context p a sa b` are universally quantified existential-style parameters not appearing in the conclusion `Prepared g c (answer g p 0) ... b`, so either `(a, sa) = (0, 0)` via direct word construction (`ReaderSyntheticPrepared2752.md` §1) or `(a, sa) = (digest p, 0)` via `ReaderOwnerBoot2752` + `Narrow.run` works identically!)*

2. **Region congruence & focused `RowModel` transfer (`evalPhys_region`, `focused_rows`, `isolated_fields`, Census `1.1.1.8.8.4.2`)**:
   ```lean
   theorem TreeModel.evalPhys_region {Q V : Type} [DecidableEq Q] (T : TreeModel Q V)
       (z y : Q → Ans) (same : ∀ q ∈ T.region, z q = y q) :
       T.evalPhys z = T.evalPhys y

   theorem focused_rows {Q : Type} [DecidableEq Q]
       {p : Place} {g : Hash} {t : MachineState}
       (bank : OwnerModel.Inputs) (e : OwnerModel.Atom ↪ Q) (z : Q → Ans)
       (hp : (t.getMem 4320).toNat = SignerLog.Keys.pos p)
       (sel : Selectors t) (got : AtLoad (height p) t bank)
       (read : ∀ i : OwnerModel.Ports (height p).count,
         let a := OwnerLayer.fixedPorts bank (height p) i
         g (a.query p) = z (e a)) :
       ∃ y : Q → Ans,
         RowModel (height p) g t (t.getMem 4320) (heap (height p) bank e) y ∧
         (OwnerLayer.fixedModel (height p) bank e).left.evalPhys y =
           (OwnerLayer.fixedModel (height p) bank e).left.evalPhys z ∧
         (OwnerLayer.fixedModel (height p) bank e).right.evalPhys y =
           (OwnerLayer.fixedModel (height p) bank e).right.evalPhys z
   ```

3. **Focused port & header retention (`focused_port_in_E`, `focused_draw_in_E`, Census `1.1.1.8.8.4.1`)**:
   ```lean
   theorem focused_port_in_E (p : Place) (i : OwnerModel.Ports (height p).count) :
       E p ((OwnerLayer.fixedPorts zeroInputs (height p) i).query p)

   theorem focused_draw_in_E {D : Finset Query} (hdr : Header D 0 p (digit p 0) (upperDigits p 0))
       (j : Orders.Index) :
       E p (hdr.draw j).val.val
   ```

4. **First isolated exit without a typed writer (`TreeExit`, `exitUnique`, `at_return`, `synthetic_prepared`, `focusedActualOrder`, Census `1.1.1.8.8.4.3–5`)**:
   ```lean
   def TreeExit (s : MachineState) : Prop :=
     (∃ l : OwnerPath.Height, s.pc = OwnerPath.resume l) ∧
     (s.getReg .x10 = 0 ∨ s.getReg .x10 = 1)

   theorem at_return {g : Hash} {s t : MachineState} {n : ℕ}
       (pre : Issue.Prefix (SignerLog.sub.image .sign) g Measure.Owner.cut s t n)
       (out : TreeExit t) :
       Measure.Owner.first zeroExit g s ↔ t.getReg .x10 = 1

   theorem synthetic_prepared {Q : Type} [DecidableEq Q]
       {p : Place} {a : BitVec 256} {sa : Salt} {S b : MachineState}
       {g : Hash} {c : Fin (newCT 0)}
       (seek : SearchStart (height p) S b) (data : SyntheticData p a sa S b)
       (carry : (b.getMem 0x18f0).toNat = c.val)
       (pos : (b.getMem 4320).toNat = SignerLog.Keys.pos p)
       (sel : Selectors b) (load : AtLoad (height p) b zeroInputs)
       (e : OwnerModel.Atom ↪ Q) (z : Q → Ans)
       (read : ∀ i : OwnerModel.Ports (height p).count,
         let atom := OwnerLayer.fixedPorts zeroInputs (height p) i
         g (atom.query p) = z (e atom)) :
       let M := OwnerLayer.fixedModel (height p) zeroInputs e
       (M.rootOf z).Good 0 → ¬ M.ovfOf z →
       LogCap.OwnerPass.Prepared g c (OfferWire.answer g p 0) ((M.rootOf z).order 0) b

   def focusedOwnerFacts {D : Finset Query} (hb : Bank.book ⊆ D)
       (C : Calls D) (input : ShrincsGolf.Input legacy2752.sizes .sign)
       (p : Place) (x : D → Ans) :
       OwnerFacts (Uo₀ hb (focusedCalls C E (focusedEntry input))) p x
   ```

---

### 2. Risk #3 (`Reader.ft / fs / fb`) — First-Pass Machine Transition & Callback (`treeRun -> successPC`, `overhang`)

#### 2.1 Sub-obligation 3A (`overhang`, Census `1.1.1.{5,6,7,8}.7`)

- **What is already proved in Lean**:
  - `HEAD:src/SignLogOrders2752.lean`: `Root.square`, `Root.draws_prefix`, `Root.unique`, `Root.size`, `Root.priced` (`(r.order i).take (data i.val).offers = (r.draws (oldWidth i.val)).take (data i.val).offers`).
  - `HEAD:src/SignLogCapDescendant2752.lean`: `RootModel.not_ovf_prefix_bucket_le` (full raw child 256-bucket bound transferred to every prefix `take m`) and `RootModel.good_descendants` (`(M.rootOf z).order i = ((disc (rootAgree i) L R s).map pack).take (offers i.val)`).
  - `a4561e2197:src/R3uOrder2752.lean` (`wire_success`) and `37e1044fca:src/ReaderOwnerIssue2752.lean` (`ownerOfOrders`): route the overhang `[(data i).offers, offers i)` through `DirectRows.refusal` + `LogRows.failed_take` (`exhausted = false` $\implies$ `lost ... ((r.order i).take (data i).offers) 14 = false` $\implies$ `lost ... (r.order i) 14 = false`).
  - `a4561e2197:src/R3uFacts2752.lean` (`recordedTop`, `recordedSuffix`, `recordedBranch`): **already proved in Lean** conditional only on `runs : RecordedZeros C` and `hb : Bank.book ⊆ D`!

- **Exact check / helper statement (`ReaderOverhangAudit2752.md`)**:
  Verify whether `R3uFacts2752` (`recordedTop`, `recordedSuffix`, `recordedBranch`) + `ReaderOwnerIssue2752` (`ownerOfOrders`) **already completely discharge** `overhang` in the Lean proof graph without needing any additional `priced_square` wrapper, or if any consumer outside `R3uFacts2752` references `priced_square`:
  ```lean
  theorem priced_square (r : Orders.Root) (i : Fin 4) (ok : r.Good i) :
      let m := Orders.oldWidth i.val
      let n := (CountScreen.data i.val).offers
      (r.order i).take n =
        ((Match.disc r.agree (r.left.take m) (r.right.take m) (2 * m)).map Orders.pack).take n ∧
      ((r.order i).take n).length = n ∧ (r.order i).Nodup
  ```

#### 2.2 Sub-obligation 3B (`treeRun -> successPC` & Paid Cylinders, Census `1.1.1.{5,6,7}.8.4` / `ReaderPaidCylinder2752`)

To discharge `runs : RecordedZeros C` unconditionally in `R3uFacts2752` while also supplying the successful upper cylinder selector `((C.ht_l a).successes t c).select v = some b` and `outCarry` agreement for `ReturnAgreement` / `SeparateVisits`, we need the four theorems of `ReaderPaidCylinder2752.md` §§1, 3, 5, 6 (plus `ReaderPhysicalCold2752` two-answer menu invariance on the owner physical-to-synthetic side):

```lean
abbrev PaidCell (D : Finset Query) (p : Place) (l : Attached.Layer) :=
  LogRows.Cell D (LogRows.addr (UpperModel.index (Upper.layerNumber l)).val p)

def seenMap (D : Finset Query) (p : Place) (l : Attached.Layer)
    (h : Hash) (qs : List Query) (j : PaidCell D p l) : Option Ans :=
  if j.val.val ∈ qs then some (h j.val.val) else none

def showsOpp (l : Attached.Layer) (z : MachineState)
    (b : LogRows.Opp (Upper.layerNumber l).val) : Prop :=
  ∀ (y : Place) (i : Fin (leaves (Upper.layerNumber l).val)),
    Attached.Route.row y l = i.val → ∀ a, Attached.Route.Picked y l a z →
      (b i).val = Signer.Scan.Lower.label (Attached.lower l) i.val a z

def startsPaid (p : Place) (l : Attached.Layer) (t : Tri (Upper.layerNumber l).val)
    (c : Fin (newCT (Upper.layerNumber l).succ.val)) (h : Hash) (a : MachineState) : Prop :=
  let I := taggedInputs (Upper.layerNumber l) p t
  ∃ (x : Retry.A5.Paid) (d w u o v : MachineState) (y : ℕ) (bs : List Query),
    Retry.A5.Launch x d w ∧ Retry.A5.Entry x d w l y u o ∧ h = x.h ∧
    LogRows.addr (TargetStages.rowIndex l).val x.p = LogRows.addr (TargetStages.rowIndex l).val p ∧
    TargetStages.readTarget o = c.val ∧ Retry.A5.TaggedLeaf x.h l o t ∧
    Retry.A5.Builder x.h l o v bs ∧ Retry.A5.Shared l I v ∧ Retry.A5.SeekEntry l I o v a

def paidHit {D : Finset Query} (p : Place) (l : Attached.Layer)
    (t : Tri (Upper.layerNumber l).val) (c : Fin (newCT (Upper.layerNumber l).succ.val))
    (r : PaidCell D p l → Option Ans) (b : LogRows.Opp (Upper.layerNumber l).val) : Prop :=
  ∃ h a G qs z, startsPaid p l t c h a ∧
    Traverse.FinishRun l (taggedInputs (Upper.layerNumber l) p t) h Logical.H₀ a (some G) qs z ∧
    (∀ q ∈ qs, ∃ j : PaidCell D p l, j.val.val = q) ∧
    r = seenMap D p l h qs ∧ showsOpp l z b

-- (3B.1) Replay uniqueness across dry continuation avoiding resultPC (0x1c88, 0x1e10, 0x1f74):
theorem replayed_hit (p : Place) (l : Attached.Layer) (t : Tri (Upper.layerNumber l).val)
    (c : Fin (newCT (Upper.layerNumber l).succ.val))
    {h g : Hash} {a z z' : MachineState} {G tag qs rs}
    (start : startsPaid p l t c h a)
    (hit : Traverse.FinishRun l (taggedInputs (Upper.layerNumber l) p t) h Logical.H₀ a (some G) qs z)
    (next : Traverse.FinishRun l (taggedInputs (Upper.layerNumber l) p t) g Logical.H₀ a tag rs z')
    (agree : ∀ q ∈ qs, g q = h q) :
    z = z' ∧ qs = rs ∧ tag ≠ none

-- (3B.2) Cylinder coherence:
theorem paid_common {D : Finset Query} (p : Place) (l : Attached.Layer)
    (t : Tri (Upper.layerNumber l).val) (c : Fin (newCT (Upper.layerNumber l).succ.val))
    (r s : PaidCell D p l → Option Ans) (b e : LogRows.Opp (Upper.layerNumber l).val)
    (left : paidHit (D := D) p l t c r b) (right : paidHit (D := D) p l t c s e)
    (compat : ∀ j x y, r j = some x → s j = some y → x = y) :
    r = s ∧ b = e

-- (3B.3) Disjointness from failed visits (`treeRun -> successPC` contradiction):
theorem paid_separate {D : Finset Query} (p : Place) (l : Attached.Layer)
    (t : Tri (Upper.layerNumber l).val) (c : Fin (newCT (Upper.layerNumber l).succ.val))
    (v : PaidCell D p l → Ans) (r : PaidCell D p l → Option Ans)
    (b : LogRows.Opp (Upper.layerNumber l).val)
    (hit : paidHit (D := D) p l t c r b) (matchR : Cylinders.matchesBlock r v) :
    ¬ paidVisit (D := D) p l t c v

-- (3B.4) Coverage of actual physical hits + exact outCarry reduction:
theorem paid_covers {D : Finset Query} (hb : Bank.book ⊆ D)
    (p : Place) (l : Attached.Layer) (t : Tri (Upper.layerNumber l).val)
    (c : Fin (newCT (Upper.layerNumber l).succ.val))
    {x : Retry.A5.Paid} {d w u o : MachineState} {y : ℕ}
    (launch : Retry.A5.Launch x d w) (entry : Retry.A5.Entry x d w l y u o)
    (same : LogRows.addr (TargetStages.rowIndex l).val x.p = LogRows.addr (TargetStages.rowIndex l).val p)
    (carry : TargetStages.readTarget o = c.val) (tag : Retry.A5.TaggedLeaf x.h l o t)
    (hit : (Issue.treeRun x.h u l).1.pc = TargetStages.successPC l)
    (v : PaidCell D p l → Ans) (all : fullBlock v x.h) :
    ∃ r b, paidHit (D := D) p l t c r b ∧ Cylinders.matchesBlock r v ∧
      ∀ i : Fin (leaves (Upper.layerNumber l).val), Attached.Route.row x.p l = i.val →
        TargetStages.readTarget (Issue.treeRun x.h u l).1 =
          (b i).val % newCT (Upper.layerNumber l).val
```

---

## Stage 2 — Cheapest Falsifying Checks & Verdicts (Measured on `SignLogCode2752`)

All 12 falsification checks (`F2.1–F2.7` and `F3.1–F3.5`) are implemented and reproducible via `python3 -B tools/falsify_reader_risks_2_3.py` against the admitted 72,984-byte `SignLogCode2752` image (`8,006` instructions, `sha256 = eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3`).

### 2.1 Risk #2 (`Reader.fo`) — Verdict: **HOLDS** (3 traps caught and resolved)

| Check | Target | Measured Result on `SignLogCode2752` | Verdict |
|---|---|---|---|
| `F2.1` | Disjointness of all 20 memory intervals in strengthened `S, u, b` | Pairwise disjoint: `4320`, `4328..4360`, `4368`, `4376`, `5120`, `[5184,5552)`, `0x18f0..0x1910`, `8192`, `8288`, `[0x10000,0x40000)` (`HalfDecode <= 0x3ef98`), `[0x44000,0x48000)` (`labels <= 0x47ff0`), `[0x70000,0x70018)`, `[0x70018,0x70480)` (`RingFields <= 0x70478`), `[0x70678,0x70d80)`, `[0x70d80,0x710e0)`, `[0x800000,0x806a50)` (`Choices <= 0x806a48`), `[0xff6000,0x1000000)` | **PASS** |
| `F2.2` | `Beyond` vs `ChoiceKeep.dispatchAbove` | **Trap confirmed**: `Beyond` starts at `0x800200` and omits `[0x800000, 0x800200)` (`22` of the `21 * 54 = 1,134` choice slots). Using `ChoiceKeep.dispatchAbove` (`SignLogCapChildChoiceDispatch2752`, on `int3-signer`) is mandatory to preserve `Choices b` and `Installation (height p) b`. | **TRAP CAUGHT** |
| `F2.3` | `RingFields` & `Choices` zero-triple bounds | Zero limbs in `[0x70000, 0x70480)` satisfy `0 < 2^121 * 135` (`i = 1`) and `0 < 2^121 * 131` (`4 <= i < 48`) across all 4 profiles `k : Fin 4`; zero limbs in `[0x800000, 0x806a50)` satisfy `0 < 2^121 * 131` across all `1,134` choice slots. | **PASS** |
| `F2.4` | Unfocused `Atom` counterexample vs numbered zero-load `Ports w` in `E p` | **Trap confirmed**: `Atom(row=1, site=0, deg=7, nonce=0, ops=(1,0))` has `row2752 = some (.leaf p)` (`low byte = 231`) yet **fails `E p`**, falsifying `Basis.atom_read` on focused `g = extend p (focus E p v)`. Restricting to `OwnerLayer.fixedPorts zeroInputs (height p)` (`19,712` port templates across `w in {16, 32, 64}`) + `hdr.draw` (`low byte = 4`) gives **100% inclusion in `E p`**. | **TRAP CAUGHT** |
| `F2.5` | `ReaderOwnerStart2752.ownerStart` word `5120` vs direct synthetic `S` | **Trap confirmed**: real `decode(pay)` in `ownerStart` writes nonzero profile capture degrees (`0x0603000007010000 != 0`) to `mem[5120]` and starts pre-seek at `0x6d8c`, so `ownerStart` falsifies `b.getMem 5120 = 0` in `isolatedStart`. Direct synthetic `S` (`ReaderNormalizedStart2752` §1 + `ReaderSyntheticPrepared2752` §1) keeps `mem[5120] = 0` while satisfying `Primed p 0 0 S`, `FieldsAt S p`, and `HalfDecode.Table S`. | **TRAP CAUGHT** |
| `F2.6` | Live RV64 execution `u (0x6d8c) -> b -> resume l` across all 3 heights `4, 5, 6` (`w = 16, 32, 64`) | Setup `u -> b`: **`7,346` / `14,266` / `28,099` steps** (`0` hash calls; note height `6` hits `28,099` with **0 step slack**!) to `b in {0x7798, 0x7f7c, 0x87e0}`, with `slots = 1,150,000`, `pad = 0`, `x26 = 0`, `mem[5120] = 0`. From `b` under focused `g`: `win@0` and `win@13` hit `resume l in {0x7190, 0x7248, 0x7300}` (`x10 = 1`); `lose@14` hits `resume l` (`x10 = 0`); scrambling non-`E(p)` leaf atoms yields bit-for-bit identical RV64 state and trace. | **PASS** |
| `F2.7` | Post-exit `noLaterExit` / `at_return` on `SignLogCode2752` | From `resume l` (`x10 = 1`), dry execution reaches `0x136c` (`ownerStop`) in `2,398 / 2,963 / 3,584` steps with **`0` visits to `{0x7190, 0x7248, 0x7300}`** at positive offsets; from `resume l` (`x10 = 0`), `4` steps reach `0x8ce8` (`ownerStop`) with `0` visits. | **PASS** |

### 2.2 Risk #3 (`Reader.ft / fs / fb`) — Verdict: **HOLDS** (`overhang` already closed in Lean; 2 precision notes on `ReaderPaidCylinder2752`)

| Check | Target | Measured Result on `SignLogCode2752` | Verdict |
|---|---|---|---|
| `F3.1` | `SignLogCode2752` PC & `PathWindow.windows` audit after 80-word LogCap patch | All **`178` instructions** in `PathWindow.windows = [(0x151c,18),(0x1c9c,51),(0x1e24,58),(0x1f88,51)]` match `Signer.image` bit-for-bit, and `resultPC = {0x1c88, 0x1e10, 0x1f74}` is disjoint from `windows`, `revealWindows`, `callPC + {8,16,24}`, `successPC = {0x1d68, 0x1f0c, 0x2054}`, and `missPC = {0x142c, 0x143c, 0x8cd8}`. *(Note: `.ht0` dispatch word 5 at `0x1f84` is `0x5550606f` jumping to `0x8cd8`, already handled by `R3uReturn2752.extend_zero` via `SignerLog.Refusal.Row.stopped_zero`; `x10 = 1` fallthrough words are unchanged.)* | **PASS** |
| `F3.2` | `overhang` (`1.1.1.{5,6,7,8}.7`): boundary counterexample vs `priced_square` + `failed_take` | Confirmed `1`-vs-`2` child-width counterexample (`L=[0,1], R=[1,0]`) falsifies unrestricted sub-join `oldCap` bounding without `Good`. Confirmed `SignLogOrders2752` (`Root.priced/size/unique`) + `SignLogCapDescendant2752` (`not_ovf_prefix_bucket_le`, `good_descendants`) + `R3uOrder2752.wire_success` (`a4561e2197`) + `ReaderOwnerIssue2752.ownerOfOrders` (`37e1044fca`, in `int3-signer`) **already close `overhang` in Lean** via `Alias29Refusal.lost [] _ = true` + `LogRows.failed_take` across all 4 regimes. | **ALREADY CLOSED IN LEAN** |
| `F3.3` | Post-builder `FinishRun` `PaidCell` query coverage (`paid_covers`) | Across live `.ht2` (`1,557` queries), `.ht1` (`6,136` queries), and `.ht0` (`1,043` queries) runs, **100%** of post-builder `FinishRun` queries satisfy `q.1 = 0` and `row2752 q = some (addr (judgeIndex l) x.p)` (`PaidCell D p l`). *(Note: strengthening from `permitted` alone — vacuous when `row2752 q = none` — to `q.1 = 0 ∧ row2752 q = some ...` on seek + callback traces is essential and holds unconditionally.)* | **PASS** |
| `F3.4` | Multi-start / two-hash replay, dry continuation no-`resultPC` invariant, & `showsOpp` / `outCarry` | Dry continuation from `resultPC` reaches `successPC` (`0x1d68 / 0x1f0c / 0x2054`) in `5,422 / 6,040 / 5,353` steps with **`0` hash calls** and **`0` positive-offset visits to `resultPC`**. Replaying under scrambled outside-`qs` hash `g` from distinct starts sharing `addr(rowIndex l)` gives identical `qs` and `successPC`; `outCarry` (`9582 < 55713`, `36825 < 55563`, `18438 < 54398`) depends on child coordinate `i = row x.p l` (`p2` at `.ht2`, `p1` at `.ht1`, `p0` at `.ht0`), confirming why `paidHit` records the full `Opp` array `b` rather than a single scalar carry. | **PASS** |
| `F3.5` | `ReaderPhysicalCold2752` unused answer-bit perturbation | Flipping bits `[121..127]`, shifting word 2 by `+- 131 * 999999`, and scrambling bits `[192..255]` on all ring replies while preserving `M_121` preserved **100% of `799` owner queries** and winning pair pointers `(0x104000, 0x1db550)`. | **PASS** |
