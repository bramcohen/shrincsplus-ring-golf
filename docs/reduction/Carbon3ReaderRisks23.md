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

---

## Stage 3 — Paper Argument and Minimal Lean Module Plan

### 3.1 Paper Argument for Risk #2 (`Reader.fo` — Focused Post-Seek Isolated Exit)

Fix `D : Finset Query` with `hb : Bank.book ⊆ D`, whence `one : ∀ q : Query, q.1 = 0 → q ∈ D` by `fun _ h => hb (Bank.included h)`. Fix `input : ShrincsGolf.Input legacy2752.sizes .sign`.

#### Step 2.1 — Strengthened synthetic reset (`jointIsolatedStart`, zero hash calls, zero draw dependence)
For any `p : Place` and `y < 2^64`, let `d := Attached.Route.height p` (`n := d.value.toNat ∈ {4, 5, 6}`, `d.count = 2^n ∈ {16, 32, 64}`), `k := Signer.PathWire.profile p : Fin 4`, and `r := Signer.PathWire.ownerRow 0 k`.

1. **Constant count bank `C` (chosen once, independent of `p, y`)**:
   Run `Signer.Counts.run` from `(initialMachine).setPC 4332` (`0x10ec`) and `Signer.Narrow.run` from its endpoint; `allCounts.from_rows` yields `C : MachineState` satisfying `LogCap.HasCounts C` (whose first projection `countMemory` supplies `HalfDecode.ptr i j` for `i ≤ 11, j ≤ 435` inside `[0x28200, 0x3ef98] ⊂ [0x10000, 0x40000)`).
2. **Metadata source `S` (`PC = 0x69cc`, `x2 = 0x18d0`)**:
   Start from zero memory except copying `C` on `[0x10000, 0x40000)` and `initialState legacy2752 .sign input` on `[0xff6000, 2^24)`, and write the 10 pairwise-disjoint 64-bit words (`F2.1`):
   - `4320 := Packets.pos p`, `4328 + 8*m := digit_m(p)` (`m = 0..3`), `4368 := HT3.word r`, `4376 := n`;
   - `0x18f0 := y`, `0x1900 := HT3.word k.val`, `0x1908 := HT3.dst (PathWire.ownerStart k)`.
   All other words below `0xff6000` (including `5120`, `0x18f8`, `[8192, 8192+24)`, `[8288, 8288+32*44)`, `[0x44000, 0x48000)`, `[0x70000, 0x710e0)`, `[0x800000, 0x806a50)`) are `0`.
   - `HalfDecode.Table S` transfers from `C` on `[0x28200, 0x3efa0) ⊂ [0x10000, 0x40000)`.
   - `OfferWire.FieldsAt S p` holds by the writes at `4320` (`Keys.pos p = Packets.pos p`) and `4328..4352`.
   - `Primed p 0 0 S` holds: `S.getMem 5120 = 0` gives `MenuMiss.degree = 0`, so `Parameters.of_loaded` applies; `(PathData.loaded input).transfer` covers `[0xffb300, 0xffb3d0) ⊂ [0xff6000, 2^24)`; `SaltWords 0 S` holds at `0x70000, 0x70008, 0x70010 = 0`; `Buffers.path` holds by the three writes (`4368, 0x1900, 0x1908`) and `PathWire.stored_zero` on `[0x70d80, 0x710e0)`; `Buffers.empty` holds on `[0x70678, 0x70d80)`. No assumption that digest `0` picks `p` is used.
3. **Clear record `u` (`PC = 0x6d8c`, `x2 = 0x18d0`, `x19 = 0x44000`, `x26 = 2^n`)**:
   Form `u` from `S` by writing `RingMeta.item S i` at `5184 + 8*i` for `i < 46` (`[5184, 5552)`). Since `[5184, 5552)` is disjoint from all fields, saved words, retry words, bitmap, count bank, labels, `0x70000..0x710e0`, and `0x800000..0x806a50`, `AtClear n S u` holds with reflexive `Row2.Output` (`x19 = 0x44000`, zero lanes at `8192 -> 0x70018`, `8288+32*i -> 0x70060+24*i`, `0x44000+32*i -> 0x44000+32*i`), and `Signer.OwnerMenu.Choices u` holds (`0 < 2^121 * 131` across all `21 * 54 = 1,134` zero triples in `[0x800000, 0x806a50)`).
4. **Post-dispatch seek `b` via `ChoiceKeep.dispatchAbove` (at constant zero hash)**:
   Run `Stores.Owner.LogMenu.quietClear (fun _ => 0)` from `u` to `v` (`AtSelect d u v`, whose `OutsideMenu` frame gives `ChoiceKeep.Above u v`), followed by **`ChoiceKeep.dispatchAbove start.pc start.stack start.depth`** (`SignLogCapChildChoiceDispatch2752.lean`, avoiding the `Beyond` `[0x800000, 0x800200)` 22-choice gap caught in `F2.2`!). This yields one state `b` satisfying:
   - `SearchStart d S b`, `Installation d b`, and `ChoiceKeep.Above v b` $\implies$ `Choices.above : Signer.OwnerMenu.Choices b` (`SignLogCapChildChoiceLaunch2752.lean`);
   - `RingFields k b`: for `i = 1` (cap `2^121 * 135`) and `4 ≤ i < 48` (cap `2^121 * 131` by `OwnerFinish.mark_capacity`), `0x70000 + 24*i + {0,8,16} ⊂ [0x70000, 0x70480)` are preserved from `u` (`= 0`) by `KeptCopy.inputs`;
   - `OfferAt p b`, `(b.getMem 0x18f0).toNat = y`, `HasCounts b` (via `SearchStart.storage` inside `[0x10000, 0x40000)`), `FreshCounters b` (`slots b = 1,150,000`, `pad b = 0`), `JoinHeaders.Installed d b`, `High (initialState legacy2752 .sign input) b`, `∀ q ∈ [0x44000, 0x48000), b.getMem q = 0` (`KeptCopy.labels`), and `b.getMem 5120 = 0` (`SearchStart.ready.fields`).

Choose `(focusedEntry input p c)` once per `(p : Place, c : Fin (newCT 0))` as `b` from `jointIsolatedStart p c.val (c.isLt.trans (by decide)) input`.

#### Step 2.2 — Region congruence & port-focused `RowModel` (`evalPhys_region`, `focused_rows`, `isolated_fields`)
1. **`TreeModel.evalPhys_region`**: For `z, y : Q → Ans` agreeing on `T.region`, set `ω := (coupleEquiv T.causal (z, fun _ => 0)).2`. By `coupleEquiv_fresh`, at every fresh `(t, q)` (`H.1` giving `q ∈ T.region` via `T.in_region`), `ω` agrees with both `z` and `y`; chaining `T.coupled_eq z ω` and `(T.coupled_eq y ω).symm` gives `T.evalPhys z = T.evalPhys y` (including `none`).
2. **`isolated_fields`**: At `b`, `OfferAt.pos` gives `(b.getMem 4320).toNat = Keys.pos p`; `PairOrder.initialCoord` + `High` on `[0xffb400, 0xffb8d0) ⊂ [0xff6000, 2^24)` gives `Selectors b`; and zeroed `[0x44000, 0x48000)` (`max offset 0x47ff0`) gives `MenuChain.zero` on all six word lanes per site, hence `AtLoad (height p) b zeroInputs`.
3. **`focused_rows`**: Given port-only agreement `∀ i : Ports (height p).count, g ((B i).query p) = z (e (B i))` where `B := fixedPorts zeroInputs (height p)`, define `y : Q → Ans` classically as `g (a.query p)` when `q = e a` (`a` unique by `e.injective`) and `z q` otherwise. Then `Agrees p g (y ∘ e)` holds on *every* `Atom` (even atoms outside `E p` such as the `F2.4` counterexample!), yielding `RowModel (height p) g b (b.getMem 4320) (heap (height p) zeroInputs e) y` via `NamedCalls.merges` + `NamedCalls.atTips` + `FixedTree.rows`. Because `y (e (B i)) = g ((B i).query p) = z (e (B i))` and the regions of `M.left` and `M.right` (`M := fixedModel (height p) zeroInputs e`) lie inside `range (B.trans e)` (`Built.inside`), `evalPhys_region` gives `M.left.evalPhys y = M.left.evalPhys z` and `M.right.evalPhys y = M.right.evalPhys z`, hence `M.rootOf y = M.rootOf z` and `M.ovfOf y ↔ M.ovfOf z`.

#### Step 2.3 — Port & header inclusion in `E p` (`focused_port_in_E`, `focused_draw_in_E`)
Let `A` be `OwnerModel.Basis D` with `carry := ownerCarry hb C`, `start := focusedEntry input`, and **`rho p x := Equiv.Perm.refl _`** (`high := ownerCarry_hi hb C`, `exterior := fun _ _ _ _ => rfl`). For replacement `v : J D p → Ans`, `f := A.read p (install x v)` equals `Measure.Owner.extend p v` on `D`, and `g := extend p (focus E p v)` satisfies `g q = if E p q then f q else 0` (`Measure.Owner.focused`).
- **`focused_port_in_E`**: Every `a = B i` (`i : Ports (height p).count`) is either:
  1. a public tip root or heap merge (`w0 % 65536 ∈ {1280, 1536}`, `w0 ≠ 3`, `row2752 (a.query p) = some (.leaf p)` by `Atom.row` / `root_permitted` / `join_permitted`),
  2. a half-chain packet (`r.row = 0`) or unary continuation (`r.degree.val < 7` from `Named.finish`), or
  3. an initial quarter-chain packet (`r.row = 1, r.degree = 7`), where `zeroInputs` forces operands `(0, 0)` and `Named.span` bounds `site < 4 * (height p).count`, matching `ringQuery (Reader.PM.packets p Z₀ (site, nonce))`.
  Hence `E p ((B i).query p)` holds for all `i` (`F2.4`, 19,712/19,712 templates), giving `g ((B i).query p) = f ((B i).query p) = z (e (B i))` by `A.atom_read`.
- **`focused_draw_in_E`**: Every `(hdr.draw j).val.val` has `q.1 = 0`, low byte `4` (`ℓ = 0`), and `row2752 q = some (.leaf p)` (`Header.member`), so `E p q` holds and `response p g = response p f = fun j => BitVec.ofFin ((sp.equiv v).2 j)` by `A.draw_response`.

#### Step 2.4 — `synthetic_prepared`, `at_return`, and `focusedOwnerFacts`
1. **`TreeExit` & `at_return`**: Define `TreeExit s := (∃ l, s.pc = OwnerPath.resume l) ∧ (s.getReg .x10 = 0 ∨ s.getReg .x10 = 1)`. After `x10 = 0`, the 4 instructions of `dryMiss` (`SignLogA5OwnerCuts2752`) step through `resume + {4, 12, 16}` to `0x8ce8` (`ownerStop`). After `x10 = 1`, the 3 instructions of `dryDispatch` (`SignLogA5Packed2752`) enter the closed post-return set `Opening.Next ∪ {0x74ac, 0x74b0, 0x74b4, (0x74b8 ∧ x10 = 0)} ∪ {packedState u}` (`Opening.lift_one`, `Pack.lift_one`, `tail_code`, `packed_fetch`), disjoint from `{0x7190, 0x7248, 0x7300}` (`F2.7`). Deterministic prefix splitting gives `noLaterExit` and `exitUnique`, proving `Measure.Owner.first zeroExit g b ↔ t.getReg .x10 = 1` for any `Prefix SignerLog.image g ownerStop b t n` with `TreeExit t`.
2. **`synthetic_prepared` $\to$ `first zeroExit g b` $\to$ `OwnerFacts`**:
   Instantiate `Installed.normPrepared` (`SignLogCapChildNormPrepared2752.lean`) at **`origin := b`**, `s := S`, `t := b`, `n := 0`, `pre := Prefix.refl`, `Installed.primedContext init seek ring`, `(DebitReadback.credit inst).ge` (`1,150,000 ≤ slots b`), and `Installed.normReserve _ (by decide)` on the auxiliary answers `y`, rewriting `M.rootOf y = M.rootOf z` to obtain `Prepared g c (OfferWire.answer g p 0) ((M.rootOf z).order 0) b`. When `lost (strictHit c) (matchOffer c) ... ((M.rootOf z).order 0) 14 = false`, `Ordered.run` (or `Ready2752.OwnerOrder.checked` on `e57380d2f8`) produces `Prefix SignerLog.image g ownerStop b t m` with `Back l t 1` (`t.pc = l.link = resume height`, `t.getReg .x10 = 1`), hence `TreeExit t` and `first zeroExit g b` by `at_return`! Applying `RecordedUniform.actualOwner` (`ReaderOwnerIssue2752.ownerOfOrders` + `ReaderOwnerPrepared2752.model_short`) yields `OwnerFacts (Uo₀ hb (focusedCalls C E (focusedEntry input))) p x`. $\square$

---

### 3.2 Paper Argument for Risk #3 (`Reader.ft / fs / fb` — Overhang & Paid Cylinders)

#### Step 3.1 — Overhang (`1.1.1.{5,6,7,8}.7`) requires **zero new Lean modules**
As verified in Stage 2 (`F3.2`), `SignLogOrders2752` (`Root.priced`, `Root.size`, `Root.unique`), `SignLogCapDescendant2752` (`not_ovf_prefix_bucket_le`, `good_descendants`), `R3uOrder2752.wire_success` (`a4561e2197`), `R3uFacts2752` (`recordedTop`, `recordedSuffix`, `recordedBranch` on `a4561e2197`), and `ReaderOwnerIssue2752.ownerOfOrders` (`37e1044fca`, on `int3-signer`) already discharge the overhang completely via `DirectRows.refusal` and the contrapositive of `LogRows.failed_take` (`lost G A f [] _ = true`). No additional overhang module is needed.

#### Step 3.2 — Two-start comparison & no-`resultPC` dry continuation (`replayed_hit`)
1. **Two physical starts (`startsPaid`)**: From any `(x, d, w, u, o, y)` satisfying the `paidVisit` fields through `TaggedLeaf`, `Entry.tagged_builder` + `R3uSource.tagged_source` + `tagged_bit` + `build.setupSeek` yield `(a, ready)` witnessing `startsPaid p l t c x.h a`, with `Caller`, `AtSeek`, and `OffersAt`. For any two starts `a₁, a₂` sharing `(addr (rowIndex l) · = addr (rowIndex l) p, c, t)`, place-suffix equality gives `CallSide` between `o₁, o₂` (`Entry.callbackDigit`, `Entry.callbackUpper`, `readTarget = c.val`, `req.pad = 0`, `req.cursor`), hence `Side a₁ a₂` via `CallSide.atSeek`. Applying `together g` (as in `SignLogLowerReturnResult2752.lowerReturnsOfRecords` at `shape_zero, links_zero, .empty, zeroArchive`) yields `FinishRun` from both `a₁` and `a₂` under any comparison hash `g` with one shared `(tag, qs)`.
2. **No-return continuation invariant (`replayed_hit`)**: Given `FinishRun` at `h` with `(some G, qs, z)` (`length n`) and `FinishRun` at `g` with `(tag, rs, z')` (`length m`) where `∀ q ∈ qs, g q = h q`:
   - `Issue.replay` replays the `h`-prefix under `g`, and `PathWindow.cut` (using `ready.frame.trans run.frame`, `entry.req.toSaved`, `0x1908` cursor, and `Won.shared` at `x.p`, without transporting `SelectedUpper`) produces a dry continuation of length `j` under `g` ending at `successPC l` (`0x1d68 / 0x1f0c / 0x2054`).
   - If `tag = none`, `R3uReturn2752.extend_zero` completes the second prefix at `missPC l` (`0x142c / 0x143c / 0x8cd8`), contradicting `R3uExit2752.distinct_exit` (`Prefix.finish` at `n + j + m + 4`).
   - Otherwise `tag = some G'`. Along the `j`-step dry continuation from `z` (`z.pc = resultPC l`), offsets `1, 2, 3` (`selected_both`) have PCs `callPC l + {8, 16, 24} ≠ callPC l + 4 = resultPC l`, and offsets `4..j` step through `Lower.to_reveal_framed` inside `PathWindow.windows` (`178` instructions, `0` overlap with `{0x1c88, 0x1e10, 0x1f74}` by `decide`, `F3.1`) to `successPC l ≠ resultPC l`. Hence `∀ d, 0 < d → d ≤ j → ∃ b, Prefix image g (stop l) z b d ∧ b.pc ≠ resultPC l`.
   - If `n < m`, `Prefix.finish` forces `m ≤ n + j`, so at `d = m - n > 0` the `m`-step continuation prefix ends at `b.pc ≠ resultPC l = z'.pc`, contradicting `observe_zero` determinism; symmetrically `m < n` is impossible. Thus `n = m`, `z = z'`, and `qs = rs` (`TracePrefix` at slack `0`).

#### Step 3.3 — `showsOpp`, `paid_common`, `paid_separate`, and `paid_covers`
1. **Full `Opp` array (`showsOpp`)**: For each `i : Fin (leaves (layerNumber l).val)` (`512, 992, 512`), pick canonical `y_i` with `row y_i l = i.val` (zeroing remaining coordinates), extract root pairs via `Won.shared` with itself, and set `(b i).val := Lower.label (lower l) i.val pairs z < 2^128`. Uniqueness across arbitrary `(y, a, Picked y l a z)` with `row y l = i.val` and across two `Won` endpoints for one `G` follows by `Picked.left/right` and `Issue.Descent.same` / `Descent.label`.
2. **`paid_common` & `paid_separate`**:
   - For two compatible `paidHit`s `(r, b)` and `(s, e)`, `g := Issue.glue h₁ h₂ qs₁` agrees with `h₁` on `qs₁` and (via `PaidCell` coverage + `compat`) with `h₂` on `qs₂`; Step 3.2 at `g` equates both `(tag, qs)` and `ShowsOpp` equates `b = e`, whence `r = s`.
   - For `paid_separate`, take `g := x_fail.h` from a `paidVisit` witness; `matchR` + `fullBlock` give `∀ q ∈ qs₁, x_fail.h q = h₁ q`, so Step 3.2 forces `FinishRun` under `x_fail.h` on `x_fail`'s actual setup to return `some G`. Composing `entry.pre`, `build.path`, `setup`, `run.path`, and `PathWindow.cut` within `Retry.request_room` (`reportSteps + allowance l ≤ CYCLE_LIMIT`) identifies `(treeRun x_fail.h u l).1` via `TreePath.result` as having `pc = successPC l`, contradicting `paidVisit`'s `(treeRun x_fail.h u l).1.pc ≠ successPC l`!
3. **`paid_covers` (zero edits to `SignLogPacketClass2752.lean`!)**:
   - Note that `SignLogPacketClass2752.lean` (already on `int3-signer` `1e14956398`!) **already exports** `Packets.tree_row` (line 123) and `Packets.offer_addr` (line 227), proving the exact `row2752 q = some (addr (judgeIndex l) x.p)` equation before `permitted_of_some`!
   - Thus, in a small sidecar trace lemma (`ReaderPaidTrace2752.lean`, **0 bytes edited in `SignLogPacketClass2752.lean` or `SignLogA5Packets2752.lean`**), thread `PaidRow x.p l q := q.1 = 0 ∧ row2752 q = some (addr (judgeIndex l) x.p)` across `phaseAllowed` (first tip, extra tip, matched pair via `tree_row`) and callbacks (`offer_addr` via `Entry.callbackDigit` + `Entry.callbackUpper`). Rewriting by `same` and `hb (Bank.included first)` gives `∀ q ∈ qs, ∃ j : PaidCell D p l, j.val.val = q` (`F3.3`).
   - On `(treeRun x.h u l).1.pc = successPC l`, `tag = none` is ruled out by `extend_zero` + `Prefix.finish`, so `tag = some G`, `r := seenMap D p l x.h qs` matches `v`, and `showsOpp` + `SignLogSegments2752.path_target` give `readTarget (treeRun x.h u l).1 = (b i).val % newCT (layerNumber l).val` (`55713, 55563, 54398`, `F3.4`).
4. **Unified `Calls D` assembly (`paidFocusedCalls`)**:
   Install `(ht2, ht1, ht0)` with `successes t c := ⟨paidHit p l t c, paid_common p l t c⟩`, `zero := paidVisit p l`, `separate := paid_separate p l`, and install `ownerExitOne` with `focusedCalls` from Step 2.4. Then `PaidVisits` holds by identity (`fun _ _ _ _ z => z`), `SeparateVisits` holds by `paid_separate`, `PaidVisits.records` supplies `RecordedZeros` to `R3uFacts2752.{recordedTop, recordedSuffix, recordedBranch}` (`ft, fs, fb`), and `focusedOwnerFacts` supplies `fo` on the **exact same `Calls D`**! $\square$

---

### 3.3 Minimal Lean Module Plan & Measured/Estimated Resource Costs

All proposed modules are **purely additive** (0 edits to existing `int3-signer` or `astra-w17` files, avoiding recompilation cascades and keeping `ReaderPack41` ordinary-import eligibility intact). Base branch for Lean implementation (once approved by `primary`): `bramcohen/carbon-3-int3-signer` (`1e14956398`) + `astra-w17-reader-calls` (`a4561e2197`, measured `+16` files / `+57,178` B raw on top of `int3-signer`) + `ReaderMeasureOwner2752` (`c4d804516f`).

| # | Proposed Module | Scope & Key Exports | Upstream Imports Reused | Source Bytes (`estimated` range) | VM Check Time (`estimated` range) |
|---:|---|---|---|---|---|
| **M1** | `src/ReaderPhysicalExit2752.lean` | Risk #2: `TreeExit`, `noLaterExit`, `exitUnique`, `zeroExit`, `at_return` (`1.1.1.8.8.4.5`) | `SignLogA5Packed2752`, `SignLogA5OwnerCuts2752`, `ReaderMeasureReturn2752` | `4,200 – 5,800 B` (estimated) | `8 – 18 s` (estimated) |
| **M2** | `src/ReaderJointReset2752.lean` | Risk #2: `SyntheticData`, `jointIsolatedStart`, `LocalSeek`, `isolated_fields` (`1.1.1.8.8.4.3.2–4`, using direct `S` with `mem[5120]=0` + `ChoiceKeep.dispatchAbove`) | `SignCounts2752`, `SignNarrow2752`, `SignLogA5Seek2752`, `SignLogA5Offers2752`, `SignLogCapChildChoiceDispatch2752`, `SignLogCapChildChoiceLaunch2752` | `6,500 – 8,800 B` (estimated) | `14 – 28 s` (estimated) |
| **M3** | `src/ReaderFocusedPrepared2752.lean` | Risk #2: `TreeModel.evalPhys_region`, `focused_rows`, `focused_port_in_E`, `focused_draw_in_E`, `synthetic_prepared`, `focusedOwnerFacts` (`1.1.1.8.8.1–4` -> **`Reader.fo`**) | `ReaderJointReset2752`, `ReaderPhysicalExit2752`, `SignLogCapChildNormPrepared2752`, `SignLogCapChildEntryContext2752`, `ReaderOwnerLayout2752`, `ReaderMeasureOwner2752`, `ReaderPMQuarter2752` | `6,800 – 9,200 B` (estimated) | `16 – 32 s` (estimated) |
| **M4** | `src/ReaderPaidTrace2752.lean` | Risk #3: sidecar `PaidRow` trace strengthening (`q.1 = 0 ∧ row2752 q = some ...` via `Packets.tree_row` & `Packets.offer_addr` without editing `SignLogPacketClass2752`) + dry continuation no-`resultPC` lemma (`1.1.1.{5,6,7}.8.4.1–2`) | `SignLogPacketClass2752`, `SignLogA5Packets2752`, `SignLogPathWindow2752`, `SignLogUpperDivisor2752`, `R3uReturn2752`, `R3uExit2752` | `5,200 – 7,200 B` (estimated) | `12 – 24 s` (estimated) |
| **M5** | `src/ReaderPaidCylinder2752.lean` | Risk #3 + Joint Wiring: `startsPaid`, `paidHit`, `showsOpp`, `replayed_hit`, `paid_common`, `paid_separate`, `paid_covers`, and unified `paidFocusedCalls` exporting unconditional **`Reader.ft`, `Reader.fs`, `Reader.fb`, `Reader.fo`** (`1.1.1.5..8`) | `ReaderPaidTrace2752`, `ReaderFocusedPrepared2752`, `SignLogLowerReturnResult2752`, `R3uFacts2752`, `R3uCalls2752`, `R3uVisits2752` | `7,000 – 9,500 B` (estimated) | `18 – 35 s` (estimated) |
| **Total** | **`5` new Lean modules** (`0` overhang modules needed!) | Unconditional `Reader.ft`, `Reader.fs`, `Reader.fb`, `Reader.fo` on one shared `Calls D` | Zero edits to existing `int3-signer` / `astra-w17` modules | **`29,700 – 40,500 B` (`~29 – 40 KiB`, estimated)** | **`68 – 137 s` (`~1.1 – 2.3 min`, estimated)** |

*(Measured context against full-scope budget: `int3-signer` is `22,740,564 B` measured across `2,508` modules; adding `M1–M5` (`+29.7 – 40.5 KiB` estimated, `< 0.13%` of the `32 MiB` gate) + `astra-w17-reader-calls` (`+57,178 B` across `16` modules, measured) costs **`+86,878 – 97,678 B` total** (`+21` unbundled modules, collapsing to `+1` bundled helper under `ReaderPack41` `--no-instance-split`), while avoiding an estimated `12,000 – 18,000 B` of dead overhang / duplicate reset code by reusing `R3uOrder2752.wire_success` + `SignLogCapChildNormPrepared2752.normPrepared` directly.)*
