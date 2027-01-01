# Owner Walk Concrete `Live` Invariant at 2,752 Bytes (Census `7.7.3.3.2.2`)

- **Baseline**: `origin/bramcohen/opus-b1-term77` @ `158d6011f0ccca0ed41d06065e53684e3b3c5037` (`158d6011f0`)
- **Target Theorem (`SignLogCapWalkEntry2752.walk_of_edges`)**:
  Construct `live : Live` (`= Budget → MachineState → Prop`) for every `Source z tree h mark fs i j p s` and `Start z tree h mark fs i j p s t₀` such that:
  1. **Initiality**: `live (budget (height p).value.toNat) t₀`, and
  2. **Progress**: `∀ a u, live a u → Edge h (Returned z tree h mark fs i j p) live a u`.
- **Companion Node**: `opus-b1` owns `7.7.3.3.2.1` (the `Budget` potential `BudgetOK`) and will implement the Lean proof of `7.7.3.3.2` from this note.

---

## Stage 1 — Approach, Traps Caught Upfront, Exact Lean `Live` Definition, and Cost Estimates

### 1.1 Architectural Approach: Decoupling `StateInv` (`7.7.3.3.2.2`) from `BudgetOK` (`7.7.3.3.2.1`)

`SignLogCapWalkEntry2752.walk_of_edges` reduces `OwnerStart.Walk z tree h mark i j` (`1,938,936` blocks, `655,300,207` ordinary cycles) to a single `Edge`-inductive predicate `live : Budget → MachineState → Prop` starting from `t₀` at `budget H` (`H = (height p).value.toNat ∈ {4, 5, 6}`).

To make the interface between `7.7.3.3.2.2` (`Live` machine/spine/retained invariant) and `7.7.3.3.2.1` (`opus-b1`'s arithmetic potential) zero-friction and completely modular, we factor `live` as:

```lean
def LiveAt (ctx : WalkCtx z tree h mark fs i j p t₀) : Live :=
  fun a u => ∃ acc : OwnerAccount, ∃ pt : OwnerPoint (height p) acc u,
    StateInv ctx acc pt u ∧ BudgetOK (height p) acc pt u a
```

where:
- **`WalkCtx`** fixes the immutable per-invocation parameters `(z, tree, h, mark, fs, i, j, p, t₀)` together with the `t₀`-level menu parameters (`Menu.Table t₀` and `∀ m < 2, MenuMiss.degree t₀ m ≤ 7` from `OwnerStart.tip_inputs start.search`) and the decoded ring coordinate `r_row : Nat` (`r_row = PathWire.ownerRow ...` witnessing `t₀.getMem 4368 = HT3.word r_row` and `t₀.getMem 0x1908 = HT3.dst (PathWire.ownerStart (PathWire.profile p))`).
- **`OwnerAccount`** is the pure ghost ledger `(c : Nat → Nat, swept : Nat → Nat, idx : Nat)` tracking:
  1. `c r`: committed slot occupancy for every nonroot frame `2 ≤ r < 2 * d.count` (`0 ≤ c r ≤ L.cap r`, with `L := childLayout d`),
  2. `swept r`: cumulative partner tests `tested step off` (`SignLogCapWalkCursor2752`) at each nonroot internal join frame `2 ≤ r < d.count` (`0 ≤ swept r ≤ (L.cap (2 * r)) ^ 2`), and
  3. `idx`: total indexed insertion attempts at root children `r ∈ {2, 3}` (`c 2 + c 3 ≤ idx ≤ 24500`; on every continuing state `idx = c 2 + c 3`, while a rejected attempt jumps straight to miss and exits).
- **`OwnerPoint d acc u`** is the control-location & suspended-join spine data (modeled directly on `SignLogCapLower{Stack,Rest,Position}2752.lean`, adapted to the owner frame layout `framePtr r = 0x101000 + 64 * r`, `1 ≤ r < 2 * d.count ≤ 128`).
- **`StateInv ctx acc pt u`** bundles the three machine layers required by every `SignLogCapWalk*2752` lemma:
  1. **Physical store, indexed directories, and menu cache** (`Store d u acc.c`, both 128-bucket `Heads` banks at `j ∈ {2, 3}`, `CacheOK h t₀ u`, `Frozen t₀ u`),
  2. **Mode-aware control & port registers** (`ChildReady u` + `x3 = 0x100000, x6 = 0x101040, x7 = 0` on active tree cuts; relaxed register set at `atOffer` where `orient` wrote `x17, x18` and `Scan` used scratch registers, restored to full `ChildReady` by `Callback.Resume`; minimal exit registers `x2 = 0x18d0, x3 = 0x100000` if routing through `atMiss`),
  3. **Retained frame & `Retry`** (`Retry z tree h mark fs i j p u`, `0x100000 = l.link`, `PathWire.Header u`, `4368`, `0x1908`, `OfferZero.Table u`, `pad u < 14`, `(count u).toNat ≤ 1150000`).
- **`BudgetOK d acc pt u a`** (`7.7.3.3.2.1`) depends **only** on `(d, acc, pt.phaseTag, (count u).toNat, pad u, a)`. No machine memory proof ever touches `Budget`, and no `Budget` arithmetic proof ever touches RV64 memory.

---

### 1.2 Five Critical Design Traps Caught During Baseline Audit (`158d6011f0`)

> [!IMPORTANT]
> Auditing every `SignLogCapWalk*2752` and `SignLogCapChild*2752` theorem signature on `158d6011f0` surfaced five subtle traps that would break Lean verification if stated naively:

1. **Trap 1 — Do NOT require `u.getReg .x26 = 0` (`twins = 0`) in `Live`!**
   - In the probabilistic collision-free walk (`SignLogCapChildResume2752` / `OwnerFrame`), `x26 = 0` is carried to rule out `Callback.Veto`.
   - In the **unconditional physical termination walk** (`7.7.3.3.2`), hash collisions *can* occur! Both `OwnerTip.Done` (at tips) and `OwnerMatched.finish` (at deep internal saves `4 ≤ j < d.count`) set `x26 := 1` whenever an earlier twin is matched in `[START, END)`.
   - Crucially, **zero** lemmas in `SignLogCapWalk*2752` (`Store.dispatch`, `Store.leaf`, `Store.deep`, `Slots.insert`, `publish`, `paidSelect`, `paidReload`, `paidFound`, `paidExhausted_range`, `paid_edge`, `miss_edge`, `empty_edge`) require `x26 = 0`. At `l.base`, `paid_edge` (`SignLogCapWalkPay2752:34`) handles `x26 ≠ 0` automatically via `Exit.veto` (`→ Returned.inr` with `x10 = 0`), only passing `¬ Veto s` to the `selected` callback branch, and preserving `regs t = regs s` across `Exit.resume`. Omitting `x26 = 0` from `StateInv` is therefore **both necessary and sufficient**.

2. **Trap 2 — Root-child directories have `128` buckets (`Fin 128`), each of chain length `≤ 256` (not `256` buckets)!**
   - In `SignLogCapWalkBank2752:14` and `SignLogCapWalkHeadKeep2752:20`, `Heads s (head (L.limit r)) live ps ends` types `ps : Fin 128 → List Word` and `ends : Fin 128 → Word` with `bound : ∀ b : Fin 128, (ps b).length ≤ 256`.
   - Why: depth-1 modulus is `128` for all `H ∈ {4, 5, 6}` (`mods H = [128, ...]`), so `64` cleared 64-bit words (`heads_zero`) form `128` 32-bit head cells (`LogHeads.cleared_cell`), while `Attempt` (`SignLogCapWalkBucket2752:22`) enforces the `256`-record per-chain cap (`(xs ++ [s.getReg .x8]).length ≤ 256`).

3. **Trap 3 — `probesT H` (`T`) sums over `4 ≤ r < 2 * d.count` (depths `2..H`), whereas `testsQ H` (`Q`) sums over `2 ≤ r < d.count` (parents of depths `2..H`)!**
   - In `SignLogCapChildReserve2752:37–41`:
     - `testsQ H = depthSum (fun c => c*c) 0 1 ((caps H).drop 1)` sums `2^(m-1) * C_m^2` for `m = 2..H`, matching the `2^(m-1)` nonroot internal parent frames `2 ≤ r < d.count` (`r ∈ [2^(m-1), 2^m)`), each sweeping children `2r, 2r+1` of capacity `C_m`.
     - `probesT H = depthSum (fun c => c*(c-1)) 0 1 ((caps H).drop 1)` sums `2^(m-1) * C_m * (C_m - 1) = 2^m * twins(C_m)` for `m = 2..H`, matching the `2^m` frames `4 ≤ r < 2 * d.count` (`r ∈ [2^m, 2^(m+1))`, i.e. deep internal rows `4 ≤ r < d.count` plus tip rows `d.count ≤ r < 2 * d.count`).
     - Depth-1 rows `r ∈ {2, 3}` (`C_1 = 12250`) do **not** run linear twin scan `7 * c r`; they run `publish` (`≤ 2571` cycles), which is paid by the `2560 * 24500` indexed-attempt term plus the `764 * slotsF H` per-slot linear allowance!

4. **Trap 4 — Do NOT require `ChildReady u` after a failed indexed `publish` (or fold `miss` directly into the indexed-miss edge)!**
   - `Slots.insert` + `publish` on the `¬ Accept` branch jumps to `d.miss = l.pc 55` after clobbering hash/append scratch registers, preserving `[.x1, .x9, .x16, .x17, .x18, .x19]`? Wait — let's check `RegsPreserved` convention in this codebase!
   - **CRITICAL CONVENTION CHECK (`RegsPreserved list s t`)**:
     Look at `SignLogCapWalkBucket2752:20` and `SignLogCapWalkPublish2752:39`:
     `RegsPreserved [.x1,.x9,.x16,.x17,.x18,.x19] s t` in `ShrincsGolf` means **`∀ r ∉ [.x1,.x9,.x16,.x17,.x18,.x19], t.getReg r = s.getReg r`** (the list is the **clobber/exception list**, as confirmed by `SignLogCapWalkPublish2752:36`: `ins.regs .x4 (by decide)` and `ins.regs .x7 (by decide)`)!
     Even better: on `¬ Accept`, `x2` (`0x18d0`) and `x3` (`0x100000`) are NOT in `[.x1,.x9,.x16,.x17,.x18,.x19]` (nor clobbered by `paidInsert`), and `t.mem = u_ins.mem` preserves `Protected` (`Retry.move`) and `0x100000 = l.link`! So from `nonrootMatch` (`j ∈ {2, 3}`), we can compose `Slots.insert` (`1` block, `59` ordinary) + `publish` (`¬ Accept`, `0` blocks, `≤ 2568` ordinary) + `miss` (`0` blocks, `3` ordinary) into a **single** `.pair` `Edge.step` of cost `(1, 2630)` (or `(1, 59 + 2568 + 3) = (1, 2630)`) landing **directly in `Returned.inr`**, without even needing an `atMiss` state in `OwnerPoint`! (Likewise `Store.dispatch` on a full row already composes `miss` into an `8`-cycle run landing directly in `Miss l u t` → `Returned.inr`, and `empty_edge` at `l.base` when `count u = 0` lands directly in `Returned.inr`!)

5. **Trap 5 — Scanning cursor offset `r` can equal `width step` (`= c(partner)`) on a last-element partner hit!**
   - When `paidFound` matches at the last occupied partner index `r + v - 1 = width step - 1`, `savedWord` writes `slot + 32 = base(partner) + 32 * width step` into `framePtr j + 28`.
   - Because `base(partner) ≥ 0x104000 > 0` and `< 0x800000 < 2^32`, this exclusive-end pointer is **still nonzero** (`TopSeek.live = true`), so on the next visit `Row.pendingPaid` takes the 15-cycle saved-cursor path to `loc l.seek 24`, where `paidExhausted_range` immediately sees `n = 0` (`endOfRow = true`) in `5` cycles, increments `STEP`, clears `CUR := 0`, and returns to `l.seek`!
   - Therefore `Scanning` **must** allow `0 ≤ r ≤ width step` (inclusive `≤`, with `0 < r` whenever stored as a saved `Rest` cursor in memory so `CUR ≠ 0`, and `r = 0` upon `Parent.returnPaid` entry to `loc l.seek 24`), exactly matching `SignLogCapLowerRest2752:29` (`le : r ≤ width step`).

---

### 1.3 Exact Lean Definition of `Live` (`StateInv`, Spine, Retained Context, and `BudgetOK` Hook)

All names below use the exact namespaces and types already compiled on `158d6011f0`:
- `d : Height := Attached.Route.height p`, `H : Nat := d.value.toNat` (`H ∈ {4, 5, 6}`, `d.count = 2^H ∈ {16, 32, 64}`),
- `k : Fin 4 := PathWire.profile p`,
- `l : OwnerOffer.Tree := OwnerFinish.tree (PathWire.owner k)` (so `Lazy.siteHeight l = d`, `d.seek = l.seek`, `d.link = l.link`, `OwnerPath.top (PathWire.owner k) = H - 1`),
- `L : ChildInsert.Layout H := LogRows.childLayout d`.

#### A. Immutable Invocation Context (`WalkCtx`) and Ghost Account (`OwnerAccount`)

```lean
structure WalkCtx (z tree : MachineState) (h : Hash) (mark : Mark)
    (fs : History Place) (i j : Nat) (p : Place) (t₀ : MachineState) : Prop where
  menuTable  : Signer.Scan.Stores.Menu.Table t₀
  menuDegree : ∀ m < 2, Signer.MenuMiss.degree t₀ m ≤ 7
  treeSeek   : (Attached.Route.height p).seek =
                 (OwnerFinish.tree (PathWire.owner (PathWire.profile p))).seek
  treeLink   : (Attached.Route.height p).link =
                 (OwnerFinish.tree (PathWire.owner (PathWire.profile p))).link

structure OwnerAccount where
  c     : Nat → Nat   -- occupied slots in frame r (2 ≤ r < 2 * d.count)
  swept : Nat → Nat   -- cumulative partner comparisons in internal frame r (2 ≤ r < d.count)

def OwnerAccount.empty : OwnerAccount := ⟨fun _ => 0, fun _ => 0⟩

def OwnerAccount.bump (a : OwnerAccount) (r : Nat) : OwnerAccount :=
  ⟨ChildInsert.Layout.bump a.c r, a.swept⟩

def OwnerAccount.scan (a : OwnerAccount) (r v : Nat) : OwnerAccount :=
  ⟨a.c, fun x => if x = r then a.swept r + v else a.swept x⟩

structure OwnerAccount.Valid (d : Height) (a : OwnerAccount) : Prop where
  capBound   : ∀ r, 2 ≤ r → r < 2 * d.count → a.c r ≤ (LogRows.childLayout d).cap r
  sweptBound : ∀ r, 2 ≤ r → r < d.count →
                 a.swept r ≤ (LogRows.childLayout d).cap (2 * r) *
                             (LogRows.childLayout d).cap (2 * r)
```

*(Note: Because any rejected indexed attempt at `r ∈ {2, 3}` exits immediately to `Returned.inr` in the same `Edge.step`, every live state has `idx = a.c 2 + a.c 3 ≤ 24500`, so `OwnerAccount` does not even need a separate `idx` field!)*

#### B. Alternating Sibling Geometry & Spine of Suspended Joins (`OwnerStack`, `OwnerRest`, `OwnerPoint`)

```lean
def supplier (r step : Nat) : Nat := 2 * r + step % 2
def peer     (r step : Nat) : Nat := 2 * r + (1 - step % 2)
def width    (step : Nat)   : Nat := (step + 1) / 2

def RowUsed {H : Nat} (L : ChildInsert.Layout H) (c : Nat → Nat) (r : Nat) (x : Word) : Prop :=
  ∃ m, m < c r ∧ m < L.cap r ∧ x.toNat = L.slot r m

def partnerWord {H : Nat} (L : ChildInsert.Layout H) (r step off : Nat) : Word :=
  BitVec.ofNat 64 (L.slot (peer r step) off)

structure OwnerControl (u : MachineState) (r step : Nat) (cur : Word) : Prop where
  stepWord : TopSeek.word u (Owner.framePtr r) 24 = BitVec.ofNat 64 step
  curWord  : TopSeek.word u (Owner.framePtr r) 28 = cur

structure OwnerLengths (a : OwnerAccount) (r step extra : Nat) : Prop where
  drawEq : a.c (supplier r step) = step / 2 + extra
  peerEq : a.c (peer r step)     = width step

structure OwnerIdle (a : OwnerAccount) (u : MachineState) (r step : Nat) : Prop where
  ctrl  : OwnerControl u r step 0
  lens  : OwnerLengths a r step 0
  swept : a.swept r = tested step 0

structure OwnerScanning (d : Height) (a : OwnerAccount) (u : MachineState)
    (r step off : Nat) (cur : Word) : Prop where
  ctrl  : OwnerControl u r step cur
  lens  : OwnerLengths a r step 1
  swept : a.swept r = tested step off
  le    : off ≤ width step

def OwnerRest (d : Height) (a : OwnerAccount) (u : MachineState) (r : Nat) : Prop :=
  (∃ step, OwnerIdle a u r step) ∨
  (∃ step off, 0 < off ∧
    OwnerScanning d a u r step off (partnerWord (LogRows.childLayout d) r step off))

def OwnerOthers (d : Height) (a : OwnerAccount) (u : MachineState) (active : Nat) : Prop :=
  ∀ r, 2 ≤ r → r < d.count → r ≠ active → OwnerRest d a u r

def OwnerAllRows (d : Height) (a : OwnerAccount) (u : MachineState) : Prop :=
  ∀ r, 2 ≤ r → r < d.count → OwnerRest d a u r

structure OwnerWaiting (d : Height) (a : OwnerAccount) (u : MachineState)
    (r step : Nat) : Prop where
  inner : 1 ≤ r ∧ r < d.count
  ctrl  : OwnerControl u r step 0
  lens  : OwnerLengths a r step 0
  deep  : 2 ≤ r → a.swept r = tested step 0 ∧ a.c r < (LogRows.childLayout d).cap r

inductive OwnerStack (d : Height) (a : OwnerAccount) (u : MachineState) :
    Nat → Nat → Prop where
  | root : OwnerStack d a u 1 0
  | push {r depth step : Nat} :
      OwnerStack d a u r depth →
      OwnerWaiting d a u r step →
      OwnerStack d a u (supplier r step) (depth + 1)
```

Now the active cut positions (`OwnerPoint`), parameterized by a small phase number `q : Nat` (mirroring `SignLogCapLowerPosition2752.Point`) so `opus-b1`'s `BudgetOK` can read the sub-step phase allowance directly from `q`:

```lean
inductive OwnerPoint (d : Height) (a : OwnerAccount) (u : MachineState) : Type where
  /-- Cut R0: Fresh root at `l.seek` with `CUR(1) = 0`, ready to descend to `supplier 1 step`. -/
  | rootFresh (step : Nat)
      (rows  : OwnerAllRows d a u)
      (pc    : u.pc = d.seek)
      (fresh : LogHeads.FreshDraw.RootFresh u 0x101040 step)
      (lens  : OwnerLengths a 1 step 0)

  /-- Cut R1: Resumed root after `Callback.Resume` at `l.seek` with nonzero bucket cursor `Held`. -/
  | rootPending (step : Nat) (xs : List Word) (endPtr : Word)
      (rows  : OwnerAllRows d a u)
      (pc    : u.pc = d.seek)
      (node  : u.getReg .x4 = 0x101040)
      (state : LogHeads.FreshDraw.RootState u 0x101040 step)
      (lens  : OwnerLengths a 1 step 1)
      (held  : LogHeads.Scan.Held u (RowUsed (LogRows.childLayout d) a.c (peer 1 step)) xs endPtr)

  /-- Cut S0: Nonroot `l.seek` entry (`2 ≤ r < 2 * d.count`), before the `full` / `tip` test. -/
  | nonrootSeek (r depth : Nat)
      (stack : OwnerStack d a u r (depth + 1))
      (rows  : OwnerAllRows d a u)
      (pc    : u.pc = d.seek)
      (ptr   : u.getReg .x4 = Owner.framePtr r)

  /-- Cut T0: Nonfull tip at `loc l.seek 65` (`d.count ≤ r < 2 * d.count`), ready for `Store.leaf`. -/
  | tipAt (r depth : Nat)
      (stack : OwnerStack d a u r (depth + 1))
      (rows  : OwnerAllRows d a u)
      (pc    : u.pc = TopSeek.loc d.seek 65)
      (ptr   : u.getReg .x4 = Owner.framePtr r)
      (isTip : d.count ≤ r ∧ r < 2 * d.count)
      (room  : a.c r < (LogRows.childLayout d).cap r)

  /-- Cut D0: Nonfull internal row at `l.seek` after partner-scan exhaustion (`CUR(r) = 0`). -/
  | nonrootDown (r depth step : Nat)
      (stack : OwnerStack d a u r (depth + 1))
      (rows  : OwnerAllRows d a u)
      (pc    : u.pc = d.seek)
      (ptr   : u.getReg .x4 = Owner.framePtr r)
      (inner : 2 ≤ r ∧ r < d.count)
      (room  : a.c r < (LogRows.childLayout d).cap r)
      (idle  : OwnerIdle a u r step)

  /-- Cut P0: Internal partner scan at `loc l.seek 24` (`r` fresh from child return or resumed). -/
  | nonrootScan (r depth step off : Nat) (cur : Word) (s_pre : MachineState)
      (stack : OwnerStack d a u r (depth + 1))
      (other : OwnerOthers d a u r)
      (pc    : u.pc = TopSeek.loc d.seek 24)
      (inner : 2 ≤ r ∧ r < d.count)
      (room  : a.c r < (LogRows.childLayout d).cap r)
      (scan  : OwnerScanning d a u r step off cur)
      (atRow : Owner.Lazy.AtRow d s_pre u r step off)

  /-- Cut M0: Matched nonroot pair at `loc l.seek 90` (`4 ≤ r < d.count` deep save, or `r ∈ {2,3}` indexed). -/
  | nonrootMatch (r depth step off : Nat)
      (stack : OwnerStack d a u r (depth + 1))
      (other : OwnerOthers d a u r)
      (pc    : u.pc = TopSeek.loc d.seek 90)
      (ptr   : u.getReg .x4 = Owner.framePtr r)
      (inner : 2 ≤ r ∧ r < d.count)
      (room  : a.c r < (LogRows.childLayout d).cap r)
      (rest  : OwnerRest d a u r)
      (left  : AtDepth (LogRows.childLayout d) a.c (LogRows.remaining d)
                 (LogRows.remaining d r - 1) (u.getReg .x17))
      (right : AtDepth (LogRows.childLayout d) a.c (LogRows.remaining d)
                 (LogRows.remaining d r - 1) (u.getReg .x18))

  /-- Cut B0: Child return at `loc l.seek 18` (`depth = 0` → root `r = 1`; `depth = d'+1` → deep `2 ≤ r`). -/
  | childBack (r depth step : Nat)
      (stack : OwnerStack d a u r depth)
      (other : OwnerOthers d a u r)
      (pc    : u.pc = TopSeek.loc d.seek 18)
      (ptr   : u.getReg .x4 = Owner.framePtr (supplier r step))
      (inner : 1 ≤ r ∧ r < d.count)
      (ctrl  : OwnerControl u r step 0)
      (lens  : OwnerLengths a r step 1)
      (deep  : 2 ≤ r → a.swept r = tested step 0 ∧ a.c r < (LogRows.childLayout d).cap r)
      (tag   : r = 1 → ∃ b : Fin 128,
                 LogHeads.Append.pointer u
                   (BitVec.ofNat 64 ((LogRows.childLayout d).slot (supplier 1 step) (step / 2)) + 24) =
                 BitVec.ofNat 64 b.val)

  /-- Cut O0: Root offer cut at `l.base`, ready for `empty_edge` (`count = 0`) or `paid_edge` (`count ≠ 0`). -/
  | atOffer (step : Nat) (xs : List Word) (endPtr : Word)
      (rows  : OwnerAllRows d a u)
      (pc    : u.pc = (OwnerFinish.tree (PathWire.owner k)).base)
      (state : LogHeads.FreshDraw.RootState u 0x101040 step)
      (lens  : OwnerLengths a 1 step 1)
      (held  : LogHeads.Scan.Held u (RowUsed (LogRows.childLayout d) a.c (peer 1 step)) xs endPtr)
      (left  : AtDepth (LogRows.childLayout d) a.c (LogRows.remaining d)
                 (OwnerPath.top (PathWire.owner k)) (u.getReg .x17))
      (right : AtDepth (LogRows.childLayout d) a.c (LogRows.remaining d)
                 (OwnerPath.top (PathWire.owner k)) (u.getReg .x18))
```

*(Design check: Notice `OwnerPoint` has **9** live constructors — every terminal miss (`full` in `nonrootSeek`, `¬ Accept` in `nonrootMatch` for `r ∈ {2, 3}`, `count = 0` in `atOffer`, and `status = 4` / last-debit `status = 0` / twin-veto `status = 1` in `atOffer`) finishes directly in `Returned` inside its `Edge.step`! And if `opus-b1` prefers splitting `nonrootScan` + `nonrootMatch` or keeping `nonrootMatch` as a separate cut so partner-scan is `.plain` and pair-hash+save is `.pair` — keeping `nonrootMatch` separate ensures **every `Edge.step` charges at most one `Ticket`**, which `SignLogCapWalkTicket2752` requires!)*

#### C. Physical Store, Directories, Mode-Aware Registers, and Retained State (`StateInv`)

```lean
def OwnerPoint.isOffer {d : Height} {a : OwnerAccount} {u : MachineState} :
    OwnerPoint d a u → Bool
  | .atOffer .. => true
  | _           => false

structure TreeRegs (u : MachineState) : Prop where
  ready : LogHeads.Bucket.Site.ChildReady u
  ctrl  : u.getReg .x3 = 0x100000
  root  : u.getReg .x6 = 0x101040
  mode  : u.getReg .x7 = 0

structure OfferRegs (t₀ u : MachineState) : Prop where
  stack   : u.getReg .x2  = 0x18d0
  ctrl    : u.getReg .x3  = 0x100000
  node    : u.getReg .x4  = 0x101040
  root    : u.getReg .x6  = 0x101040
  mode    : u.getReg .x7  = 0
  radix   : u.getReg .x27 = 0x57f00
  posSave : u.getMem 0x100008 = t₀.getMem 4320

structure RetainedState (z tree : MachineState) (h : Hash) (mark : Mark)
    (fs : History Place) (i j : Nat) (p : Place) (t₀ u : MachineState) : Prop where
  retry      : OwnerStart.Retry z tree h mark fs i j p u
  raLink     : u.getMem 0x100000 =
                 (OwnerFinish.tree (PathWire.owner (PathWire.profile p))).link
  header     : PathWire.Header u
  decodeRow  : ∃ r_row : Nat, u.getMem 4368 = HT3.word r_row
  ringPath   : u.getMem 0x1908 =
                 HT3.dst (PathWire.ownerStart (PathWire.profile p))
  offerTable : Signer.OfferZero.Table u
  pos4320    : u.getMem 4320 = t₀.getMem 4320
  padLt      : pad u < 14
  debitLe    : (OwnerOffer.count u).toNat ≤ 1150000

structure PhysicalState (d : Height) (h : Hash) (t₀ : MachineState)
    (a : OwnerAccount) (u : MachineState) : Prop where
  valid  : OwnerAccount.Valid d a
  store  : Store d u a.c
  heads2 : ∃ ps ends, Heads u (LogHeads.Bucket.Site.head ((LogRows.childLayout d).limit 2))
             (RowUsed (LogRows.childLayout d) a.c 2) ps ends
  heads3 : ∃ ps ends, Heads u (LogHeads.Bucket.Site.head ((LogRows.childLayout d).limit 3))
             (RowUsed (LogRows.childLayout d) a.c 3) ps ends
  cache  : ChildInsert.CacheOK h t₀ u
  frozen : ChildInsert.Frozen t₀ u
  rootLeft : TopSeek.word u 0x101040 16 = 0x101080

structure StateInv {z tree : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : Nat} {p : Place} {t₀ : MachineState}
    (ctx : WalkCtx z tree h mark fs i j p t₀)
    (a : OwnerAccount) (pt : OwnerPoint (Attached.Route.height p) a u)
    (u : MachineState) : Prop where
  phys     : PhysicalState (Attached.Route.height p) h t₀ a u
  retained : RetainedState z tree h mark fs i j p t₀ u
  regs     : if pt.isOffer then OfferRegs t₀ u else TreeRegs u
```

> [!TIP]
> **Why splitting `nonrootScan` (`.plain`) and `nonrootMatch` (`.pair`), and `TreeRegs` vs `OfferRegs`, makes every `Edge` step clean:**
> 1. In `SignLogCapWalkSteps2752`, each `Edge.step` takes a **single** `tag : Ticket` (`.plain`, `.pair`, `.menu`, or `.offer`). Because `nonrootScan → nonrootMatch` (`paidFound`) is a `.plain` step (`0` blocks, `13 + 4*n + 9` cycles) and `nonrootMatch → childBack / Returned` (`Store.deep` or `Slots.insert + publish`) is a `.pair` step (`1` pair block), separating `nonrootMatch` means **every cut transition spends at most one block ticket** with zero multi-ticket fusion needed!
> 2. At `atOffer`, `orient` clobbered `x17, x18` and `Scan.scan` clobbered `[.x1, .x16, .x21, .x23]` (and possibly `x10..x15`), while preserving `x2, x3, x4, x6, x7, x27` and `0x100008 = t₀.getMem 4320`. Then on `Callback.Resume`, `Resume` restores `x3 = 0x100000, x5 = 0, x10 = 0x2000, x11 = 64, x12 = 0x2040` and copies `0x2008 := s.getMem 0x100008 = t₀.getMem 4320 = t.getMem 4320`, while `Done.snapshot` (`regs t = regs s`) restores `x2 = 0x18d0, x4 = 0x101040, x6 = 0x101040, x7 = 0, x27 = 0x57f00` — recovering the full `TreeRegs t` (`ChildReady t`) at `rootPending`!

#### D. Exact Hook to `opus-b1`'s `7.7.3.3.2.1` Potential (`BudgetOK`)

From `(d, a, pt, u)` under `StateInv`, every quantity in `SignLogCapWalkBudget2752.budget H` is directly readable without inspecting memory:
- `usedInternal(d, a) := ∑ r ∈ Finset.Ico 2 d.count, a.c r` (`≤ slotsF H - tipsL H`),
- `usedTips(d, a) := ∑ r ∈ Finset.Ico d.count (2 * d.count), a.c r` (`≤ tipsL H`),
- `usedSwept(d, a) := ∑ r ∈ Finset.Ico 2 d.count, a.swept r` (`≤ testsQ H`),
- `usedTwins(d, a) := ∑ r ∈ Finset.Ico 4 (2 * d.count), twins (a.c r)` (`≤ probesT H`, using `SignLogCapWalkCursor2752.twins`),
- `usedIdx(a) := a.c 2 + a.c 3` (`≤ 24500`),
- `credit u = 206 * (count u).toNat + 65536 * (14 - pad u)` (`SignLogCapWalkDebit2752.credit`),

so `BudgetOK d a pt u b` simply asserts:
1. `b.pairs = (slotsF H - tipsL H) - usedInternal d a`,
2. `b.menus = tipsL H - usedTips d a`,
3. `b.offers = (OwnerOffer.count u).toNat`, and
4. `ordinaryNeed d a pt u ≤ b.ordinary` (where `ordinaryNeed` is `opus-b1`'s `7.7.3.3.2.1` remaining ordinary potential + `credit u` + the small stack/phase reserve `phaseReserve d pt`, with `56` cycles already released by `debit_resume` on `atOffer → rootPending`).

---

### 1.4 Complete Cut-to-Theorem Map Across All Required Cuts (`158d6011f0`)

| Cut in Brief | `OwnerPoint` Source → Target | Existing Lean Theorem(s) on `158d6011f0` | Ticket & Exact Cost `(blocks, ordinary)` |
|---|---|---|---|
| **Entry (`Start`)** | `Source` + `Start` → `rootFresh 0` | `Store.start`, `Heads.zero`, `emptyCache`, `Header.of_seek`, `OwnerStart.tip_inputs` | Initial `budget H` (`0` spent) |
| **1. `full`** | `nonrootSeek r (d'+1)` (`c r = cap r`) → `Returned.inr` | `Store.dispatch` (.inl) + `Miss.returned` + `terminal` | `.plain`, `(0, 8)` |
| **1b. Nonfull dispatch** | `nonrootSeek r (d'+1)` (`c r < cap r`) → `tipAt` / `nonrootDown` / `nonrootScan` | `Store.dispatch` (.inr) + (`Parent.descendPaid` or `Row.pendingPaid`) | `.plain`, `(0, 6)` (tip), `(0, 18)` (fresh join), `(0, 15)` (saved join) |
| **2. `tip`** | `tipAt r (d'+1)` → `childBack (r/2) d' step` | `Store.leaf` (`SignLogCapWalkLeafSave2752`) | `.menu` (`49` blocks), `(49, 7 * c r + 1838)` (`≤ 2630` + `7 * c r`) |
| **3. `partner hit`** | `nonrootScan r (d'+1) step off` → `nonrootMatch r (d'+1)` | ` range+tag setup (13)` + `paidFound` (`SignLogCapWalkPartner2752`) + `Store.cursor` | `.plain`, `(0, 13 + 4 * n + 9)` (`v = n + 1` tests) |
| **4. `exhaustion`** | `nonrootScan r (d'+1) step off` → `nonrootDown r (d'+1) (step+1)` | `range+tag setup (13)` + `paidExhausted_range` (`SignLogCapWalkPartner2752`) + `Store.cursor` | `.plain`, `(0, 13 + 4 * n + 5)` (`v = n` tests, incl. `n = 0` when `c(peer) = 0` or `off = width`) |
| **4b. Internal descent** | `nonrootDown r (d'+1) step` → `nonrootSeek (supplier r step) (d'+2)` | `Parent.descendPaid` (`SignLogCapWalkRow2752`) + `Store.kept` | `.plain`, `(0, 18)` |
| **5. `deep save`** | `nonrootMatch r (d'+1)` (`4 ≤ r < d.count`) → `childBack (r/2) d' step` | `Store.deep` (`SignLogCapWalkDeepSave2752`) | `.pair` (`1` block), `(1, 7 * c r + 72)` |
| **6a. `indexed` (accept)** | `nonrootMatch r 0` (`r ∈ {2,3}`, `Accept`) → `childBack 1 0 step` | `Slots.insert` + `Heads.allocated` + `publish` (.inl) + `Heads.publish` + `Heads.peer` + `Store.save` | `.pair` (`1` block), `(1, 59 + 2571) = (1, 2630)` |
| **6b. `indexed` (reject)** | `nonrootMatch r 0` (`r ∈ {2,3}`, `¬ Accept`) → `Returned.inr` | `Slots.insert` + `Heads.allocated` + `publish` (.inr) + `miss` + `Miss.returned` | `.pair` (`1` block), `(1, 59 + 2568 + 3) = (1, 2630)` |
| **7a. `root cursor` (fresh descend)** | `rootFresh step` → `nonrootSeek (supplier 1 step) 1` | `root_fresh_descend` (`rootWindow (.owner l)`) + `Store.kept` | `.plain`, `(0, 13)` |
| **7b. `root cursor` (child return → hit / empty)** | `childBack 1 0 step` → `atOffer` or `rootFresh (step+1)` | `child_return_fresh_scan` (`15`) + `pop`/`drained` (`≤ 13`) + `orient` (`5`)/`advance_half_step` (`4`) | `.plain`, `(0, ≤ 34)` (hit) or `(0, ≤ 33)` (empty) |
| **7c. `root cursor` (resumed → hit / empty)** | `rootPending step xs d` → `atOffer` or `rootFresh (step+1)` | `reload_resumed_with_step` (`19`) + `pop`/`drained` (`≤ 13`) + `orient` (`5`)/`advance_half_step` (`4`) | `.plain`, `(0, ≤ 38)` (hit) or `(0, ≤ 37)` (empty) *(covered by `56` from `debit_resume`!)* |
| **7d. Deep child return** | `childBack r (d'+1) step` (`2 ≤ r`) → `nonrootScan r (d'+1) step 0` | `Parent.returnPaid` (`SignLogCapWalkRow2752`, `6`) + `Store.kept` | `.plain`, `(0, 6)` |
| **8a–d. `callback` (all 4 judge outcomes)** | `atOffer` (`count ≠ 0`) → `rootPending` (`status = 0, more`), `SelectedReturn` (`status = 1, ¬Veto`), or `Returned.inr` (`status = 0, last` / `status = 4` / `status = 1, Veto`) | `paid_edge` (`SignLogCapWalkPay2752`) + `Slots.stored` + `Slots.menu` + `Stored.selected` (`SignLogCapWalkDescent2752`) | `.offer` (`1` block), `(1, offerCost u (h (query u)))` |
| **9. `miss` (empty debit / direct miss)** | `atOffer` (`count = 0`) → `Returned.inr` (plus `full` & `indexed` misses above) | `empty_edge` / `miss_edge` (`SignLogCapWalkExit2752`) | `.plain`, `(0, 5)` (`empty_edge`) / `(0, 3)` (`miss_edge`) |

---

### 1.5 Module, Byte, and Build-Time Estimates for Lean Implementation (`opus-b1`)

| Proposed Lean Module | Role in Closing `7.7.3.3.2` (`WalkAtTop`) | New `.lean` Source Bytes | Single-File VM Check Time |
|---|---|---:|---:|
| `src/SignLogCapWalkAccount2752.lean` | `OwnerAccount`, `OwnerControl`, `OwnerLengths`, `OwnerIdle`, `OwnerScanning`, `OwnerRest`, `OwnerStack`, `OwnerPoint` (pure spine + `Stack.move`/`pop`, modeled on `SignLogCapLower{Stack,Rest,Position}2752` which total `9,463 B` `measured`) | `4,800–6,800 B` (`estimated`) | `8–15 s` (`estimated`) |
| `src/SignLogCapWalkLive2752.lean` | `WalkCtx`, `TreeRegs`, `OfferRegs`, `RetainedState`, `PhysicalState`, `StateInv`, and frame-transport helpers across `TopSeek.Kept`, `Store.cursor`, `Store.leaf`, `Store.deep`, `publish`, `ExceptRootOwner`, and `Callback.Done` | `6,500–9,200 B` (`estimated`) | `15–28 s` (`estimated`) |
| `src/SignLogCapWalkRootSweep2752.lean` | Owner root `0x101040` instantiation of `root_fresh_descend`, `child_return_fresh_scan`, `reload_resumed_with_step`, `pop`/`drained`, `orient`, `advance_half_step` (`7a–7c`) preserving `StateInv` | `6,000–8,800 B` (`estimated`) | `18–32 s` (`estimated`) |
| `src/SignLogCapWalkEdges2752.lean` | Cut-by-cut `Edge` lemmas (`nonrootSeek`, `tipAt`, `nonrootDown`, `nonrootScan`, `nonrootMatch` deep & indexed, `childBack`, `atOffer` via `paid_edge` & `empty_edge`) + `Start` initialization → `walk_of_edges` | `8,500–12,200 B` (`estimated`) | `25–45 s` (`estimated`) |
| **Total (`7.7.3.3.2.2` share, excl. `7.7.3.3.2.1` arithmetic)** | **4 small modules** (all well under the single-file comfort threshold; `0 B` binary change to the 2,752-byte RISC-V signer image `measured`) | **`25,800–37,000 B` (`estimated`)** | **`66–120 s` (`estimated`)** |

*(Stage 2 follows immediately on this branch with the worked cut-by-cut preservation proof across all 10 cuts + `tools/falsify_owner_walk_live.py` live Lean-premise & executable RV64/state-machine falsifier.)*


---

## Stage 2 — Worked Cut-by-Cut Paper Proof of Initiality & Preservation (`Edge`) and Falsification Report

### 2.1 Explicit `BudgetOK` Accounting Interface (`7.7.3.3.2.1` ↔ `7.7.3.3.2.2`)

Let `d := Attached.Route.height p`, `H := d.value.toNat ∈ {4, 5, 6}`, and `L := LogRows.childLayout d`. Under `StateInv ctx a pt u`, define the five monotone usage sums on `a : OwnerAccount`:

$$
\begin{aligned}
U_{\mathrm{int}}(d, a) &:= \sum_{r=2}^{d.\mathrm{count}-1} a.c(r), &
U_{\mathrm{tip}}(d, a) &:= \sum_{r=d.\mathrm{count}}^{2\cdot d.\mathrm{count}-1} a.c(r), \\
U_Q(d, a) &:= \sum_{r=2}^{d.\mathrm{count}-1} a.\mathrm{swept}(r), &
U_T(d, a) &:= \sum_{r=4}^{2\cdot d.\mathrm{count}-1} \mathrm{twins}(a.c(r)), \\
U_I(a) &:= a.c(2) + a.c(3), &
U_F(d, a) &:= U_{\mathrm{int}}(d, a) + U_{\mathrm{tip}}(d, a).
\end{aligned}
$$

By `OwnerAccount.Valid d a`, `SignLogCapWalkCursor2752.{tested_bound, twins_bound}`, and `SignLogCapChildReserve2752`:
- `U_int(d, a) ≤ slotsF H - tipsL H`, `U_tip(d, a) ≤ tipsL H`, `U_F(d, a) ≤ slotsF H`,
- `U_Q(d, a) ≤ testsQ H`, `U_T(d, a) ≤ probesT H` (summing over `4 ≤ r < 2 * d.count`, matching `(caps H).drop 1`!), and `U_I(a) ≤ 2 * 12250 = 24500`.

Define the **single pinned** sub-step phase reserve `phaseReserve(H, m, pt)`, where `m` is the active frame's tree depth (`m = 0` at the root `r = 1`, i.e. `rootFresh`, `rootPending`, `atOffer`, and `childBack` with `r = 1`; and `m = depth + 1 ∈ {1, ..., H}` at every nonroot active point `nonrootSeek`, `tipAt`, `nonrootScan`, `nonrootDown`, `nonrootMatch`, plus `m = depth ∈ {1, ..., H - 1}` at `childBack` with `r ≥ 2` — i.e., in **all** 9 constructors, `m` equals the exact spine length of `OwnerStack`!):

| `OwnerPoint` constructor | Active depth `m` (`= OwnerStack` depth) | `phaseReserve(H, m, pt)` |
|---|---:|---:|
| `rootFresh` | `0` | `64 * H` |
| `rootPending` | `0` | `64 * H + 38` |
| `atOffer` | `0` | `64 * H` |
| `childBack` (root `r = 1`) | `0` | `64 * H + 34` |
| `childBack` (deep `r ≥ 2`) | `1 ≤ m < H` | `64 * (H - m) + 42` |
| `nonrootSeek` | `1 ≤ m ≤ H` | `64 * (H - m) + 51` |
| `tipAt` | `m = H` | `64 * (H - m) + 45` (`= 45`) |
| `nonrootScan` | `1 ≤ m < H` | `64 * (H - m) + 36` |
| `nonrootDown` | `1 ≤ m < H` | `64 * (H - m) + 18` |
| `nonrootMatch` | `1 ≤ m < H` | `64 * (H - m) + 18` |

Then the **single pinned** remaining ordinary potential `Φ_ord` (no `chainReserve`, no extra counters, no external slack) is:

$$
\Phi_{\mathrm{ord}}(d, a, pt, u) :=
4\bigl(\mathrm{testsQ}(H) - U_Q\bigr)
+ 7\bigl(\mathrm{probesT}(H) - U_T\bigr)
+ 2560\bigl(24500 - U_I\bigr)
+ 700\bigl(\mathrm{slotsF}(H) - U_F\bigr)
+ 2630\bigl(\mathrm{tipsL}(H) - U_{\mathrm{tip}}\bigr)
+ \mathrm{credit}(u)
+ \mathrm{phaseReserve}(H, m, pt),
$$

where `credit u = 206 * (count u).toNat + 65536 * (14 - pad u)` (`SignLogCapWalkDebit2752.credit`), and `BudgetOK d a pt u b` is:
1. `b.pairs = (slotsF H - tipsL H) - U_int(d, a)`,
2. `b.menus = tipsL H - U_tip(d, a)`,
3. `b.offers = (OwnerOffer.count u).toNat`,
4. `Φ_ord(d, a, pt, u) ≤ b.ordinary`.

**Initiality Check at `t₀` (`a = empty`, `pt = rootFresh 0`, `(count t₀).toNat = 1150000`, `pad t₀ = 0`)**:
`(budget H).ordinary - Φ_ord(d, empty, rootFresh 0, t₀) = (764 - 700) * slotsF H - 64 * H = 64 * (slotsF H - H)`, which equals `3,514,368` (`H = 4`), `3,610,560` (`H = 5`), and `4,071,296` (`H = 6`) (`measured`) — all positive!

**Complete 20-Row Self-Contained Potential Table (`cost_ord + Φ_ord(next) ≤ Φ_ord(curr)` using ONLY `Φ_ord`)**:

| Cut / Transition | `m → m'` | `cost_ord` | Non-reserve `Φ_ord` drop | `phaseReserve` (`curr → next`) | Net margin `Φ(curr) - (cost + Φ(next))` |
|---|---|---:|---:|---:|---:|
| `7a` `rootFresh → nonrootSeek` | `0 → 1` | `13` | `0` | `64H → 64(H-1)+51` | **`0` (exact)** |
| `1a` `nonrootSeek` (full) `→ Returned` | `m` (exit) | `8` | — | `64(H-m)+51` (`≥ 51`) | **`≥ 43`** |
| `1b-tip` `nonrootSeek → tipAt` | `H → H` | `6` | `0` | `51 → 45` | **`0` (exact)** |
| `1b-fresh` `nonrootSeek → nonrootSeek` | `m → m+1` | `18` | `0` | `64(H-m)+51 → 64(H-m-1)+51` | **`46`** |
| `1b-saved` `nonrootSeek → nonrootScan` | `m → m` | `15` | `0` | `64(H-m)+51 → 64(H-m)+36` | **`0` (exact)** |
| `2` `tipAt → childBack` (`r ≥ d.count`) | `H → H-1` | `7c + 1838` | `7c + 2630 + 700` | `45 → 64 + 42` (`+61`) | **`1,431`** |
| `7d` `childBack` (`r ≥ 2`) `→ nonrootScan` | `m → m` | `6` | `0` | `64(H-m)+42 → 64(H-m)+36` | **`0` (exact)** |
| `3` `nonrootScan` (hit) `→ nonrootMatch` | `m → m` | `4v + 18` | `4v` (`ΔU_Q = v`) | `64(H-m)+36 → 64(H-m)+18` | **`0` (exact)** |
| `4` `nonrootScan` (exhaust) `→ nonrootDown` | `m → m` | `4rem + 18` | `4rem` (`ΔU_Q = rem`) | `64(H-m)+36 → 64(H-m)+18` | **`0` (exact)** |
| `4b` `nonrootDown → nonrootSeek` | `m → m+1` | `18` | `0` | `64(H-m)+18 → 64(H-m-1)+51` | **`13`** |
| `5` `nonrootMatch` (`r ≥ 4`) `→ childBack` | `m → m-1` | `7c + 72` | `7c + 700` | `64(H-m)+18 → 64(H-m+1)+42` (`+88`) | **`540`** |
| `6a` `nonrootMatch` (`r ∈ {2,3}`, accept) `→ childBack` | `1 → 0` | `2630` | `2560 + 700` | `64(H-1)+18 → 64H+34` (`+80`) | **`550`** |
| `6b` `nonrootMatch` (`r ∈ {2,3}`, reject) `→ Returned` | `1` (exit) | `2630` | `≥ 2560 + 700` | `64(H-1)+18` (`≥ 210`) | **`≥ 840`** |
| `7b-empty` `childBack` (`r=1`) `→ rootFresh` | `0 → 0` | `≤ 33` | `0` | `64H + 34 → 64H` | **`≥ 1`** |
| `7b-hit` `childBack` (`r=1`) `→ atOffer` | `0 → 0` | `≤ 34` | `0` | `64H + 34 → 64H` | **`≥ 0` (exact at `34`)** |
| `8a` `atOffer` (status `0`, more) `→ rootPending` | `0 → 0` | `offerCost` | `offerCost + 56` (`Δcredit`) | `64H → 64H + 38` (`+38`) | **`18`** |
| `8b/8c/8d` `atOffer` (exit / veto / win) `→ Returned` | `0` (exit) | `offerCost` | `≥ offerCost + 56` (`credit`) | `64H` (`≥ 256`) | **`≥ 312`** |
| `9` `atOffer` (`count = 0`) `→ Returned` | `0` (exit) | `5` | `≥ 65536` (`pad < 14`) | `64H` (`≥ 256`) | **`≥ 65,787`** |
| `7c-hit` `rootPending → atOffer` | `0 → 0` | `≤ 38` | `0` | `64H + 38 → 64H` | **`≥ 0` (exact at `38`)** |
| `7c-empty` `rootPending → rootFresh` | `0 → 0` | `≤ 37` | `0` | `64H + 38 → 64H` | **`≥ 1`** |

---

### 2.2 Proof of Initiality (`Source` + `Start` → `LiveAt ctx (budget H) t₀`)

Let `source : Source z tree h mark fs i j p s` and `start : Start z tree h mark fs i j p s t₀`. Unpack:
- From `source`: `⟨old, pay, dec, scanAt, sel, paid, decSteps, ring, tab⟩ := source`, where `ring : Ring extra old dec p (2^25 - (i+1)) (26 - (j+1)) s` and `tab : Tables s` (giving `OfferZero.Table s` and `PathData.Table s`).
- From `start`: `search : SearchStart d s t₀`, `installed : Installation d t₀` (`∃ v, v.pc = d.entry ∧ v.getReg .x2 = 0x18d0 ∧ v.getReg .x1 = d.link ∧ v.getReg .x11 = v.getMem 4320 ∧ Ready d v t₀ ∧ Steps image v (d.cost + 390) (d.cost + 390) t₀`), and `retry : Retry z tree h mark fs i j p t₀`.

We establish each component of `LiveAt ctx (budget H) t₀` at `a₀ := OwnerAccount.empty` and `pt₀ := OwnerPoint.rootFresh 0 ...`:

1. **`WalkCtx` (`ctx`)**:
   - `OwnerStart.tip_inputs search` (`SignLogCapOwnerKeep2752:51`) yields `Menu.Table t₀`, `∀ m < 2, MenuMiss.degree t₀ m ≤ 7`, and `∀ o < d.count, Menu.Clear o t₀`.
   - `treeSeek` and `treeLink` hold by `cases p` / `cases height p <;> rfl`.

2. **`PhysicalState d h t₀ OwnerAccount.empty t₀`**:
   - `valid`: `a₀.c r = 0 ≤ L.cap r` and `a₀.swept r = 0 ≤ L.cap (2*r)^2`.
   - `store`: `Store.start ready v_pc v_steps : Store d t₀ (fun _ => 0)` (`SignLogCapWalkStore2752:26`).
   - `heads2`, `heads3`: for `r ∈ {2, 3}`, `Ready.heads_zero` (`SignLogOwnerSearchPair2752:47`) + `LogHeads.cleared_cell` (`SignLogOwnerEmptyChains2752:16`) give `∀ b : Fin 128, pointer t₀ (head (L.limit r) b) = 0`, so `Heads.zero L (by decide) (by cases d <;> rfl)` (`SignLogCapWalkHeadKeep2752:20`) yields `Heads t₀ (head (L.limit r)) (RowUsed L (fun _ => 0) r) (fun _ => []) (head (L.limit r))`.
   - `cache` & `frozen`: `Menu.Clear o t₀` (`o < d.count`) + untouched higher slices give `∀ key : Key, t₀.getMem (key.addr + 56) = 0`, so `ChildInsert.emptyCache h t₀ t₀` (`SignLogCapMenuKey2752:86`) gives `CacheOK h t₀ t₀`; `Frozen t₀ t₀` holds reflexively (`fun _ _ => rfl`).
   - `rootLeft`: `ready.innerAt 1` gives `word t₀ 0x101040 16 = 0x101080`.

3. **`TreeRegs t₀` & `OwnerPoint.rootFresh 0`**:
   - `Ready.childReady ready v_stack v_pos : ChildReady t₀` (`SignLogCapChildStartup2752:43`), and `ready.seek.{ctrl, root, pass}` give `t₀.getReg .x3 = 0x100000`, `t₀.getReg .x6 = 0x101040`, `t₀.getReg .x7 = 0`, `t₀.pc = d.seek`, `t₀.getReg .x4 = 0x101040`.
   - `ready` initializes `t₀.getMem (framePtr r + 24) = 0` for all `1 ≤ r < 2 * d.count`:
     - At `r = 1`: `word t₀ 0x101040 24 = 0` and `word t₀ 0x101040 28 = 0`, giving `RootFresh t₀ 0x101040 0` (with `FreshDraw.owner_root_valid`) and `OwnerLengths empty 1 0 0`.
     - At `2 ≤ r < d.count`: `OwnerControl t₀ r 0 0`, `OwnerLengths empty r 0 0`, and `swept r = 0 = tested 0 0` give `OwnerIdle empty t₀ r 0`, hence `OwnerAllRows d empty t₀`.

4. **`RetainedState` & `BudgetOK`**:
   - `retry` is `start.retry`.
   - `raLink`: `ready.link` + `v.getReg .x1 = d.link` + `ctx.treeLink` give `t₀.getMem 0x100000 = l.link`.
   - `header`: `PathWire.Header.of_seek search.ready` (`SignPathSelectors.lean:51`) applied to `PathData.Table t₀` (transported from `tab` via `search.storage` on `≥ 0x800000`).
   - `decodeRow` & `ringPath`: `ring` establishes `s.getMem 4368 = HT3.word r_row` and `s.getMem 0x1908 = HT3.dst (ownerStart k)`, preserved to `t₀` by `search.ready.fields 4368` and `search.ready.saved 0x1908`.
   - `offerTable`: `OfferZero.Table s` (`[0x28200, 0x28300)`) from `tab` transports across `search.storage` (`InputStorage`).
   - `padLt` & `debitLe`: `Dispatched` (`SignLogOwnerDispatchTree2752:85`) writes `0x18f8 := 0` (`pad t₀ = 0 < 14`), preserved by `ready.frame`, and `ready` writes `(count t₀).toNat = 1150000` at `0x100010`.
   - `BudgetOK d empty pt₀ t₀ (budget H)` holds by direct evaluation (`U_int = U_tip = U_Q = U_T = U_I = 0`, `(count t₀).toNat = 1150000`, `Φ_ord ≤ (budget H).ordinary`).

---

### 2.3 Five Reusable Transport & `Steps image` Lemmas (Used Across All Cuts)

> [!TIP]
> **Implementation Shortcut for `opus-b1` — Getting `Steps SignerLog.image` Instead of `Prefix` on `.plain` Cuts:**
> `Edge.step` requires `FixedSegment SignerLog.image h post u blocks ordinary`, so `.plain` (`0`-block) windows must supply `Steps SignerLog.image u k c t` (via `FixedSegment.steps`), **not** `Prefix` (which erases block count). Every existing `Prefix` helper in `SignLogCapChild*2752` / `SignLogCapPop2752` already computes the exact `Steps SignerLog.image` witness internally:
> - In `SignLogCapChildRange2752:44`, `(OwnerWalk.transfer old new check run le_rfl).1` is already `Steps SignerLog.image u 9 9 v`!
> - In `SignLogCapChildDispatch2752:38`, `LogRows.call_scan` (`1` step, `SignLogCapWalkBucket2752` sibling `SignLogOwnerCallSites2752:37`) + `(slice_run Scan.scanSite free run).1` (`3` steps) gives `Steps SignerLog.image v 4 4 w` (`paidToPartners : Steps SignerLog.image u 13 13 w`)!
> - At the root (`0x101040`), `rootWindow (.owner l) : CapSeekWindow SignerLog.image l.seek` (`SignLogCapRootWindow2752:14`) already feeds `root_fresh_descend` (`13` steps), `child_return_fresh_scan` (`15` steps), `reload_resumed_with_step` (`19` steps), and `advance_half_step` (`4` steps) directly in `Steps SignerLog.image`! Combining `LogRows.call_scan` (`1` step) + `(slice_run Scan.scanSite clear_owner run).1` (`≤ 13` steps) + `Orient.{left,right}` (`5` steps) gives the entire root cycle directly in `Steps SignerLog.image`!

The five memory-frame transport facts (checked across all `H ∈ {4, 5, 6}` by `Suite L2` of `tools/falsify_owner_walk_live.py`):
- **F1 (`TopSeek.Kept u t`)**: `t.mem = u.mem` and `t.regs` agree outside `TopSeek.scratch`. Preserves `PhysicalState` (`Store.kept`, `Heads.move`), `RetainedState`, `TreeRegs`, `OwnerStack.kept`, and `OwnerAllRows.kept`.
- **F2 (Nonroot control-word write `∀ z, z ≠ framePtr r + 24 → t.getMem z = u.getMem z` for `2 ≤ r < d.count`)**: `0x101080 ≤ (framePtr r + 24).toNat < 0x103000`, so it misses `0x101040 + 16`, `0x101040 + 24`, every `framePtr r' + 24` (`r' ≠ r`), all arena records `≥ 0x104000`, all 128-bucket head arrays, `[0x80000, 0x100000)`, `[0x100000, 0x100018)`, `0x18f8`, `0x2008`, and all `Protected` words. Preserves `Store` (`Store.cursor`), both `Heads` (`Heads.move`), `CacheOK`, `Frozen`, `RetainedState`, `OwnerStack.scan` (for ancestors `< r`), and `OwnerOthers.scan`.
- **F3 (Root cursor/step write `∀ z, z ≠ 0x101058 → t.getMem z = u.getMem z`)**: `0x101058 = framePtr 1 + 24` misses `0x101040 + 16` (`rootLeft`), every nonroot frame `r ≥ 2` (`≥ 0x101080`), all arena records `≥ 0x104000`, both `Heads` banks, `CacheOK`, `Frozen`, and `RetainedState`.
- **F4 (Nonroot arena + END save at `r ≥ 4`, `Store.leaf` or `Store.deep`)**: writes onlyInside `[0x2000, 0x2060)`, `[0x80000, 0x100000)` (via `Silent`/`CacheOK` on tips), the new 32-byte slot `[L.slot r (c r), L.slot r (c r) + 32)`, at most one old twin's `+24` dword in row `r`, and `framePtr r + 0` (`END`). Because `r ≥ 4` implies `L.base r ≥ L.base 4 > L.limit 3 + 512`, both `r ∈ {2, 3}` `Heads` banks are untouched (`Heads.move`); `Protected`, `0x100000..0x100018`, `0x18f8`, `4320..4376`, `0x1908`, `PathData.Table`, `OfferZero.Table`, and every `framePtr r' + 24` (`1 ≤ r' < 2 * d.count`, since offset `24 ≠ 0`) are untouched!
- **F5 (Callback `Done l u t ans`)**: `Done.frame` preserves every dword outside `[0x2000, 0x2060) ∪ [0x50000, 0x50040) ∪ [0x100010, 0x100070) ∪ {0x18f8, 0x2008}` (`SignHT0Return.lean`). Thus every dword in `[0x80000, 0x100010)` (menu cache, `0x100000` link, `0x100008` posSave) and `≥ 0x100070` (all node frames `0x101040..0x103000`, all arena records, all `+16` child links, all `+28` bucket links, both 128-bucket head arrays, `PathData.Table`) is **identically equal** in `t` and `u`!

---

### 2.4 Worked Proof of Preservation / Clean Exit (`Edge`) at Every Cut

#### Cut 1 — `full` (and Nonfull Dispatch) at `OwnerPoint.nonrootSeek r depth`
- **State**: `u.pc = d.seek = l.seek`, `u.getReg .x4 = framePtr r`, `stack : OwnerStack d a u r (depth + 1)` (giving `2 ≤ r < 2 * d.count` and `depth + 1 ≤ H`), `TreeRegs u`, `phys.store : Store d u a.c`, `retained.raLink : u.getMem 0x100000 = l.link`.
- **Apply `Store.dispatch`** (`SignLogCapWalkFull2752:21`):
  - **Case 1a (`full` cut — `.inl`)**: yields `t` with `Steps image u 8 8 t` and `out : Miss l u t`.
    - `Miss.returned out retained.retry ctx.treeLink.symm regs.ready.stack` (`SignLogCapWalkExit2752:25`) proves `Returned z tree h mark fs i j p t` (specifically `.inr`: `Retry`, `t.pc = (height p).link`, `t.getReg .x2 = 0x18d0`, `t.getReg .x10 = 0`).
    - Since `phaseReserve(H, m, nonrootSeek) = 64*(H-m)+51 ≥ 51 ≥ 8`, `8 ≤ Φ_ord(curr) ≤ b.ordinary`, so `terminal run (by decide) (by omega) ret` closes `Edge` immediately! *(No exhausted child is ever re-entered.)*
  - **Case 1b (Nonfull — `.inr`)**: yields `room : a.c r < L.cap r` and `v` with `Steps image u 6 6 v`, `TopSeek.Kept u v`, `v.getReg .x4 = framePtr r`, and `v.pc = loc l.seek (if TopSeek.tip u then 65 else 6)`.
    - **If `d.count ≤ r` (tip, `m = H`)**: `TopSeek.tip u = true` (`framePtr r + 16 = 0`). By **F1**, `StateInv` holds at `v` for `pt' := .tipAt r depth ...`; `Ticket.plain` with `n = 6` drops `phaseReserve` from `51` to `45` (`6 + Φ_ord(pt') = Φ_ord(pt)`).
    - **If `r < d.count` (internal, `2 ≤ r < d.count`, `1 ≤ m < H`)**: `rows r` gives either:
      1. `OwnerIdle a u r step` (`CUR(r) = 0`): `Parent.descendPaid` (`SignLogCapWalkRow2752:67`, `18` cycles from `u`, `Kept`) pushes `OwnerWaiting d a u r step` (recording `room : a.c r < L.cap r`!) onto `stack` to reach `pt' := .nonrootSeek (supplier r step) (depth + 1)` at `v'` (`m' = m + 1`). By **F1**, `StateInv` holds; `phaseReserve` drops from `64*(H-m)+51` to `64*(H-m-1)+51` (`-64`), paying `18 ≤ 64` (margin `+46`).
      2. `OwnerScanning d a u r step off (partnerWord L r step off)` with `0 < off ≤ width step`: `Row.pendingPaid` (`SignLogCapWalkRow2752:77`, `15` cycles from `u`, `Kept`) reaches `pt' := .nonrootScan r depth step off ...` at `loc l.seek 24`. By **F1**, `StateInv` holds; `phaseReserve` drops from `64*(H-m)+51` to `64*(H-m)+36` (`15 + Φ_ord(pt') = Φ_ord(pt)`).

#### Cut 2 — `tip` at `OwnerPoint.tipAt r depth`
- **State**: `u.pc = loc l.seek 65`, `u.getReg .x4 = framePtr r`, `d.count ≤ r < 2 * d.count` (`m = H`, note `d.count ≥ 16`, so `r ≥ 16 ≥ 4`!), `room : a.c r < L.cap r`, `TreeRegs u`, `ctx.{menuTable, menuDegree}`.
- **Apply `Store.leaf`** (`SignLogCapWalkLeafSave2752:22`): yields `u_mid, t` with:
  - `Leg h u t 49 (7 * a.c r + 1838)`,
  - `CacheOK h t₀ t`, `Frozen t₀ t`, `Retained u t`, `Heap.Update u t r 1`, and `Store d t (bump a.c r)`.
- **Register & Frame Preservation**: `OwnerMenu.Result` gives `t.pc = loc l.seek 18` (`x7 = 0` → `OwnerTip.dispatch` returns to `p + 28` → `loc l.seek 18`), preserves `Saved` (`x2, x3, x4, x6, x7, x27`), restores hash ports `x5, x10, x11, x12`, and preserves `0x2008` and `0x100008` (`TreeRegs t` holds! Note `x26` may become `1` on a tip twin match, which `TreeRegs` permits). By **F4** (`r ≥ 16 ≥ 4`), `heads2`, `heads3`, and `RetainedState` transport unchanged to `t`.
- **Spine Pop**: `stack` is `.push parentStack wait` with `r = supplier wait.r wait.step` (`wait.r = r / 2 ≥ 8 ≥ 2`, `m' = H - 1 ≥ 3`). `wait.lens` (`OwnerLengths a wait.r wait.step 0`) becomes `OwnerLengths (a.bump r) wait.r wait.step 1` (`Lengths.bump`), while `parentStack` and `OwnerOthers` (`r' ≠ wait.r` and `< d.count ≤ r`) keep their control words and child lengths, landing at `pt' := .childBack wait.r depth wait.step`.
- **Budget (`Ticket.menu`, `n = 7 * a.c r + 1838`)**:
  - `b.menus` drops by `1` (`U_tip` increases by `1`); `b.pairs` and `b.offers` are unchanged.
  - `r ≥ 16 ≥ 4` is in `U_T` (`twins_step` releases `7 * a.c r`), `U_tip` releases `2630`, `U_F` releases `700`, and `phaseReserve` changes from `45` (`tipAt` at `H`) to `64 + 42 = 106` (`childBack` at `H - 1`, `+61`), so `(7 * a.c r + 1838) + Φ_ord(pt') = Φ_ord(pt) - 1431 ≤ Φ_ord(pt)`.

#### Cuts 3 & 4 — `partner hit` and `exhaustion` at `OwnerPoint.nonrootScan r depth step off`, plus `nonrootDown`
- **State**: `u.pc = loc l.seek 24`, `2 ≤ r < d.count` (`1 ≤ m < H`), `room : a.c r < L.cap r`, `scan : OwnerScanning d a u r step off cur` (`off ≤ width step`, `a.c (supplier r step) = step / 2 + 1`, `a.c (peer r step) = width step`), `atRow : AtRow d s_pre u r step off`.
- **13-Cycle Range & Tag Setup**: `paidToPartners` (`9` steps from `SignLogCapChildRange2752` `.1` + `4` steps from `SignLogCapChildDispatch2752` `.1`) reaches `w` at `w.pc = loc l.seek 39` with `w.mem = u.mem`, `w.getReg .x20 = slot(supplier r step, step/2)`, `w.getReg .x21 = label(x20)`, `w.getReg .x16 = slot(peer r step, off)`, `w.getReg .x22 = slot(peer r step, width step)`.
- Let `rem := width step - off`. Compare `w.getReg .x21` against `label(slot(peer r step, off + k_rel))` for `0 ≤ k_rel < rem`:
  - **Cut 3 (`partner hit` — least `n < rem` matches)**:
    - Apply **`paidFound`** (`SignLogCapWalkPartner2752:51`): `4 * n + 9` cycles (total `13 + 4 * n + 9 = 4 * (n + 1) + 18` cycles; write `v := n + 1 ≥ 1`).
    - Reaches `t.pc = loc l.seek 90`, writes `replaceWord32 (u.getMem (framePtr r + 24)) 1 ((slot(peer, off + v)).truncate 32)` (keeping `STEP(r) = step` and setting `CUR(r) = partnerWord L r step (off + v)` with `1 ≤ off + v ≤ width step`!), and sets `(t.getReg .x17, t.getReg .x18)` to `(draw_slot, hit_slot)` if `step % 2 = 0` else `(hit_slot, draw_slot)`.
    - Both `draw_slot` (index `step / 2 < step / 2 + 1 = a.c (supplier r step)`) and `hit_slot` (index `off + n < width step = a.c (peer r step)`) have `remaining d (2*r) = remaining d r - 1`, so both satisfy `AtDepth L a.c (remaining d) (remaining d r - 1)`!
    - Update `a' := a.scan r v`: `a'.swept r = tested step off + v = tested step (off + v) ≤ L.cap (2*r)^2` (`tested_scan`, `tested_bound` in `SignLogCapWalkCursor2752:13–24`). By **F2**, `Store.cursor`, `Heads.move`, `OwnerStack.scan`, `OwnerOthers.scan`, `RetainedState`, and `TreeRegs` all hold at `pt' := .nonrootMatch r depth step (off + v)`.
    - **Budget (`Ticket.plain`, `n_ord = 4 * v + 18`)**: `U_Q` increases by `v` (releasing `4 * v`), and `phaseReserve` drops from `64*(H-m) + 36` (`nonrootScan`) to `64*(H-m) + 18` (`nonrootMatch`, releasing `18`), so `(4 * v + 18) + Φ_ord(pt') = Φ_ord(pt)`!
  - **Cut 4 (`exhaustion` — all `rem = width step - off` partners differ, including `rem = 0`)**:
    - Apply **`paidExhausted_range`** (`SignLogCapWalkPartner2752:70`): `4 * rem + 5` cycles (total `13 + 4 * rem + 5 = 4 * rem + 18` cycles).
    - Reaches `t.pc = l.seek`, writes `incWord` (`STEP(r) := step + 1`, `CUR(r) := 0`), and updates `a' := a.scan r rem` so `a'.swept r = tested step off + (width step - off) = tested step (width step) = tested (step + 1) 0` (`tested_advance` in `SignLogCapWalkCursor2752:16`)!
    - Since `OwnerLengths a r step 1` equals `OwnerLengths a' r (step + 1) 0` (`Lengths.next`), row `r` is now `OwnerIdle a' t r (step + 1)`! By **F2**, `StateInv` holds at `pt' := .nonrootDown r depth (step + 1)`.
    - **Budget (`Ticket.plain`, `n_ord = 4 * rem + 18`)**: `U_Q` increases by `rem` (releasing `4 * rem`), and `phaseReserve` drops from `64*(H-m) + 36` (`nonrootScan`) to `64*(H-m) + 18` (`nonrootDown`, releasing `18`), so `(4 * rem + 18) + Φ_ord(pt') = Φ_ord(pt)`!
    - **Cut 4b (`nonrootDown → nonrootSeek`)**: From `nonrootDown`, `Parent.descendPaid` (`18` cycles, `Ticket.plain`) pushes `OwnerWaiting d a' t r (step + 1)` onto `stack` and reaches `pt'' := .nonrootSeek (supplier r (step + 1)) (depth + 1)` (`m' = m + 1`). `phaseReserve` drops from `64*(H-m) + 18` to `64*(H-m-1) + 51 = 64*(H-m) - 13`, releasing `31 ≥ 18` (`18 + Φ_ord(pt'') = Φ_ord(pt') - 13 ≤ Φ_ord(pt')`)!

#### Cut 5 — `deep save` at `OwnerPoint.nonrootMatch r depth step off` (`4 ≤ r < d.count`, `2 ≤ m < H`)
- **State**: `u.pc = loc l.seek 90`, `u.getReg .x4 = framePtr r`, `4 ≤ r < d.count`, `room : a.c r < L.cap r`, `remaining d r = (remaining d r - 1) + 1`, `pt.left, pt.right : AtDepth L a.c (remaining d) (remaining d r - 1)`.
- **Apply `Store.deep`** (`SignLogCapWalkDeepSave2752:22`): yields `t` with:
  - `Leg h u t 1 (7 * a.c r + 72)`,
  - `t.pc = loc l.seek 18`, `ChildReady t`, `t.getReg .x4 = framePtr r`, `t.getReg .x7 = 0`, `t.getReg .x6 = 0x101040`, `t.getReg .x3 = 0x100000` (`TreeRegs t` holds!),
  - `CacheOK h t₀ t`, `Frozen t₀ t`, `ControlMemory u t`, `Heap.Update u t r 1`, and `Store d t (bump a.c r)`.
- By **F4** (`r ≥ 4`), `heads2`, `heads3`, `RetainedState`, `parentStack`, and `OwnerOthers` all survive unchanged; popping `stack` yields `pt' := .childBack wait.r depth wait.step` (`m' = m - 1 ≥ 1`).
- **Budget (`Ticket.pair`, `n = 7 * a.c r + 72`)**: `b.pairs` drops by `1` (`U_int` increases by `1`), `r ≥ 4` is in `U_T` (`twins_step` releases `7 * a.c r`), `U_F` releases `700`, and `phaseReserve` changes from `64*(H-m)+18` to `64*(H-m+1)+42` (`+88`), so `(7 * a.c r + 72) + Φ_ord(pt') = Φ_ord(pt) - 540 ≤ Φ_ord(pt)`.

#### Cuts 6a & 6b — Both `indexed` Outcomes at `OwnerPoint.nonrootMatch r 0 step off` (`r ∈ {2, 3}`, `m = 1`)
- **State**: `u.pc = loc l.seek 90`, `u.getReg .x4 = framePtr r` (`r ∈ {2, 3}`, so `depth = 0`, `m = 1`, `stack = .push .root wait` with `wait.r = 1`, `r = supplier 1 wait.step`, `a.c r = wait.step / 2 < 12250`), `remaining d r = H - 1 = (H - 2) + 1`.
- **Step 1 (`Slots.insert`, `SignLogCapWalkIndexed2752:24`)**: `Store.pair` supplies `PairReady u` and `HT3.Matched.Table u (a.c r) 128` (`parentMod d r = 128`). `Slots.insert` yields `u₁` with:
  - `Leg h u u₁ 1 59`, `u₁.pc = l.seek + 528`,
  - `b_idx : Fin 128` with `u₁.getReg .x16 = BitVec.ofNat 64 b_idx.val`,
  - `ChildReady u₁`, `CacheOK h t₀ u₁`, `Frozen t₀ u₁`, `same : PairMemory u u₁`,
  - `u₁.getReg .x8 = TopHash.slot u` (`= BitVec.ofNat 64 (L.slot r (a.c r))`), `pointer u₁ (x8 + 28) = 0`, and `Slots (AtDepth L (bump a.c r) (remaining d)) u₁`.
  - `Heads.allocated` (`SignLogCapWalkHeadKeep2752:30`) transports **both** `heads2` and `heads3` across `same : PairMemory u u₁`, additionally proving `∀ m_b : Fin 128, ends_r m_b ≠ x8 + 28` and `∀ m_b : Fin 128, ends_{5-r} m_b ≠ x8 + 28`!
- **Step 2 (`publish`, `SignLogCapWalkPublish2752:24`)**: Using `Chain u₁ (bucket u₁) (ps_r b_idx) (ends_r b_idx)` from `heads_r.bank.chain b_idx`:
  - **Cut 6a (`Accept u₁ (ps_r b_idx) 256` — `.inl`)**:
    - Yields `t₀_ins` and `t := (Site.owner l).returned t₀_ins` with `Leg h u₁ t 0 2571` (total `Leg h u t 1 2630`), `ins : Inserted (.owner l) u₁ t₀_ins (ends_r b_idx)`, and `sz : (ps_r b_idx ++ [x8]).length ≤ 256`.
    - **Directory preservation**: On `t₀_ins`, `Heads.publish` (`SignLogCapWalkBank2752:36`) extends `heads_r` to `RowUsed L (bump a.c r) r` with `sz ≤ 256`, and `Heads.peer` (`SignLogCapWalkBank2752:29`) preserves `heads_{5-r}` (since `ends_r b_idx` is inside row `r`'s allocation, disjoint from `ends_{5-r} m_b` in row `5 - r`). Then `returned` writes only `framePtr r + 4` (`END := x8 + 32 < 0x103000`), preserving all pointers `≥ 0x104000` (`Heads.move`).
    - **`Store` & `Slots` preservation**: Neither `setWord32 (ends_r b_idx)` (at a head `≥ L.limit r` or at `p_old + 28` whose aligned dword is `p_old + 24 ≠ x + 16`) nor `setWord32 (framePtr r + 4)` touches any `x + 16` or `[0x80000, 0x100000)`, so `Slots.move` + `Heap.Update u t r 1` + `Store.save` give `Store d t (bump a.c r)`!
    - **Tag & Spine Pop**: `pointer t (x8 + 24) = BitVec.ofNat 64 b_idx.val` (`cutTag` preserved across `ends_r b_idx` and `END`), `TreeRegs t` holds (`RegsPreserved [.x1,.x9,.x16,.x17,.x18,.x19]`), `RetainedState` holds, and popping `.push .root wait` lands at `pt' := .childBack 1 0 wait.step` (`m' = 0`)!
    - **Budget (`Ticket.pair`, `n = 2630`)**: `b.pairs` drops by `1`, `U_I = a.c 2 + a.c 3` increases by `1` (releasing `2560`), `U_F` increases by `1` (releasing `700`), and `phaseReserve` changes from `64*(H-1)+18` (`nonrootMatch` at `m=1`) to `64*H+34` (`childBack` at `m'=0`, `+80`), so `2630 + Φ_ord(pt') = Φ_ord(pt) - 550 ≤ Φ_ord(pt)`.
  - **Cut 6b (`¬ Accept u₁ (ps_r b_idx) 256` — `.inr`, duplicate 120+120-bit limbs OR 256-chain cap)**:
    - Yields `t₁` with `Leg h u₁ t₁ 0 2568`, `t₁.pc = d.miss = l.pc 55`, `t₁.mem = u₁.mem`, and `RegsPreserved [.x1,.x9,.x16,.x17,.x18,.x19] u₁ t₁`.
    - Since `.x2` and `.x3` are not in `[.x1,.x9,.x16,.x17,.x18,.x19]`, `t₁.getReg .x2 = 0x18d0` and `t₁.getReg .x3 = 0x100000`, while `t₁.mem = u₁.mem` preserves `Protected` (`Retry.move`) and `t₁.getMem 0x100000 = l.link`!
    - Compose with `miss` (`SignLogCapWalkMiss2752:24`, `3` steps: `t₁ → t₂`, `Miss l t₁ t₂`): `Leg h u t₂ 1 (59 + 2568 + 3) = Leg h u t₂ 1 2630`, where `Miss.returned` proves `Returned z tree h mark fs i j p t₂` (`.inr`)! Since `a.c r < 12250`, `24500 - U_I ≥ 1` and `slotsF H - U_F ≥ 1`, so `2630 ≤ 2560 + 700 ≤ Φ_ord(pt) ≤ b.ordinary`; `Edge.step .pair 2630` exits cleanly to `Returned.inr`!

#### Cuts 7a, 7b, 7c, 7d — `root cursor` (`rootFresh`, `childBack` at Root & Deep, `rootPending`)
- **Cut 7a (`rootFresh step`, `m = 0 → 1`)**:
  - `root_fresh_descend (rootWindow (.owner l))` (`13` steps in `Steps SignerLog.image`, `TopSeek.Kept u t`) reaches `t.pc = d.seek`, `t.getReg .x4 = framePtr (supplier 1 step)`. Push `OwnerWaiting d a u 1 step` onto `.root` → `pt' := .nonrootSeek (supplier 1 step) 0` (`m' = 1`).
  - **Budget (`Ticket.plain`, `n = 13`)**: `phaseReserve` drops from `64*H` to `64*(H-1)+51 = 64*H - 13`, so `13 + Φ_ord(pt') = Φ_ord(pt)` (including at `step = 24500`, where the very next step at `nonrootSeek` hits Cut 1a `full` and exits cleanly in `8` cycles!).
- **Cut 7b (`childBack 1 0 step`, `m = 0 → 0` — fresh child return to root)**:
  - `child_return_fresh_scan (rootWindow (.owner l))` (`15` steps, `Kept`) sets `x4 = 0x101040`, `x20 = slot(supplier 1 step, step / 2)`, `x8 = framePtr (peer 1 step)`, `x13 = step`, `x14 = step % 2`. By `pt.tag rfl`, `pointer (x20 + 24) = b_idx.val` (`b_idx : Fin 128`), so `firstSlot = head (L.limit (peer 1 step)) b_idx`, whose chain in `heads_{peer}` is `ps_peer b_idx` (`length ≤ 256`).
  - Call `0x3c18` (`call_scan` `1` step + `Scan.scan` `≤ 13` steps):
    - **Empty chain (`ps_peer b_idx = []`)**: `advance_half_step (rootWindow (.owner l))` (`4` steps; total `c ≤ 33` steps, `ExceptRootOwner`) writes `STEP(1) := step + 1, CUR(1) := 0` at `0x101058`. By **F3** and `Lengths.next`, `StateInv` holds at `pt' := .rootFresh (step + 1)`. **Budget (`.plain`, `c ≤ 33`)**: `phaseReserve` drops from `64*H + 34` to `64*H`, so `c + Φ_ord(pt') ≤ Φ_ord(pt) - 1 ≤ Φ_ord(pt)`!
    - **Nonempty chain (`ps_peer b_idx = q :: qs`)**: `Orient.{left,right}` (`5` steps; total `c ≤ 34` steps) reaches `t.pc = l.base`, writes `CUR(1) := (q + 28).truncate 32 ≠ 0` at `0x10105c`, preserves `Held t (RowUsed L a.c (peer 1 step)) qs (ends_peer b_idx)`, places `(x17, x18)` = ordered pair of `x20` and `q` (both in `AtDepth L a.c (remaining d) (H - 1)`!), and preserves `OfferRegs t₀ t` + `RetainedState` + `PhysicalState` (**F3**) → `pt' := .atOffer step qs (ends_peer b_idx)`. **Budget (`.plain`, `c ≤ 34`)**: `phaseReserve` drops from `64*H + 34` to `64*H`, so `c + Φ_ord(pt') ≤ Φ_ord(pt)`!
- **Cut 7c (`rootPending step xs endPtr`, `m = 0 → 0` — resumed root cursor after callback)**:
  - `reload_resumed_with_step (rootWindow (.owner l))` (`19` steps, `Kept`, using `held.nz : CUR(1) ≠ 0`) + `call_scan` (`1` step) + `Scan.scan` (`≤ 13` steps):
    - **Empty suffix (`xs = []`)**: `advance_half_step` (`4` steps; total `c ≤ 37` steps) → `pt' := .rootFresh (step + 1)`. **Budget (`.plain`, `c ≤ 37`)**: `phaseReserve` drops from `64*H + 38` to `64*H`, so `c + Φ_ord(pt') ≤ Φ_ord(pt) - 1 ≤ Φ_ord(pt)`!
    - **Nonempty suffix (`xs = q :: qs`)**: `Orient.{left,right}` (`5` steps; total `c ≤ 38` steps) → `pt' := .atOffer step qs endPtr`. **Budget (`.plain`, `c ≤ 38`)**: `phaseReserve` drops from `64*H + 38` to `64*H`, so `c + Φ_ord(pt') ≤ Φ_ord(pt)`!
- **Cut 7d (`childBack r depth step` with `2 ≤ r < d.count`, `m = depth ≥ 1 → m`)**:
  - `Parent.returnPaid` (`SignLogCapWalkRow2752:22`, `6` steps, `Kept`) reaches `loc l.seek 24` with `AtRow d u t r step 0` and `OwnerScanning d a t r step 0 0` → `pt' := .nonrootScan r depth step 0 0 u`. **Budget (`.plain`, `n = 6`)**: `phaseReserve` drops from `64*(H-m)+42` to `64*(H-m)+36`, so `6 + Φ_ord(pt') = Φ_ord(pt)`!

#### Cuts 8a–8d & Cut 9 — `callback` (All 4 Judge Outcomes) & `miss` at `OwnerPoint.atOffer`
- **State**: `u.pc = l.base`, `OfferRegs t₀ u`, `RetainedState`, `PhysicalState`, `pt.left, pt.right : AtDepth L a.c (remaining d) (OwnerPath.top (PathWire.owner k))`, `phaseReserve(H, 0, atOffer) = 64 * H`.
- **Cut 9 (`OwnerOffer.count u = 0`)**:
  - `5 ≤ 64 * H ≤ Φ_ord(pt) ≤ b.ordinary`. Apply **`empty_edge`** (`SignLogCapWalkExit2752:47`): `5` cycles, `.plain` ticket → `Returned z tree h mark fs i j p` (`.inr`)!
- **Cuts 8a–8d (`OwnerOffer.count u ≠ 0`)**:
  - `phys.store.slots.valid` on `pt.left` and `pt.right` gives `pair : Pair (OwnerOffer.regs u)`.
  - `retained.padLt` gives `pad u < 14`; `BudgetOK` gives `b.offers = (count u).toNat` and `credit u ≤ Φ_ord(pt) ≤ b.ordinary`.
  - Apply **`paid_edge`** (`SignLogCapWalkPay2752:30`), which spends `.offer` with `offerCost u (h (query u))` (`1` offer block, `150 + 65536 * draws` ordinary) and dispatches all 4 judge outcomes:
    1. **Cut 8a (`status = 0` and `count u - 1 ≠ 0` — `Callback.Resume`)**:
       - `paid_edge` supplies `done : Done l u t ans`, `go : Resume l u t`, `retry_t : Retry ... t`, `pad t < 14`, `(count t).toNat + 1 = (count u).toNat`, and `offerCost u ans + 56 + credit t = credit u`.
       - By **F5** (`Done.frame` on `≥ 0x100070` and `[0x80000, 0x100010)`), `Store d t a.c`, `heads2`, `heads3`, `CacheOK h t₀ t`, `Frozen t₀ t`, `rootLeft`, `OwnerAllRows`, and `Held t (RowUsed L a.c (peer 1 step)) xs endPtr` (since `0x10105c ≥ 0x100070` and `Done.snapshot` restores `x4 = 0x101040`!) all transfer to `t`.
       - `Header.callback` (`SignPathSelectors.lean:78`) gives `PathWire.Header t`; `Done.table` (`SignHT0Return.lean:48`) gives `OfferZero.Table t`; `4368, 0x1908, 4320, 0x100000` are in `Away` (`≠ 0x2008`), giving `RetainedState` on `t`.
       - `Done.snapshot` (`regs t = regs u`) + `OfferRegs t₀ u` gives `u.getReg .x7 = 0` (`(regs u).pass = 0`, so `go.pc : t.pc = l.seek = d.seek`), `t.getReg .x2 = 0x18d0` (`done.base`), `t.getReg .x4 = 0x101040`, `t.getReg .x6 = 0x101040`, `t.getReg .x7 = 0`, `t.getReg .x27 = 0x57f00`, while `go` sets `x3 = 0x100000, x5 = 0, x10 = 0x2000, x11 = 64, x12 = 0x2040` and `t.getMem 0x2008 = u.getMem 0x100008 = t₀.getMem 4320 = t.getMem 4320` — restoring full **`TreeRegs t`** (`ChildReady t`) at `pt' := .rootPending step xs endPtr`!
       - **Budget (`.offer`, `offerCost u ans`)**: `afterOffer` subtracts `1` offer (`= (count t).toNat`) and `offerCost u ans`; `credit` drops by `offerCost u ans + 56` while `phaseReserve` rises from `64*H` to `64*H + 38` (`+38`), so `offerCost u ans + Φ_ord(pt') = Φ_ord(pt) - 18 ≤ Φ_ord(pt)`!
    2. **Cut 8b (`status = 0` on last debit `count u - 1 = 0`, OR `status = 4` after 14th refusal draw)**:
       - Handled directly inside `paid_edge` (`Exit.last` or `Outcome.inr` via `refused` + `retry_callback`) → **`Returned.inr`** (`t.pc = (height p).link`, `x2 = 0x18d0`, `x10 = 0`).
    3. **Cut 8c (`status = 1` with `Veto u`, i.e. `x26 ≠ 0` from an earlier twin collision)**:
       - Handled directly inside `paid_edge` (`Exit.veto` + `retry_callback`) → **`Returned.inr`** (`x10 = 0`).
    4. **Cut 8d (`status = 1` with `¬ Veto u` — Winning Callback → `SelectedReturn t`)**:
       - `phys.store.slots.stored pt.left pt.right` (`SignLogCapWalkSlots2752:64`) constructs `st : Stored u k (AtDepth L a.c (remaining d))`.
       - `phys.store.slots.menu phys.cache` (`SignLogCapWalkSlots2752:57`, calling `CacheOK.physicalLinks`) proves `∀ x, AtDepth L a.c (remaining d) 0 x → PathWire.MenuLinks (u.setReg .x17 x)`.
       - Unpacking `⟨r_row, h4368⟩ := retained.decodeRow`, **`Stored.selected st retained.header h4368 retained.ringPath (phys.store.slots.menu phys.cache) done back`** (`SignLogCapWalkDescent2752:34`) proves **`SelectedReturn t`**, which `paid_edge` wraps into `.inl (.inl selected) : Returned z tree h mark fs i j p t`!

This completes all cases of `OwnerPoint` and closes `SignLogCapWalkEntry2752.walk_of_edges`. $\square$

---

### 2.5 Falsification Script Summary (`tools/falsify_owner_walk_live.py`)

Running `python3 -B tools/falsify_owner_walk_live.py` against `158d6011f0` executes 5 independent verification and falsification suites in **`0.730 s` (`measured`)**:

1. **`L1` (`0.557 s` `measured`) — Live Git/Lean Premise & Trap Audit**:
   - Audits all `55` (`measured`) `SignLogCapWalk*2752.lean` modules on `158d6011f0`, checks all `14` cut-theorem signatures against `StateInv`, verifies zero `.x26 = 0` hypotheses appear anywhere in `SignLogCapWalk*2752` (Trap 1), verifies `Heads` is `Fin 128` × `≤ 256` (Trap 2), verifies `probesT H` uses `(caps H).drop 1` (`4 ≤ r < 2 * d.count`, Trap 3), measures `9,463 B` (`measured`) for `SignLogCapLower{Position,Rest,Stack}2752.lean`, and checks `budget H` exact block/ordinary totals and `room` margins for `H ∈ {4, 5, 6}`.
2. **`L2` (`0.001 s` `measured`) — Spatial Disjointness & Arena Map**:
   - Verifies exact memory non-aliasing across all `H ∈ {4, 5, 6}` between `Protected`, `RetainedState` words (`0x1440, 0x1448, 0x18d0, 0x18d8, 4320, 4368, 4376, 0x18f0, 0x1900, 0x1908`), `[0x80000, 0x100000)` menu cache, `[0x100000, 0x100070)` owner control/spill, `[0x101040, 0x103000)` node frames, `childLayout` slot rows and 128-bucket head arrays (`< 0x800000`), `+16` child links vs `+24/+28` twin-flag/bucket-link dwords (`apartFlag`), and `Callback.Away`.
3. **`L3` (`0.024 s` `measured`) — 8,006-Word RV64 Binary Cut Decode (`SignLogCode2752.lean`)**:
   - Parses all `8,006` instruction words (`SHA-256 = eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3` `measured`) at `CODE_BASE = 0x1000` and verifies every cut PC and branch/call target across `H = 4, 5, 6`: `full_exit` (`seek+600 → l.pc 55`), `call_scan` (`seek+152 → 0x3c18`), `loc seek 90` (`BEQ x4, x6 → l.base`), `call_append` (`seek+528 → 0x3c54`), `finishOwner` (`seek+576 → loc seek 18`), `OwnerTip.prepare` (`loc seek 65 → 0x6da8`), `l.base` empty-debit branch (`→ l.pc 55`), and `l.pc 55` return (`li a0, 0; ld ra, 0(gp); ret`).
4. **`L4` (`0.174 s` `measured`) — Executable 26-Branch Cut Machine & Self-Contained `Φ_ord` Potential Check Across `H ∈ {4, 5, 6}`**:
   - Exhaustively verifies all `20` closed-form potential inequalities across all `H ∈ {4, 5, 6}` and `1 ≤ m ≤ H`, AND executes all `26/26` cuts and sub-outcomes (`Start`, `rootFresh` descend, `full` exit, `tip` normal & twin `x26=1`, deep child return, `exhaustion` on empty peer & post-last-hit `off = width`, `partner hit` interior `off' < width` & last-element `off' = width`, `deep save` normal & twin `x26=1`, `indexed` accept, `indexed` duplicate-limb reject, `indexed` 256-cap reject, `root cursor` fresh & resumed empty/hit, all 4 `callback` judge outcomes with/without draws & twin veto & full `SelectedReturn` pointer/menu traversal, and `empty_debit` miss), checking **`cost_ord + Φ_ord(next) ≤ Φ_ord(curr)` literally using ONLY `Φ_ord`** (and `cost_ord ≤ Φ_ord(curr)` on terminal `Returned` steps) at every step.
5. **`L5` (`0.019 s` `measured`) — 9-Way Non-Tautological Ablation Falsifier**:
   - Deterministically falsifies 9 mutated invariants/potentials: (1) adding `x26 = 0`, (2) dropping strict-ancestor `c r < L.cap r`, (3) dropping `(ps b).length ≤ 256`, (4) restricting `OwnerScanning` to strict `off < width step`, (5) dropping `Slots` `+16` child-link protection, (6) dropping `pad u < 14`, (7) dropping `Protected` word `4368`, (8) charging depth-1 `twins(c 2) + twins(c 3)` against `probesT H`, and (9) under-funding `phaseReserve` (`+29 → +20` on `scan → match`), which fails literal `cost_ord + Φ_ord(next) ≤ Φ_ord(curr)` at Cut 3.
