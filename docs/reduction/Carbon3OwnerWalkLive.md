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
