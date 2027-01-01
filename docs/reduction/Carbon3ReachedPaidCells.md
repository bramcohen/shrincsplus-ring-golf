# Reader Replay Closure — Census `9.3` (`ReachedPaidCells`) and `9.4.2` (`resultAcross` Four-Model Construction)

## Stage 1 — Approach, Baseline Audit, Exact Mathematical Definitions, and Cost Estimates

### 1. Executive Summary & Baseline Discovery Audit

Auditing `origin/main` (`392d49252324b179ae3e5e49eb9ccc72cdf3564f`), `origin/bramcohen/astra-w23-issued-roots` (`4bd0292a0b358d2ffd50306a996db38a8ad262ae`), `origin/bramcohen/astra-w21-measure` (`c4d804516f`), and the `origin/bramcohen/neon-3-*Ready2752` probes reveals that **over 90% of the machinery for both Part (1) (`ReachedPaidCells`) and Part (2) (`9.4.2` four-model `resultAcross`) already compiles on `4bd0292a0b`**, with two sharply isolated mathematical closures remaining for `opus-g1` to wire:

| Target | Already Compiled on `4bd0292a0b` (`astra-w23-issued-roots`) / Ready Probes | What Is NOT Yet on `origin/main` or Remains Open |
|---|---|---|
| **Part (1): `ReachedPaidCells`** (Census `9.3` + `9.4.3`, consumed by `paidComparisons` at `Uniform2752NoncePaidCatalog.lean:141`) | • **24 `src/Uniform2752NonceOwner*.lean` modules** (`Tree`, `Turns`, `Query`, `Peer`, `Offer`, `Observed`, `Paths`, `Cache`, `Half`, `Rank`, `Common`, `Picks`, `Cells`, `Join`, `Support`, `Endpoint`, `Aligned`, `Focused`, `Active`, `Ordered`, `Marked`, `Ranks`, `Start`, `Public`) + `ReaderPhysical{Return,Paired,MixedControl,Trial}2752.lean`<br>• Ready probes: `RelatedObservedReady2752` (`bbebfcf1f2`), `MixedControlsReady2752` (`370ee39e8e`), `InstalledControlsReady2752` (`eab33d2046`)<br>• `ReachedObservation.cells` (`OwnerActive.lean:39`) **already proves `s.ReachedPaidCells D`** from `s.ReachedObservation D`<br>• `orderedObservation` (`OwnerOrdered.lean:54`) + `reachedStart_iff` (`OwnerStart.lean:69`) reduce `ReachedObservation` on `issuedSource (orderedData d (f.withCarry input k)) hb Q t` to **`ReachedCarry input d f k hb Q t`** | **Gap 1 (Non-circular `ReachedCarry` discharge)**: In `OwnerMarked.lean:65`, `ReachedStart d f hb Q t` is still carried as an external hypothesis inside `PaidOrderedInputs`. Defining the menu-independent carry witness `memberCarry d hb Q : Member F T a D R → P → Fin (2^64)` from `(s₀.raw, s₀.hash, p)` via classical choice over `EligibleReceipt` discharges `ReachedCarry input d f (memberCarry d hb Q) hb Q t` — and hence `ReachedStart`, `ReachedObservation`, and `ReachedPaidCells` — **unconditionally with zero circularity** (§2.4). *(Alternative direct route without `orderedData`: `Receipt.Shared.referenceCells` in `OwnerSupport.lean:45` via `ReferenceRun` + `OwnerRead.Mixed.join`.)* |
| **Part (2): `9.4.2` Four-Model Construction (`resultAcross` & `ringAcrossOfTarget`)** | • `ReaderInstalledSelectedResult2752.lean` (`selectedLeafResult`, `selectedResult`, **`selectedAcross`**, `:45`)<br>• `SignLogLowerReturn{Build,Model,End,Loop,Permit}2752.lean` (`Entry.commonBuild`, `ModelBuild.run`, `ModelRun.selected`, `Won.shared`, `Traverse.together`)<br>• `SignLogA5Triples2752.lean` (`agreement`, `flags`), `SignLogTraceReplay2752.lean` (`Issue.replay`), `R9aPaymentChain2752.lean` (`Chain`, `RingCut`)<br>• `Uniform2752Nonce{BuilderShared,PublicTogether,ReplayWon,HitUnique,PhysicalPair}.lean`: **`Search.commonWon`** (`:66`) already proves the **two-hit different-key** `CoeffAt / Scheduled / SearchPublic` comparison!<br>• Ready probes: `SharedReindexReady2752` (`6cf09728fd`), `SelectedDigestReady2752` (`54ab87f819`), `SelectedWordsReady2752` (`ad034c6435`) | **Gap 2 (One-hit off-tag-3 `resultAcross` & `ringAcrossOfTarget`)**: `Search.commonWon` assumes *both* physical searches already hit (`one` and `two`) under `CoeffAt / Scheduled / SearchPublic`. Census `9.4.2` (`ReaderUpperAcross2752` §§1–5) needs **`resultAcross`** assuming **only** left hit `hit : (result x l).2.1 = true`, `x.sk = y.sk`, `x.p = y.p`, `w.getMem 0x18f0 = f.getMem 0x18f0`, `input x l = input y l`, and **off-tag-3 agreement** (`∀ q, unpackWord q.2 0 ≠ 3 → x.h q = y.h q`), plus **`ringAcrossOfTarget`** deducing right hits and `.ht2 → .ht1 → .ht0` carry transfer (§3). *(And the same `tag = none` elimination via `Retry.base_zero` upgrades `Search.commonWon` to one-hit `eligibleResult` / `eligibleRing` in `NonceUpperAcross2752.md`!)* |

---

### 2. Part (1) Approach — Exact Answers for `ReachedPaidCells` (Census `9.3` & `TicketPaths2752`)

We fix two receipts `l, r : Receipt` at one source `s : Source V` and one issued ticket `q = issuedKey w m z = issuedKey v n y` with:
- `left : s.Reached D w m z`, `right : s.Reached D v n y`,
- `al : l.At s w m q z`, `ar : r.At s v n q y`,
- `tl : l.Calls`, `tr : r.Calls`, `pl : PaidKept l.x`, `pr : PaidKept r.x`,
- `same : l.Shared r` (giving `same.place : l.x.p = r.x.p`, `same.accepted : l.x.a = r.x.a`, `same.row : l.x.rowIndex = r.x.rowIndex`).

Let $p := l.x.p = r.x.p$, $K := \text{profile } p \in \text{Fin } 4$, $D_p := \text{OwnerPath.top } (\text{PathWire.owner } K) \in \{3, 4, 5\}$ (so tree height is $H = D_p + 1 \in \{4, 5, 6\}$ and owner count is $2^H \in \{16, 32, 64\}$), and $R_{\text{idx}} := l.x.\text{rowIndex} = r.x.\text{rowIndex} < 2^H$.

#### 2.1 Why `l.Shared r` Alone Cannot Prove `PaidCells` — and What Relation `R` Holds on `x17 / x18` at `(l.v, r.v)`

1. **Counterexample to non-physical `PathWire` descent**:
   `PathWire.observed K R_idx v` reads register pointers `v.getReg .x17`, `v.getReg .x18` at height $D_p$ and steps downward via `Lower.children v ptr` (32-bit halfwords at `ptr + 16` and `ptr + 20`). Arbitrary machine states `(l.v, r.v)` sharing `(x.p, x.a, x.rowIndex)` can store completely unrelated addresses or words in `x17 / x18`. Thus `(first, second, down)` in `PathWire.related_observed` **must** come from physical execution (`l.offer : ReturnedOffer l.x l.v l.i` and `r.offer : ReturnedOffer r.x r.v r.i` joined through a common model start/reference).

2. **Exact Pointer-Path Relation (`Together` + Physical Node Relation)**:
   Define boolean-path addressing from the root pair `(x17, x18)` (`Uniform2752NonceOwnerTree.lean:18–23`):
   $$\text{edge } (p_0, p_1)\; b := \text{if } b \text{ then } p_1 \text{ else } p_0,$$
   $$\text{ptr } s : \text{List Bool} \to \text{Word} \quad\text{by}\quad \text{ptr } s\; [] = 0,\quad \text{ptr } s\; (b :: bs) = bs.\text{foldl } (\lambda p\; c \Rightarrow \text{edge } (\text{Lower.children } s\; p)\; c)\; (\text{edge } (s.\text{getReg } .x17, s.\text{getReg } .x18)\; b).$$
   For `PathWire.related_observed K R_idx l.v r.v R`, define two nested relations at height $j \le D_p$:
   - **Structural index alignment** (`OwnerRead.Together D_p l.v r.v`, `Uniform2752NonceOwnerPaths.lean:55`):
     $$R_{\text{tog}}(j, a, b) \;:=\; j \le D_p \;\wedge\; \exists w : \text{List Bool},\; w.\text{length} + j = D_p + 1 \;\wedge\; \text{ptr } l.v\; w = a \;\wedge\; \text{ptr } r.v\; w = b.$$
   - **Full value + tip-link relation (valid even when physical heap addresses differ, `TicketPaths2752`)**:
     $$R_{\text{val}}(j, a, b) \;:=\; R_{\text{tog}}(j, a, b) \;\wedge\; \text{PathWire.words } l.v\; a = \text{PathWire.words } r.v\; b \;\wedge\; \bigl(j = 0 \to \forall u : \text{Bool},\; \text{menuLink}(l.v, a, u) = \text{menuLink}(r.v, b, u)\bigr),$$
     where `PathWire.words s ptr = (s.getMem ptr, s.getMem (ptr + 8))` and at $j = 0$ the tip's $+16/+20$ child pointers link to the owner's two menu-cache half slots (`OwnerHalf.lean:27`).
   - **Stronger physical equality that actually holds on the 2,752-byte deterministic lazy allocator** (`OwnerRead.TreeEq D_p l.v r.v`, `Uniform2752NonceOwnerTree.lean:25`):
     $$\text{TreeEq } D_p\; l.v\; r.v \;:=\; \forall w : \text{List Bool},\; 1 \le w.\text{length} \le D_p + 1 \to \text{ptr } l.v\; w = \text{ptr } r.v\; w \;\wedge\; l.v.\text{getMem } p_w = r.v.\text{getMem } p_w \;\wedge\; l.v.\text{getMem } (p_w + 8) = r.v.\text{getMem } (p_w + 8) \;\wedge\; \text{Lower.children } l.v\; p_w = \text{Lower.children } r.v\; p_w$$
     (where $p_w := \text{ptr } l.v\; w$). Under `TreeEq D_p l.v r.v`, defining
     $$R(j, a, b) \;:=\; R_{\text{tog}}(j, a, b)$$
     already implies $a = b$, equal $+0/+8$ digest words, and equal `Lower.children` at every $(j, a, b)$ satisfying $R(j, a, b)$!

#### 2.2 Why `first`, `second`, and `Lower.children` Closure (`down`) Hold — and Why Physical Replay Gives `TreeEq D_p l.v r.v`

1. **`first`, `second`, and `down` on $R_{\text{tog}}$ (`togetherDown`, `OwnerPaths.lean:58`)**:
   - `first`: $w = [\text{false}]$ has length $1$, $1 + D_p = D_p + 1$, $\text{ptr } s\; [\text{false}] = s.\text{getReg } .x17$.
   - `second`: $w = [\text{true}]$ has length $1$, $1 + D_p = D_p + 1$, $\text{ptr } s\; [\text{true}] = s.\text{getReg } .x18$.
   - `down`: Given $j < D_p$ and $R_{\text{tog}}(j + 1, a, b)$ witnessed by $w$ with $w.\text{length} + (j + 1) = D_p + 1$, we have $w.\text{length} = D_p - j \ge 1$. By `ptr_append` (`OwnerTree.lean:43`), for $c \in \{\text{false}, \text{true}\}$:
     $$\text{ptr } s\; (w \mathbin{+\!\!+} [c]) = \text{edge } (\text{Lower.children } s\; (\text{ptr } s\; w))\; c,$$
     and $(w \mathbin{+\!\!+} [c]).\text{length} + j = (w.\text{length} + 1) + j = D_p + 1$. Crucially, `down` is **only invoked for $j < D_p$** (parent height $j + 1 \ge 1$, length $w \le D_p$), so it **never** dereferences below the height-$0$ tips (`w.length = D_p + 1`) into the menu cache!
   - Feeding `(first, second, togetherDown)` into `PathWire.related_observed K R_idx l.v r.v` (`OwnerPaths.lean:18`) yields $R_{\text{tog}}(j, \text{chosen}_j(l.v), \text{chosen}_j(r.v))$ and $R_{\text{tog}}(j, \text{sibling}_j(l.v), \text{sibling}_j(r.v))$ for every $0 \le j \le D_p$.

2. **How physical replay supplies `TreeEq D_p l.v r.v` (even when `l` and `r` had completely different cold-menu miss histories before `OwnerOffer`)**:
   - Even though `l` and `r` may take different cold-menu refills during their physical scans, the owner binary tree nodes ($n \in [2, 2 \cdot 2^H)$) live in the **owner heap slabs** $[0\text{x}104000, 0\text{x}800000)$ (`At A c n ptr`), completely separate from the menu cache slots (`Cache.addrOf z`).
   - First, by `al.ownerCarry` (`Uniform2752NoncePaidCatalog.lean:128`), the two receipts have **equal `.ht0` carry**:
     $$y_0 := (\text{Payment.result } l.x\; .ht0).2.2 = (\text{Payment.result } r.x\; .ht0).2.2.$$
   - Second, both receipts are replayed from **the same model seek start state** $b_0$ (`LocalSeek p y_0 b_0` with clean menu bank `Stores.Menu.High _ b_0`) against the **focused / installed reference oracle** (`Ordered.focused p (ordinaryZeros s.seed s.hash p) s.hash` giving deterministic endpoint `e.after`, `OwnerFocused.lean:38`, or `OwnerRead.Mixed.join` in `OwnerJoin.lean:45`):
     - Across the final `OwnerOffer` callback `Done`, all tree entries have address $\ge 0\text{x}104000$, which lies in `offerFrame` (`Outside`), and `Done.snapshot` preserves `x17, x18`; hence `OwnerRead.before` (`OwnerPeer.lean:45`) gives `TreeEq D_p l.v l.i` and `TreeEq D_p r.v r.i`.
     - Across the paired physical-vs-model simulation `PairedHit` (`PeerView` in `ReaderPhysicalPaired2752.lean:18` and `OwnerPeer.across` at `OwnerPeer.lean:72`), `peer.roots.{left,right}` equates `(x17, x18)`, `peer.book.rows n` equates the physical and model slab base/offsets `A n + 32 * k` and $+0, +8$ words (`Cell.low`, `Cell.high`), and `peer.copied` equates `Lower.children` ($+16$), giving `TreeEq D_p l.i e.after` and `TreeEq D_p r.i e.after` (`AlignedOffer.transfer`, `OwnerAligned.lean:25`).
     - By `TreeEq.trans` and `TreeEq.symm`:
       $$\text{tree} \;:=\; \text{lt}.\text{trans } \text{rt}.\text{symm} \;:\; \text{TreeEq } D_p\; l.v\; r.v.$$

#### 2.3 How All Five `PaidCells` Fields Follow

1. **`ownerPath` (Field 4 — `Uniform2752NonceOwnerObserved.lean:73`)**:
   For every $q \le D_p$, let $k := D_p - q$. `related_observed` (or `observedList K R_idx k`) gives a boolean path $w$ of length $q + 1 \in [1, D_p + 1]$ landing on $\text{sibling } R_{\text{idx}}\; k\; (\text{observed } K\; R_{\text{idx}}\; \cdot)$. Since `ownNode` reads `PathWire.words` at `l.i` and `r.i` along the `observed` sibling pointers of `l.v` and `r.v`, composing `l.offer.ownerTrees.1.symm`, `tree`, and `r.offer.ownerTrees.1` equates the sibling addresses and their $+0, +8$ words: `l.ownNode q = r.ownNode q`.
2. **`owner` Query (Field 5 — `Uniform2752NonceOwnerJoin.lean:23,58`)**:
   `Stores.OwnerOffer.query v` packs 8 64-bit words:
   - word `0`: domain/profile tag from `OfferAt p v` (determined by $p$, equal via `same.place`),
   - word `1`: packed tree position at `0x10e0` (`4320`, determined by $p$, equal via `same.place`),
   - words `2, 3`: $+0, +8$ of `v.getReg .x17 = ptr v [false]` (equal by `tree [false]`),
   - words `4, 5`: $+0, +8$ of `v.getReg .x18 = ptr v [true]` (equal by `tree [true]`),
   - words `6, 7`: `0`.
   Hence `words l.v = words r.v`, so `Stores.OwnerOffer.query l.v = Stores.OwnerOffer.query r.v`.
3. **`left`, `right` (`menuWords`), and `ring` (Fields 1, 2, 3 — `OwnerTurns`, `OwnerHalf`, `OwnerCommon`, `OwnerPicks`, `OwnerCells`)**:
   - **Shared turn bits & degrees (`OwnerTurns.lean:51,64`)**: From `same.accepted : l.x.a = r.x.a`, `Retained.heldTurns` equates bytes `0x1444` and `0x144c` at `l.v` and `r.v`, giving $u_0 := \text{Row.half.side } l.\text{tipAt} = \text{Row.half.side } r.\text{tipAt}$ and $u_1 := \text{Row.quarter.side } l.\text{tipAt} = \text{Row.quarter.side } r.\text{tipAt}$, plus equal chain degrees $e_0, e_1 \le 7$ (`same.degrees`).
   - **Tip-to-half link (`OwnerHalf.lean:27,54`)**: At $j = 0$, `TreeEq.tip` equates the chosen tip and its `Lower.children` ($+16/+20$), which `halfChild` identifies with the snapshots' half-cache pointers `A.pointer o (side (!u₀))` (`leftPtr`) and `A.pointer o (side u₀)` (`half tipAt`) for $o = \langle R_{\text{idx}}, \dots \rangle$.
   - **Canonical 192-bit menu node uniqueness (`OwnerCommon.lean:29,49`)**: Although two physical runs have different cache slot indices `k` (`halfSlot` / `quarterSlot` at different addresses!), `AlignedOffer.transfer` gives `A.pick = e.pick = B.pick` and `A.present = e.present`, and `examinedVector` equates `PaidVector p l.x` and `PaidVector p r.x` with `vectorAt p (ordinaryZeros s.seed s.hash p) s.hash` on `e.present`. Every chain step maintains `Small node` ($\text{val} < 131 \cdot 2^{121} < 2 \cdot 2^{128}$, so `(node.hi).toNat < 2`, `nodeHigh`). By `limbsUnique`, equal projected `wireLabel` fixes all three 64-bit limbs `(lo, mid, hi)` at `ptr + 24, +32, +40` (`commonNode`)!
   - Thus:
     - At `!u₀`: `MenuMatch.half` (`OwnerPicks.lean:45`) gives `load l.v (l.leftPtr + 24) = load r.v (r.leftPtr + 24)` $\implies$ **`PaidCells.left`**.
     - At `u₀`: `quarterLink` (`OwnerHalf.lean:68`, via `Cache.Unchanged.links` across `Done`) identifies the two quarter children of the selected half pointer. At `!u₁`, `MenuMatch.quarter` (`OwnerPicks.lean:72`) gives `load l.v (l.rightPtr + 24) = load r.v (r.rightPtr + 24)` $\implies$ **`PaidCells.right`**. At `u₁`, `(quarterAt ...).2` (`OwnerRank.lean:59`, via `Cache.Unchanged.nonce`) gives `(l.v.getWord32 (quarter l.tipAt + 48)).toNat = (cell o h (m u₁)).2.val = (r.v.getWord32 (quarter r.tipAt + 48)).toNat`, and `BitVec.eq_of_toNat_eq` gives **`PaidCells.ring`**.

#### 2.4 Closing Gap 1 (`ReachedCarry` $\to$ `ReachedStart` $\to$ `ReachedObservation` $\to$ `ReachedPaidCells`) with Zero Circularity

Why was `ReachedStart d f hb Q t` left open in `Uniform2752NonceOwnerMarked.lean:65`? Because `orderedData d (f.withCarry input k)` defines `s.menu` using `k t p`, so `k` cannot quantify over `s.Reached` without circularity.

**Resolution (Menu-Independent `memberCarry`)**:
1. Observe from `Uniform2752NonceOrderedData.lean:43` that `orderedData d f'` only updates `cache` and `quarterExam`; it leaves `(d.row t).raw`, `ordinaryHash t`, and `(d.row t).seed` **strictly unchanged**.
2. Inspect `Receipt.At.upperAndCarry` (`Uniform2752NoncePaidCatalog.lean:87–126`): its proof of `(result l.x .ht0).2.2 = (result r.x .ht0).2.2` **never uses `q`, `m`, `n`, `z`, `y`, `same.accepted`, `same.row`, or `s.menu.active`**! It uses only the menu-independent predicate:
   ```lean
   def EligibleAt (raw : RawTable) (hash : Hash) (p : P) (l : Receipt) : Prop :=
     l.x.p = p ∧ l.Calls ∧
     TopReplay.CoeffAt l.x.sk raw l.x.h ∧
     TopReplay.Scheduled raw hash l.x.h ∧
     (∀ q, DirectGate.Direct q → l.x.h q = hash q)
   ```
   *(Note: `inputLeaves l.x.h l.x.sk` is uniquely determined by `CoeffAt` + `Scheduled` on `(raw, hash)` via `BuilderCoefficients`, `TopReplay.passRead` uses `DirectGate.Direct`, and `SearchPublic q` implies `DirectGate.Direct q` via `q.1`.)*
3. **Uniqueness & 64-bit bound**: For any `l₁, l₂` satisfying `EligibleAt raw hash p`, `topFields` + 3-layer `Search.commonWon` (`.ht2 → .ht1 → .ht0`) gives `(Payment.result l₁.x .ht0).2.2 = (Payment.result l₂.x .ht0).2.2`. Moreover, `l₁.Calls` at `.ht0` gives `(l₁.stop .ht0).getReg .x10 = 1`, so `selectedResult` gives `(Payment.result l₁.x .ht0).2.2 = readTarget _ < 2^64`.
4. **Definition of `memberCarry`**: For `t : Member F T a D R` and `p : P`, let `raw := memberRaw d t` and `hash := ordinaryHash t`. By classical `dite` on `∃ l : Receipt, EligibleAt raw hash p l`, define `memberCarry d t p : Fin (2^64)` to be `⟨(Payment.result h.choose.x .ht0).2.2, carry_lt⟩` if true, else `0`.
5. **Immediate unconditional proof of `ReachedCarry`**: Set `f' := f.withCarry input (memberCarry d)`. For any reached receipt `l` of `s := issuedSource (orderedData d f') hb Q t`, `left.fit` + `al` + `directFixed` proves `EligibleAt raw hash l.x.p l`. Thus the `dite` branch is `pos`, and uniqueness between `h.choose` and `l` gives `(memberCarry d t l.x.p).val = (Payment.result l.x .ht0).2.2`, proving `ReachedCarry`, hence `ReachedStart`, `orderedObservation`, and **`s.ReachedPaidCells D`** with **zero extra assumptions in `PaidOrderedInputs`**!

---

### 3. Part (2) Approach — Census `9.4.2` Four-Model Construction (`resultAcross` & `ringAcrossOfTarget`)

#### 3.1 Audit of `ReaderUpperAcross2752` vs `4bd0292a0b`

On `4bd0292a0b`, `Search.commonWon` (`Uniform2752NoncePhysicalPair.lean:66`) already implements the four-model `selectedAcross` comparison **when both physical searches hit (`one`, `two`) under `CoeffAt / Scheduled / SearchPublic`**. For Census `9.4.2` (`ReaderUpperAcross2752` §§1–5), `opus-g1` needs the **one-hit, same-key, off-tag-3** theorem `resultAcross` (so `ringAcrossOfTarget` can transport hits and carries across `.ht2 → .ht1 → .ht0` without assuming prior right success):

```lean
theorem resultAcross {x y : Paid} {d w e f u v s r : MachineState} {l : Layer}
    (lx : Launch x d w) (ly : Launch y e f)
    (a : Entry x d w l (input x l) u s) (b : Entry y e f l (input y l) v r)
    (key : x.sk = y.sk) (place : x.p = y.p)
    (top : w.getMem 0x18f0 = f.getMem 0x18f0)
    (inc : input x l = input y l) (hit : (result x l).2.1 = true)
    (same : ∀ q, unpackWord q.2 0 ≠ 3 → x.h q = y.h q) :
    (result x l).2 = (result y l).2
```

#### 3.2 Streamlined Four-Model Proof Architecture (Reusing `ModelBuild.run` Unmodified Under `x.h`)

A key simplification over `ReaderUpperAcross2752.md` §4 is that `Entry.commonBuild` (`SignLogLowerReturnBuild2752.lean:37`) accepts **any** `(h : Hash)`! Running `b.commonBuild ly` under **`x.h`** (instead of `y.h`) puts all four `ModelBuild`s on **`x.h`**, avoiding a separate `Leaf.Built` hash replay and reusing `ModelBuild.run` **unmodified** on all four models before a single `Issue.replay` on `us ++ rs`:

1. **Cross-Entry `CallSide`**: `across0 := searchSide a b place top inc : CallSide l s r` (`Uniform2752NoncePhysicalPair.lean:48` — already proved!).
2. **Permitted Queries Avoid Tag `3`**: Every query `q` with `permitted (addr (judgeIndex l) x.p) q` is either a 2-block leaf PRF query (`unpackWord q.2 0 = 2 ≠ 3`) or a 1-block upper tree/offer query whose low byte is `0` or `4` (`w0 q % 256 ∈ {0, 4}`, whereas `3 % 256 = 3`, so `unpackWord q.2 0 ≠ 3`). Thus `heapAllowed x.p l L` implies `∀ q ∈ L, y.h q = x.h q` via `same`.
3. **Common `Inputs` under `x.h`**:
   - Call `a.commonBuild lx x.h` $\to$ `(tx, qs, I, bx_phys, sx_sh, tree_I, _, _, _, allow_qs, mb_xb, mb_xt)`.
   - Call `b.commonBuild ly x.h` $\to$ `(ty, us, J, by_phys, sy_sh, _, _, _, _, allow_us, mb_yc0, mb_yv0)`.
   - Unpack `bx_phys.cut` (`out_x : Leaf.Built l x.h ux tx`) and `by_phys.cut` (`out_y : Leaf.Built l x.h uy ty`). From `key : x.sk = y.sk` (`a.req.seed`, `b.req.seed`) and `place : x.p = y.p` (`a.physicalTree`, `b.physicalTree`), `SignLogA5Triples2752.agreement out_x out_y` gives `tx.getMem (source f k) = ty.getMem (source f k)` for all `f < leaves l, k < 9`.
   - `SameDomain.shared` and `SameDomain.model` (`Uniform2752NonceBuilderShared.lean:25,30`) reindex `sy_sh`, `mb_yc0`, `mb_yv0` from `J` to `I` (`sy_sh_I`, `mb_yc`, `mb_yv`)!
4. **Synchronized Search `together` + Four `ModelBuild.run` Calls under `x.h`**:
   - `pa := bx_phys.setupSeek sx_sh a.counts` (giving `sx_seek`) and `pb := by_phys.setupSeek sy_sh_I b.counts` (giving `sy_seek`), so `across := across0.atSeek pa pb : Side l sx_seek sy_seek`.
   - `Traverse.together x.h tree_I pa.seek cs_x (a.offersAt pa.frame) shape_zero rfl links_zero Produced.empty (zeroArchive l I x.h)` gives `(tag, rs, _, _, _, allow_rs : heapAllowed x.p l rs, models)`.
   - Apply `ModelBuild.run` (`SignLogLowerReturnModel2752.lean:41`) to all **four** models under `x.h` (passing `fun a' hk hc sd => models a' hk hc (across.trans sd)` for the two right models):
     - `mx_b : ModelRun x l (input x l) x.h (baseAt x.p l) I tag (qs ++ rs) xb`
     - `mx_t : ModelRun x l (input x l) x.h (chosenAt x.p l) I tag (qs ++ rs) xt`
     - `my_c : ModelRun y l (input y l) x.h (baseAt y.p l) I tag (us ++ rs) yc`
     - `my_v : ModelRun y l (input y l) x.h (chosenAt y.p l) I tag (us ++ rs) yv`.
5. **Eliminate `tag = none` from Left Hit**:
   If `tag = none`, `mx_b.result` gives `xb.pc = resultPC l ∧ xb.getReg .x10 = 0` with `j + 7000 ≤ CYCLE_LIMIT`, so `Retry.base_zero` contradicts `(Payment.flag x l).mp hit`. Hence `tag = some G`.
6. **Three `Won.shared` Applications + Single `Issue.replay` to `y.h` + `Payment.selectedAcross`**:
   - Extract `wb, wt, wc, wv : Won l I G _`.
   - Self-pair bases: `wb.shared wb (baseAt x.p l)` $\to$ `⟨a_pair, pick_xb, _, _⟩`; `wc.shared wc (baseAt y.p l)` $\to$ `⟨e_pair, pick_yc, _, _⟩`.
   - Jointly pair chosen states at `x.p`: `wt.shared wv x.p` $\to$ `⟨d_pair, pick_xt, pick_yv, cells : SameCells l x.p xt yv d_pair⟩` (and `place ▸ pick_yv : Picked y.p l d_pair yv`).
   - Since `allow_us` (rewritten by `← place`) and `allow_rs` give `heapAllowed x.p l (us ++ rs)`, step (2) gives `∀ q ∈ us ++ rs, y.h q = x.h q`. Applying `Issue.replay` (`SignLogTraceReplay2752.lean`) to `my_c.path` and `my_v.path` promotes `my_c` and `my_v` directly to `ReplayWon y l (input y l) y.h _ I G (us ++ rs) _` (`Uniform2752NonceReplayWon.lean:23`)!
   - Then `mx_b.selected`, `mx_t.selected`, `ry_c.selected`, `ry_v.selected`, and **`Payment.selectedAcross place bx cx by' cy cells`** (`ReaderInstalledSelectedResult2752.lean:45`) immediately yield `(result x l).2 = (result y l).2`!
7. **Three-Layer Cascade (`ringAcrossOfTarget`)**:
   Unpack `cx : RingCut x d w u` into its `.ht2`, `.ht1`, `.ht0` `Search` steps (`hit` at each layer via `search.tag.mpr r.one`). Starting from `Chain.top arr` on `y`, alternate `Payment.search ly`, `resultAcross` (whose `.1` gives `(result y l).2.1 = true` and whose `.2` gives `input x l' = input y l'`), and `Search.carry` across `.ht2 → .ht1 → .ht0` to construct `RingCut y e f v` and `(result x .ht0).2.2 = (result y .ht0).2.2`.

---

### 4. Cost, Size, and Build-Time Estimates

- **Signer / Verifier RISC-V binary byte impact**: **`0` bytes (`[0, 0]`, `measured`)** — pure soundness/reduction proofs; zero changes to `SignLogCode2752.lean` or verifier machine code.
- **Already-compiled baseline on `4bd0292a0b` (`origin/bramcohen/astra-w23-issued-roots`)**:
  - `src/Uniform2752NonceOwner*.lean`: **`24` files, `~1,590` LoC (`measured`)**.
  - `src/ReaderInstalledSelectedResult2752.lean` + `src/Uniform2752Nonce{BuilderShared,PublicTogether,ReplayWon,HitUnique,PhysicalPair}.lean`: **`6` files, `~465` LoC (`measured`)**.
- **New Lean glue remaining for `opus-g1` to close Gaps 1 & 2**:
  1. **Gap 1 (`Uniform2752NonceMemberCarry.lean` — non-circular `memberCarry` + unconditional `ReachedCarry` / `ReachedStart` / `ReachedPaidCells`)**: **`1` module, `55–85` LoC (`estimated`)**, incremental Linux VM compile time **`15–30 s` (`estimated`)**.
  2. **Gap 2 (`ReaderUpperAcross2752.lean` — `permitted_ne_three` + `resultAcross` + `ringAcrossOfTarget`, plus optional 15-line `eligibleResult` / `eligibleRing` wrapper)**: **`1` module, `95–135` LoC (`estimated`)**, incremental Linux VM compile time **`20–40 s` (`estimated`)**.
  - **Combined new Lean delta on top of `4bd0292a0b`**: **`2` modules, `150–220` LoC (`estimated`), `35–70 s` compile time (`estimated`)**.

### 5. Stage 2 Plan (In Progress Next)
1. Write and run `tools/falsify_reached_paid_cells.py` testing:
   - Live git/Lean declaration & signature checks against `4bd0292a0b`;
   - Explicit non-physical counterexample showing `l.Shared r` alone violates `PaidCells`;
   - Full owner-tree + menu-cache simulator across all 4 profiles $K \in \text{Fin } 4$ ($H \in \{4, 5, 6\}$) verifying `R` (`first`, `second`, `down`), `related_observed`, `ownerPath`, `owner` 8-word query, `turns` (`0x1444, 0x144c`), `limbsUnique` ($\text{hi} < 2$), `left`/`right` `menuWords`, `ring` (`quarter + 48`), and non-circular `memberCarry`;
   - Full 4-model simulator `(xb, xt, yc, yv)` across `.ht2 → .ht1 → .ht0` with distinct build traces `qs ≠ us`, shared search suffix `rs`, tag-`3` oracle divergence vs off-tag-`3` agreement, `Won.shared`, `Issue.replay`, `selectedAcross`, and ablations.
2. Append complete worked paper proofs for Gaps 1 & 2 and all `TicketPaths` / `9.4.2` sublemmas to this document, push Stage 2, and send final SHA to `primary`, `opus-g1`, and `neon-2`.
