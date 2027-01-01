# Reader Replay Closure — Census `9.3` (`ReachedPaidCells`) and `9.4.2` (`resultAcross` Four-Model Construction)

## Stage 1 — Approach, Baseline Audit, Exact Mathematical Definitions, and Cost Estimates

### 1. Executive Summary & Baseline Discovery Audit

Auditing `origin/main` (`392d49252324b179ae3e5e49eb9ccc72cdf3564f`), `origin/bramcohen/astra-w23-issued-roots` (`4bd0292a0b358d2ffd50306a996db38a8ad262ae`), `origin/bramcohen/astra-w21-measure` (`c4d804516f`), and the `origin/bramcohen/neon-3-*Ready2752` probes reveals that **over 90% of the machinery for both Part (1) (`ReachedPaidCells`) and Part (2) (`9.4.2` four-model `resultAcross`) already compiles on `4bd0292a0b`**, with two sharply isolated mathematical closures remaining for `opus-g1` to wire:

| Target | Already Compiled on `4bd0292a0b` (`astra-w23-issued-roots`) / Ready Probes | What Is NOT Yet on `origin/main` or Remains Open |
|---|---|---|
| **Part (1): `ReachedPaidCells`** (Census `9.3` + `9.4.3`, consumed by `paidComparisons` at `Uniform2752NoncePaidCatalog.lean:141`) | • **24 `src/Uniform2752NonceOwner*.lean` modules** (`1,865` LoC `measured`: `Tree`, `Turns`, `Query`, `Peer`, `Offer`, `Observed`, `Paths`, `Cache`, `Half`, `Rank`, `Common`, `Picks`, `Cells`, `Join`, `Support`, `Endpoint`, `Aligned`, `Focused`, `Active`, `Ordered`, `Marked`, `Ranks`, `Start`, `Public`) + `ReaderPhysical{Return,Paired,MixedControl,Trial}2752.lean`<br>• Ready probes: `RelatedObservedReady2752` (`bbebfcf1f2`), `MixedControlsReady2752` (`370ee39e8e`), `InstalledControlsReady2752` (`eab33d2046`)<br>• `ReachedObservation.cells` (`OwnerActive.lean:39`) **already proves `s.ReachedPaidCells D`** from `s.ReachedObservation D`<br>• `orderedObservation` (`OwnerOrdered.lean:54`) + `reachedStart_iff` (`OwnerStart.lean:69`) reduce `ReachedObservation` on `issuedSource (orderedData d (f.withCarry input k)) hb Q t` to **`ReachedCarry input d f k hb Q t`** | **Gap 1 (Non-circular `ReachedCarry` discharge)**: In `OwnerMarked.lean:65`, `ReachedStart d f hb Q t` is still carried as an external hypothesis inside `PaidOrderedInputs`. Defining the menu-independent carry witness `memberCarry d : Member F T a D R → P → Fin (2^64)` from `(memberRaw d t, ordinaryHash t, p)` via classical choice over `EligibleAt` discharges `ReachedCarry input d f (memberCarry d) hb Q t` — and hence `ReachedStart`, `ReachedObservation`, and `ReachedPaidCells` — **unconditionally with zero circularity** (§2.4 & §6). *(Alternative direct route without `orderedData`: `Receipt.Shared.referenceCells` in `OwnerSupport.lean:45` via `ReferenceRun` + `OwnerRead.Mixed.join`.)* |
| **Part (2): `9.4.2` Four-Model Construction (`resultAcross` & `ringAcrossOfTarget`)** | • `ReaderInstalledSelectedResult2752.lean` (`selectedLeafResult`, `selectedResult`, **`selectedAcross`**, `:45`)<br>• `SignLogLowerReturn{Build,Model,End,Loop,Permit}2752.lean` (`Entry.commonBuild`, `ModelBuild.run`, `ModelRun.selected`, `Won.shared`, `Traverse.together`)<br>• `SignLogA5Triples2752.lean` (`agreement`, `flags`), `SignLogTraceReplay2752.lean` (`Issue.replay`), `R9aPaymentChain2752.lean` (`Chain`, `RingCut`), `SignLogTarget2752.lean` (`permitted u q := unpackWord q.2 0 ≠ 3 ∧ ...`)<br>• `Uniform2752Nonce{BuilderShared,PublicTogether,ReplayWon,HitUnique,PhysicalPair}.lean` (`6` files incl. `ReaderInstalledSelectedResult2752.lean`, `672` LoC `measured`): **`Search.commonWon`** (`:66`) already proves the **two-hit different-key** `CoeffAt / Scheduled / SearchPublic` comparison!<br>• Ready probes: `SharedReindexReady2752` (`6cf09728fd`), `SelectedDigestReady2752` (`54ab87f819`), `SelectedWordsReady2752` (`ad034c6435`) | **Gap 2 (One-hit off-tag-3 `resultAcross` & `ringAcrossOfTarget`)**: `Search.commonWon` assumes *both* physical searches already hit (`one` and `two`) under `CoeffAt / Scheduled / SearchPublic`. Census `9.4.2` (`ReaderUpperAcross2752` §§1–5) needs **`resultAcross`** assuming **only** left hit `hit : (result x l).2.1 = true`, `x.sk = y.sk`, `x.p = y.p`, `w.getMem 0x18f0 = f.getMem 0x18f0`, `input x l = input y l`, and **off-tag-3 agreement** (`∀ q, unpackWord q.2 0 ≠ 3 → x.h q = y.h q`), plus **`ringAcrossOfTarget`** deducing right hits and `.ht2 → .ht1 → .ht0` carry transfer (§3 & §7). *(And the same `tag = none` elimination via `Retry.base_zero` upgrades `Search.commonWon` to one-hit `eligibleResult` / `eligibleRing` in `NonceUpperAcross2752.md`!)* |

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
   `PathWire.observed K R_idx v` reads register pointers `v.getReg .x17`, `v.getReg .x18` at height $D_p$ and steps downward via `Lower.children v ptr` (32-bit halfwords at `ptr + 16` and `ptr + 20`). Arbitrary machine states `(l.v, r.v)` sharing `(x.p, x.a, x.rowIndex)` can store completely unrelated addresses or words in `x17 / x18` (verified in Suite `F2(a)` of `tools/falsify_reached_paid_cells.py`). Thus `(first, second, down)` in `PathWire.related_observed` **must** come from physical execution (`l.offer : ReturnedOffer l.x l.v l.i` and `r.offer : ReturnedOffer r.x r.v r.i` joined through a common model start/reference).

2. **Exact Pointer-Path Relation (`Together` + Physical Node Relation)**:
   Define boolean-path addressing from the root pair `(x17, x18)` (`Uniform2752NonceOwnerTree.lean:18–23`):
   $$\text{edge } (p_0, p_1)\; b := \text{if } b \text{ then } p_1 \text{ else } p_0,$$
   $$\text{ptr } s : \text{List Bool} \to \text{Word} \quad\text{by}\quad \text{ptr } s\; [] = 0,\quad \text{ptr } s\; (b :: bs) = bs.\text{foldl } (\lambda p\; c \Rightarrow \text{edge } (\text{Lower.children } s\; p)\; c)\; (\text{edge } (s.\text{getReg } .x17, s.\text{getReg } .x18)\; b).$$
   For `PathWire.related_observed K R_idx l.v r.v R`, define two nested relations at height $j \le D_p$:
   - **Structural index alignment** (`OwnerRead.Together D_p l.v r.v`, `Uniform2752NonceOwnerPaths.lean:55`):
     $$R_{\text{tog}}(j, a, b) \;:=\; j \le D_p \;\wedge\; \exists w : \text{List Bool},\; w.\text{length} + j = D_p + 1 \;\wedge\; \text{ptr } l.v\; w = a \;\wedge\; \text{ptr } r.v\; w = b.$$
   - **Full value + tip-link relation (valid even when physical heap and cache addresses differ, `TicketPaths2752`)**:
     $$R_{\text{val}}(j, a, b) \;:=\; R_{\text{tog}}(j, a, b) \;\wedge\; \text{PathWire.words } l.v\; a = \text{PathWire.words } r.v\; b \;\wedge\; \bigl(j = 0 \to \forall u : \text{Bool},\; \text{load } l.v\; (\text{Row.half.child } l.v\; a\; u + 24) = \text{load } r.v\; (\text{Row.half.child } r.v\; b\; u + 24)\bigr),$$
     where `PathWire.words s ptr = (s.getMem ptr, s.getMem (ptr + 8))` and at $j = 0$ the tip's $+16/+20$ child pointers link to the owner's two menu-cache half slots (`OwnerHalf.lean:27`).
   - **Stronger physical equality that holds on the 2,752-byte deterministic lazy allocator** (`OwnerRead.TreeEq D_p l.v r.v`, `Uniform2752NonceOwnerTree.lean:25`):
     $$\text{TreeEq } D_p\; l.v\; r.v \;:=\; \forall w : \text{List Bool},\; 1 \le w.\text{length} \le D_p + 1 \to \text{ptr } l.v\; w = \text{ptr } r.v\; w \;\wedge\; l.v.\text{getMem } p_w = r.v.\text{getMem } p_w \;\wedge\; l.v.\text{getMem } (p_w + 8) = r.v.\text{getMem } (p_w + 8) \;\wedge\; \text{Lower.children } l.v\; p_w = \text{Lower.children } r.v\; p_w$$
     (where $p_w := \text{ptr } l.v\; w$). Under `TreeEq D_p l.v r.v`, taking $R := R_{\text{tog}}$ already implies $a = b$, equal $+0/+8$ digest words, and equal `Lower.children` (including equal winning half-slot addresses at $j = 0$, because `A.pick = e.pick = B.pick` fixes the winning half-slot index `k : Fin 25` in `halfSlot (o, u, k)`!).

#### 2.2 Why `first`, `second`, and `Lower.children` Closure (`down`) Hold — and Why Physical Replay Gives `TreeEq D_p l.v r.v`

1. **`first`, `second`, and `down` on $R_{\text{tog}}$ (`togetherDown`, `OwnerPaths.lean:58`)**:
   - `first`: $w = [\text{false}]$ has length $1$, $1 + D_p = D_p + 1$, $\text{ptr } s\; [\text{false}] = s.\text{getReg } .x17$.
   - `second`: $w = [\text{true}]$ has length $1$, $1 + D_p = D_p + 1$, $\text{ptr } s\; [\text{true}] = s.\text{getReg } .x18$.
   - `down`: Given $j < D_p$ and $R_{\text{tog}}(j + 1, a, b)$ witnessed by $w$ with $w.\text{length} + (j + 1) = D_p + 1$, we have $w.\text{length} = D_p - j \ge 1$. By `ptr_append` (`OwnerTree.lean:43`), for $c \in \{\text{false}, \text{true}\}$:
     $$\text{ptr } s\; (w \mathbin{+\!\!+} [c]) = \text{edge } (\text{Lower.children } s\; (\text{ptr } s\; w))\; c,$$
     and $(w \mathbin{+\!\!+} [c]).\text{length} + j = D_p + 1$. Crucially, `down` is **only invoked for $j < D_p$** (parent height $j + 1 \ge 1$, length $w \le D_p$), so it **never** dereferences below the height-$0$ tips (`w.length = D_p + 1`) into the menu cache.
2. **Physical replay to `TreeEq D_p l.v r.v`**:
   - All owner binary tree nodes ($n \in [2, 2 \cdot 2^H)$) live in $[0\text{x}104000, 0\text{x}800000)$ (`At A c n ptr`), outside `offerFrame`.
   - `al.ownerCarry` (`Uniform2752NoncePaidCatalog.lean:128`) gives equal `.ht0` carry $y_0 := (\text{Payment.result } l.x\; .ht0).2.2 = (\text{Payment.result } r.x\; .ht0).2.2$.
   - Replaying both offers from the same `LocalSeek p y_0 b_0` against `Ordered.focused p (ordinaryZeros s.seed s.hash p) s.hash` (`OwnerFocused.lean:38`, `AlignedOffer.transfer` at `OwnerAligned.lean:25`) composes `OwnerRead.before` (`TreeEq D_p l.v l.i` across `Done.frame`) with `OwnerPeer.across` (`TreeEq D_p l.i e.after` across `PairedHit`) on each side, yielding `lt.trans rt.symm : TreeEq D_p l.v r.v`.

#### 2.3 Summary of All Five `PaidCells` Fields (`OwnerObserved`, `OwnerJoin`, `OwnerTurns`, `OwnerHalf`, `OwnerCommon`, `OwnerPicks`, `OwnerCells`)
1. **`ownerPath`** (`OwnerObserved.lean:73`): `ownerWords` evaluates `PathWire.words` at `sibling R_idx (D_p - q)` via `l.offer.ownerTrees.1.symm.trans (tree.trans r.offer.ownerTrees.1)`.
2. **`owner` query** (`OwnerJoin.lean:23,58`): 8-word `OwnerOffer.query` matches on word `0` (`OfferAt.tag`), word `1` (`OfferAt.pos` at `4320`), words `2, 3` (`tree [false]`), words `4, 5` (`tree [true]`), words `6, 7` (`0`).
3. **`left`, `right` (`menuWords`), and `ring`** (`OwnerCells.lean:27–58`): `same.turns` equates `0x1444` ($u_0$) and `0x144c` ($u_1$); `same.degrees` equates chain degrees $\le 7$; `nodeHigh` ($\text{val} < 131 \cdot 2^{121} < 2 \cdot 2^{128} \implies \text{hi} < 2$) + `limbsUnique` gives `commonNode` from equal `wireLabel`; `MenuMatch.half` at $!u_0$ gives **`left`**; `quarterLink` + `MenuMatch.quarter` at $(u_0, !u_1)$ gives **`right`** and at $(u_0, u_1)$ gives **`ring`**.

#### 2.4 Non-Circular Closure of Gap 1 (`memberCarry` $\to$ `ReachedCarry` $\to$ `ReachedPaidCells`)
`orderedData d f'` (`Uniform2752NonceOrderedData.lean:43`) leaves `(d.row t).raw` and `ordinaryHash t` untouched. Defining `EligibleAt raw hash p l` using `TopReplay.trueLeaf`'s RHS `evalWithAnswerFn (TopReplay.mixed raw hash) (layerLeaves 0 3 0)` determines `(Payment.result l.x .ht0).2.2 < 2^64` uniquely from `(raw, hash, p)` before `orderedData`, discharging `ReachedCarry` unconditionally (worked proof in §6 below).

---

### 3. Part (2) Approach — Census `9.4.2` Four-Model Construction (`resultAcross` & `ringAcrossOfTarget`)

Running `b.commonBuild ly` under **`x.h`** (since `Entry.commonBuild` at `SignLogLowerReturnBuild2752.lean:37` takes an arbitrary `h : Hash`), reindexing `J → I` via `SignLogA5Triples2752.agreement` + `SameDomain.model`, calling **`ModelBuild.run` unmodified** on all four models (`xb, xt, yc, yv`) under `x.h`, ruling out `tag = none` by `Retry.base_zero` vs `hit`, pairing via three `Won.shared` calls (`wb.shared wb`, `wc.shared wc`, `wt.shared wv`), replaying `yc, yv` from `x.h` to `y.h` in one `Issue.replay` step on `us ++ rs` (using `(allow q hq).1 : unpackWord q.2 0 ≠ 3` directly from `SignLogTarget2752.lean:32`!), and applying `Payment.selectedAcross` proves `resultAcross` and cascades across `.ht2 → .ht1 → .ht0` for `ringAcrossOfTarget` (worked proof in §7 below).

---

### 4. Cost, Size, and Build-Time Estimates

- **Signer / Verifier RISC-V binary byte impact**: **`0` bytes (`[0, 0]`, `measured`)** — pure soundness/reduction proofs; zero changes to `SignLogCode2752.lean` or verifier machine code.
- **Already-compiled baseline on `4bd0292a0b` (`origin/bramcohen/astra-w23-issued-roots`)**:
  - `src/Uniform2752NonceOwner*.lean`: **`24` files, `1,865` LoC (`measured` by `F1`)**.
  - `src/ReaderInstalledSelectedResult2752.lean` + `src/Uniform2752Nonce{BuilderShared,PublicTogether,ReplayWon,HitUnique,PhysicalPair}.lean`: **`6` files, `672` LoC (`measured` by `F1`)**.
- **New Lean glue remaining for `opus-g1` to close Gaps 1 & 2**:
  1. **Gap 1 (`Uniform2752NonceMemberCarry.lean` — non-circular `memberCarry` + unconditional `ReachedCarry` / `ReachedStart` / `ReachedPaidCells`)**: **`1` module, `55–85` LoC (`estimated`)**, incremental Linux VM compile time **`15–30 s` (`estimated`)**.
  2. **Gap 2 (`ReaderUpperAcross2752.lean` — `resultAcross` + `ringAcrossOfTarget` + optional 15-line `eligibleResult` / `eligibleRing`)**: **`1` module, `90–125` LoC (`estimated`)** (shortened by ~15 lines because `(permitted u q).1` is already `unpackWord q.2 0 ≠ 3` definitionally in `SignLogTarget2752.lean:32`!), incremental Linux VM compile time **`20–40 s` (`estimated`)**.
  - **Combined new Lean delta on top of `4bd0292a0b`**: **`2` modules, `145–210` LoC (`estimated`), `35–70 s` compile time (`estimated`)**.

---

## Stage 2 — Complete Worked Paper Proofs & Executable Falsification Report

### 6. Worked Paper Proof for Part (1): `TicketPaths2752`, `PaidCells`, and Non-Circular `ReachedPaidCells` (Gap 1)

#### 6.1 Worked Proof of Synchronized Pointer Descent (`PathWire.related_observed` & `Together` / `R_val`)

Let $K \in \text{Fin } 4$, $R \in \mathbb{N}$, $s, t : \text{MachineState}$, and $D_K := \text{OwnerPath.top } (\text{PathWire.owner } K)$.

**Lemma 6.1 (`PathWire.related_observed`, `Uniform2752NonceOwnerPaths.lean:18` / `RelatedObservedReady2752.lean:13`)**.
*Suppose $R_{\text{rel}} : \mathbb{N} \to \text{Word} \to \text{Word} \to \text{Prop}$ satisfies:*
1. $\text{first} : R_{\text{rel}}\; D_K\; (s.\text{getReg } .x17)\; (t.\text{getReg } .x17)$,
2. $\text{second} : R_{\text{rel}}\; D_K\; (s.\text{getReg } .x18)\; (t.\text{getReg } .x18)$,
3. $\text{down} : \forall j < D_K,\; \forall a\; b,\; R_{\text{rel}}\; (j + 1)\; a\; b \to R_{\text{rel}}\; j\; (\text{Lower.children } s\; a).1\; (\text{Lower.children } t\; b).1 \;\wedge\; R_{\text{rel}}\; j\; (\text{Lower.children } s\; a).2\; (\text{Lower.children } t\; b).2$.

*Then for every $j \le D_K$, both*
$$R_{\text{rel}}\; j\; (\text{chosen } R\; j\; (\text{observed } K\; R\; s))\; (\text{chosen } R\; j\; (\text{observed } K\; R\; t))$$
*and*
$$R_{\text{rel}}\; j\; (\text{sibling } R\; j\; (\text{observed } K\; R\; s))\; (\text{sibling } R\; j\; (\text{observed } K\; R\; t))$$
*hold.*

*Proof*. Induct on $d := D_K - j \in \{0, \dots, D_K\}$:
- **Base $d = 0$ ($j = D_K$)**: By `PathWire.observed_top`, $\text{observed } K\; R\; u\; D_K = (u.\text{getReg } .x17, u.\text{getReg } .x18)$ for $u \in \{s, t\}$. If $\text{bit } R\; D_K = 0$, $(\text{chosen}, \text{sibling})$ equals $(\cdot.1, \cdot.2)$, given by $\langle \text{first}, \text{second} \rangle$; if $\text{bit } R\; D_K \ne 0$, $(\text{chosen}, \text{sibling})$ equals $(\cdot.2, \cdot.1)$, given by $\langle \text{second}, \text{first} \rangle$.
- **Step $d = d' + 1$ ($j < D_K$)**: By the induction hypothesis at $j + 1$ (since $D_K - (j + 1) = d'$), its first projection gives
  $$R_{\text{rel}}\; (j + 1)\; (\text{chosen } R\; (j + 1)\; (\text{observed } K\; R\; s))\; (\text{chosen } R\; (j + 1)\; (\text{observed } K\; R\; t)).$$
  *(Note: the induction step uses **only** the `chosen` half of the parent height $j + 1$, never `sibling`!)* Applying `down j (by omega)` and rewriting via `PathWire.observed_next (lt : j < D_K)` — namely $\text{Lower.children } u\; (\text{chosen } R\; (j + 1)\; (\text{observed } K\; R\; u)) = \text{observed } K\; R\; u\; j$ — yields
  $$R_{\text{rel}}\; j\; (\text{observed } K\; R\; s\; j).1\; (\text{observed } K\; R\; t\; j).1 \;\wedge\; R_{\text{rel}}\; j\; (\text{observed } K\; R\; s\; j).2\; (\text{observed } K\; R\; t\; j).2.$$
  Case-splitting on $\text{bit } R\; j = 0$ yields the `(chosen, sibling)` conjunction at $j$ directly or swapped. $\square$

**Lemma 6.2 (Instantiation at $(l.v, r.v)$ — both `TreeEq` and distinct-address `R_val`)**.
1. Define $R_{\text{tog}}(j, a, b) := j \le D_K \wedge \exists w : \text{List Bool},\; w.\text{length} + j = D_K + 1 \wedge \text{ptr } l.v\; w = a \wedge \text{ptr } r.v\; w = b$.
   - `first` holds with $w = [\text{false}]$, `second` holds with $w = [\text{true}]$.
   - `down` (`togetherDown`, `OwnerPaths.lean:58`): if $j < D_K$ and $w.\text{length} + (j + 1) = D_K + 1$, then $1 \le w.\text{length} \le D_K$, so `ptr_append` gives $\text{ptr } u\; (w \mathbin{+\!\!+} [\text{false}]) = (\text{Lower.children } u\; (\text{ptr } u\; w)).1$ and $\text{ptr } u\; (w \mathbin{+\!\!+} [\text{true}]) = (\text{Lower.children } u\; (\text{ptr } u\; w)).2$ with $(w \mathbin{+\!\!+} [c]).\text{length} + j = D_K + 1 \le D_K + 1$.
2. When `tree : TreeEq D_K l.v r.v` holds (via `AlignedOffer.transfer` or `OwnerRead.Mixed.join`), every $(j, a, b)$ satisfying $R_{\text{tog}}(j, a, b)$ has $1 \le w.\text{length} \le D_K + 1$, so `tree w` gives $a = b$, equal $+0/+8$ memory words, and equal `Lower.children` (even at $j = 0$, where `Lower.children` holds the two winning half-cache slot addresses!).
3. Even in an abstract distinct-address setting where tree nodes and menu-cache slots sit at different physical addresses (`Suite F2 Case B`), adjoining $\text{PathWire.words } l.v\; a = \text{PathWire.words } r.v\; b$ and $(j = 0 \to \text{halfMarksMatch } a\; b)$ to $R_{\text{tog}}$ preserves `first`, `second`, and `down` because internal nodes ($1 \le w.\text{length} \le D_K$, $1 \le j \le D_K$) carry identical Merkle digests of their subtrees and tips ($w.\text{length} = D_K + 1$, $j = 0$) carry identical canonical 192-bit half marks (`commonNode` via `nodeHigh < 2` and `limbsUnique`). $\square$

---

#### 6.2 Complete Lean-Ready Worked Proof of Gap 1: Non-Circular `memberCarry` $\to$ `ReachedCarry` $\to$ `ReachedStart` $\to$ `ReachedObservation` $\to$ `ReachedPaidCells`

We work in namespace `Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed` (importing `Uniform2752NonceOwnerStart`, `Uniform2752NoncePaidCatalog`, `Uniform2752NonceTopStep`, and `ReaderInstalledSelectedResult2752`).

**Definition 6.3 (Menu-Independent Eligible Receipt at `(r, h, p)`)**.
For `r : RawTable`, `h : Hash`, `p : P`, and `l : ReturnChoice.Source.Receipt`, define:
```lean
def EligibleAt (r : RawTable) (h : Hash) (p : P) (l : ReturnChoice.Source.Receipt) : Prop :=
  l.x.p = p ∧
  l.Calls ∧
  evalWithAnswerFn l.x.h (Top.leaves l.x.sk) =
    evalWithAnswerFn (TopReplay.mixed r h) (Uniform2752.Reader.PlaceLayers.layerLeaves 0 3 0) ∧
  TopReplay.CoeffAt l.x.sk r l.x.h ∧
  TopReplay.Scheduled r h l.x.h ∧
  l.DirectReads h
```
Notice that `EligibleAt r h p l` makes **zero reference** to `Source`, `Menu`, `menu.active`, `D`, `Trial`, `Message`, `Signature`, or `TicketRow.Key`.

**Lemma 6.4 (Reached Receipts Satisfy `EligibleAt`)**.
*Let `s : ReturnChoice.Source V`, `hb : Bank.book ⊆ D`, `fixed : DirectGate.Fixed s.menu`, and `pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb`. For any `reach : s.Reached D w m z`, `al : l.At s w m q z`, and `tl : l.Calls`, we have `EligibleAt s.raw s.hash l.x.p l`.*

*Proof*.
- `l.x.p = l.x.p` is `rfl`, and `tl : l.Calls` is given.
- Unpack `reach.fit` as `⟨_, _, lc, _, _, _, _, _, la, _, lk⟩`. Rewriting `al.hash, al.sk`, `TopReplay.trueLeaf la lk hb lc pack` (`Uniform2752NonceTopStep.lean:248`) gives `evalWithAnswerFn l.x.h (Top.leaves l.x.sk) = evalWithAnswerFn (TopReplay.mixed s.raw s.hash) (layerLeaves 0 3 0)`.
- `al.setupBuilder reach hb pack` (`Uniform2752NonceBuilderSelected.lean:41`) gives `CoeffAt l.x.sk s.raw l.x.h ∧ Scheduled s.raw s.hash l.x.h`.
- `al.directReads reach.fit hb fixed` (`Uniform2752NonceSelectedQueries.lean:44`) gives `l.DirectReads s.hash`. $\square$

**Lemma 6.5 (Uniqueness and 64-Bit Range of the `.ht0` Carry on `EligibleAt`)**.
*For any `l₁, l₂ : Receipt` satisfying `EligibleAt r h p l₁` and `EligibleAt r h p l₂`:*
1. `(Payment.result l₁.x .ht0).2.2 = (Payment.result l₂.x .ht0).2.2`, *and*
2. `(Payment.result l₁.x .ht0).2.2 < 2^64`.

*Proof*.
1. **Uniqueness**: Let `⟨p₁, tl₁, leaves₁, cx₁, sx₁, dl₁⟩ := h₁` and `⟨p₂, tl₂, leaves₂, cx₂, sx₂, dl₂⟩ := h₂`.
   - Set `place : l₁.x.p = l₂.x.p := p₁.trans p₂.symm`.
   - Since `inputLeaves H sk = evalWithAnswerFn H (Top.leaves sk)`, `leaves₁.trans leaves₂.symm` gives `inputLeaves l₁.x.h l₁.x.sk = inputLeaves l₂.x.h l₂.x.sk`.
   - Applying `TopReplay.passRead` (`Uniform2752NonceTopPass.lean:47`) with `fun q hq => (dl₁ q hq).trans (dl₂ q hq).symm` gives
     $$\text{evalWithAnswerFn } l₁.x.h\; (\text{Top.fullPass } (\text{inputLeaves } l₁.x.h\; l₁.x.sk)) = \text{evalWithAnswerFn } l₂.x.h\; (\text{Top.fullPass } (\text{inputLeaves } l₂.x.h\; l₂.x.sk)).$$
   - Applying `SignerHeap.topFields l₁.launch l₂.launch place` (`Uniform2752NonceTopFields.lean:16`) yields `top.2 : HT3.label l₁.d l₁.x.p.2.2.2.val = HT3.label l₂.d l₂.x.p.2.2.2.val`, and rewriting `l₁.launch.top.target, l₂.launch.top.target` yields `target : l₁.mid.getMem 0x18f0 = l₂.mid.getMem 0x18f0`.
   - For each layer `k : Attached.Layer` assuming `inc : Payment.input l₁.x k = Payment.input l₂.x k`, unpack `⟨_, _, search₁, one₁, _⟩ := tl₁ k` and `⟨_, _, search₂, one₂, _⟩ := tl₂ k`. Since every `q` satisfying `SearchPublic q` has `q.1 : DirectGate.Direct q` (`Uniform2752NoncePaidCatalog.lean:117`), `fun q hq => (dl₂ q hq.1).trans (dl₁ q hq.1).symm` supplies `∀ q, SearchPublic q → l₂.x.h q = l₁.x.h q`. Thus `search₁.commonWon search₂ one₁ one₂ l₁.launch l₂.launch place cx₁ cx₂ sx₁ sx₂ ... target inc` (`Uniform2752NoncePhysicalPair.lean:66`) gives `(Payment.result l₁.x k).2 = (Payment.result l₂.x k).2`.
   - Chaining `k = .ht2` (`inc := rfl`) $\to$ `k = .ht1` (`inc := congrArg Prod.snd eq_ht2`) $\to$ `k = .ht0` (`inc := congrArg Prod.snd eq_ht1`) and taking `congrArg Prod.snd eq_ht0` proves `(Payment.result l₁.x .ht0).2.2 = (Payment.result l₂.x .ht0).2.2`.
2. **64-bit bound `< 2^64`**:
   In fact `(Payment.result x .ht0).2.2 < 2^64` holds unconditionally for **every** `x : Paid`! Unfolding `Payment.result x .ht0 = (Payment.stages x).r1 x.h x.p` (`R9aPaymentTag2752.lean:33`) and `AddressStages.select_eval`, the third projection `.2.2` of any `selectLeaf` evaluation of `fromLeaf (fun a => run x.v .ht0 _ _) _ .ht0` is either `0` (on miss, `< 2^64`) or `readTarget s_end = (s_end.getMem 0x18f0).toNat < 2^64` (`SignLogSegments2752.lean:88`, by `BitVec.isLt` on `64`-bit `Word`)! Alternatively, under `EligibleAt r h p l₁`, `tl₁ .ht0` gives `⟨_, _, search₁, one₁, _⟩`, and `selectedResult` (`ReaderInstalledSelectedResult2752.lean:35`, using the base/chosen `Selected` pairs already constructed inside `search₁.commonWon search₁ one₁ one₁`) rewrites `(Payment.result l₁.x .ht0).2.2` directly to `readTarget (evalWithAnswerFn l₁.x.h (run l₁.x.v .ht0 _ _)).1 = ((...).1.getMem 0x18f0).toNat < 2^64` (`BitVec.isLt`). $\square$

**Definition 6.6 & Theorem 6.7 (Non-Circular `memberCarry` Discharging `ReachedCarry`, `ReachedStart`, `ReachedObservation`, and `ReachedPaidCells`)**.
In `SignedRow` (with `d : DirectData (Member F T a D R)`, `hb : Bank.book ⊆ D`, `Q : ℕ`), observe that for **any** `f' : OwnerInputs (Member F T a D R)`:
- `(issuedSource (orderedData d f') hb Q t).raw = t.val.2.1.1 = (issuedSource d hb Q t).raw` (`rfl`), and
- `(issuedSource (orderedData d f') hb Q t).hash = ordinaryHash t = (issuedSource d hb Q t).hash` (`rfl`),
because `orderedData d f'` (`Uniform2752NonceOrderedData.lean:43`) modifies only `cache` and `quarterExam`!

Define:
```lean
noncomputable def memberCarry
    (t : Member F T a D R) (p : P) : Fin (2^64) :=
  if h : ∃ l : ReturnChoice.Source.Receipt,
      EligibleAt t.val.2.1.1 (ordinaryHash t) p l then
    ⟨(Payment.result h.choose.x .ht0).2.2, (eligibleCarry_lt h.choose_spec)⟩
  else 0
```
*Then for every `input : ShrincsGolf.Input legacy2752.sizes .sign`, `f : OwnerInputs (Member F T a D R)`, and `t : Member F T a D R`:*
1. `ReachedCarry input d f memberCarry hb Q t` *holds unconditionally;*
2. `ReachedStart d (f.withCarry input memberCarry) hb Q t` *holds unconditionally (via `reachedStart_iff.mpr`, `OwnerStart.lean:69`);*
3. `(issuedSource (orderedData d (f.withCarry input memberCarry)) hb Q t).ReachedObservation D` *holds unconditionally (via `orderedObservation`, `OwnerOrdered.lean:54`);*
4. `(issuedSource (orderedData d (f.withCarry input memberCarry)) hb Q t).ReachedPaidCells D` *and `orderedCatalog` hold unconditionally (via `ReachedObservation.cells`, `OwnerActive.lean:39`, and `orderedCatalog`, `OwnerOrdered.lean:63`) — eliminating the `ReachedStart` conjunct from `PaidOrderedInputs` (`OwnerMarked.lean:65`)!*

*Proof*. Unfold `ReachedCarry`: let `s := issuedSource (orderedData d (f.withCarry input memberCarry)) hb Q t`, and let `w, m, z, reach, q, _, l, al, calls, _, _` be given. Since `s.raw = t.val.2.1.1`, `s.hash = ordinaryHash t`, `directFixed (orderedData d (f.withCarry input memberCarry)) hb Q t : DirectGate.Fixed s.menu`, and `s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb` (`rfl`), Lemma 6.4 gives `el : EligibleAt t.val.2.1.1 (ordinaryHash t) l.x.p l`. Thus `hex : ∃ l', EligibleAt t.val.2.1.1 (ordinaryHash t) l.x.p l'` holds (witnessed by `⟨l, el⟩`). Unfolding `memberCarry t l.x.p` with `dif_pos hex` gives `(memberCarry t l.x.p).val = (Payment.result hex.choose.x .ht0).2.2`, which equals `(Payment.result l.x .ht0).2.2` by Lemma 6.5(1) applied to `hex.choose_spec` and `el`. Claims (2)–(4) follow immediately by applying `reachedStart_iff.mpr`, `orderedObservation`, and `ReachedObservation.cells`. $\square$

---

#### 6.3 Explicit Answer to `opus-g1`'s Question: Does `memberCarry` Require Carry Independence Across Different Issued Ticket Keys (`q₁ ≠ q₂` / Different Messages at One Place), and What Supplies It?

**Question (`primary` / `opus-g1`)**:
*Does `memberCarry` need `(Payment.result l.x .ht0).2.2` to be independent of the issued ticket key `q` (different messages `m ≠ n`, salts `l.x.r ≠ r.x.r`, digests `l.x.a ≠ r.x.a`, or trials `w ≠ v` landing at the same place `p`), seeing that `Receipt.At.ownerCarry` (`Uniform2752NoncePaidCatalog.lean:128`) is stated for two receipts sharing one `q` and `(same : l.Shared r)`? And what supplies that independence?*

**Answer**:
1. **Yes — `memberCarry t p` MUST be independent of the issued ticket key `q` (and message `m`) at fixed `(member t, place p)`**:
   In `SignedRow.ReachedCarry` (`Uniform2752NonceOwnerStart.lean:61`), `k t p : Fin (2^64)` is a single function of `(t, p)` alone, quantified **outside** `∀ (w : Trial Empty) m z, s.Reached D w m z → ∀ q, q = issuedKey w m z → ∀ l, l.At s w m q z → ...`. Two distinct trials/messages `(w, m, z)` and `(v, n, y)` of the same member `t` can produce **distinct issued keys `q₁ = issuedKey w m z ≠ issuedKey v n y = q₂`** (distinct salts `l.x.r ≠ r.x.r` and distinct 256-bit message digests `l.x.a ≠ r.x.a`) that happen to select the **same `Place` `p = l.x.p = r.x.p`** (for example, different owner/ring turn bits in `a` that project to the same `(ht0, ht1, ht2, ht3)` coordinates `p`). Both receipts must see `(k t p).val = (Payment.result _.x .ht0).2.2`.

2. **What supplies that independence — and why `ownerCarry`'s `{q}` and `same : l.Shared r` were purely accidental section-variable over-bindings**:
   Physically, in the 2,752-byte signer, the message `m`, salt `x.r`, and message digest `x.a` **only** choose *which* place `x.p` is visited (and the owner/ring turn bits *after* `.ht0`). Even though `Payment.stages x` is written `(program x.v).S x.r x.a` (`R9aPaymentTag2752.lean:25`), the lower-layer stage runners `run x.v k target place` ignore `x.r` and `x.a`, and **`Search.commonWon`** (`Uniform2752NoncePhysicalPair.lean:66`) + **`Payment.selectedAcross`** (`ReaderInstalledSelectedResult2752.lean:45`) already prove `(Payment.result x k).2 = (Payment.result y k).2` for **arbitrary `x, y : Paid` with `x.m ≠ y.m`, `x.r ≠ y.r`, `x.a ≠ y.a`, `x.sk ≠ y.sk`** from `place : x.p = y.p` alone!

   Check every single call inside `Receipt.At.upperAndCarry` (`Uniform2752NoncePaidCatalog.lean:87–126`) when we generalize `{q}` to **two unrelated ticket keys `{q₁ q₂ : TicketRow.Key}`** and replace `(same : l.Shared r)` by **`(place : l.x.p = r.x.p)`**:
   - **`al.directReads left.fit hb fixed`** (`Uniform2752NonceSelectedQueries.lean:44`): single-receipt lemma on `(l, q₁)`; never compares `q₁` to `q₂`. Likewise `ar.directReads right.fit hb fixed` only uses `(r, q₂)`.
   - **`Receipt.At.commonTop`** (`Uniform2752NonceSelectedTop.lean:33`): in `Uniform2752NonceSelectedTop.lean`, `variable {q : TicketRow.Key}` accidentally gave `al` and `ar` the same `q`, **but its 4-line proof body never mentions `q`, `al.salt`, `al.word`, `ar.salt`, or `ar.word`**:
     ```lean
     obtain ⟨_,_,lc,_,_,_,_,_,la,_,lk⟩ := left.fit
     obtain ⟨_,_,rc,_,_,_,_,_,ra,_,rk⟩ := right.fit
     rw [al.hash, al.sk, ar.hash, ar.sk]
     exact (TopReplay.trueLeaf la lk hb lc pack).trans (TopReplay.trueLeaf ra rk hb rc pack).symm
     ```
     Each side independently equals **`evalWithAnswerFn (TopReplay.mixed s.raw s.hash) (layerLeaves 0 3 0)`** (`Uniform2752NonceTopStep.lean:248`), which depends **only on `(s.raw, s.hash)`**!
   - **`TopReplay.passRead`** (`Uniform2752NonceTopPass.lean:47`): uses only the `Top.leaves` equality above plus `dl : l.DirectReads s.hash` and `dr : r.DirectReads s.hash`.
   - **`SignerHeap.topFields l.launch r.launch place pass`** (`Uniform2752NonceTopFields.lean:16`): takes **`(place : l.x.p = r.x.p)`** — never `l.Shared r` or `q₁ = q₂`! Its `.1.2` gives `HT3.label l.d l.x.p.2.2.2.val = HT3.label r.d r.x.p.2.2.2.val`, so `l.launch.top.target` and `r.launch.top.target` give `target : l.mid.getMem 0x18f0 = r.mid.getMem 0x18f0`.
   - **`al.setupBuilder left hb pack` and `ar.setupBuilder right hb pack`** (`Uniform2752NonceBuilderSelected.lean:41`): single-receipt lemmas on `(l, q₁)` and `(r, q₂)` respectively, giving `CoeffAt _.x.sk s.raw _.x.h` and `Scheduled s.raw s.hash _.x.h`.
   - **`search.commonWon other one two l.launch r.launch place cx cy sx sy ... target inc`** (`Uniform2752NoncePhysicalPair.lean:66`): takes **`(place : l.x.p = r.x.p)`** — zero `l.Shared r`, zero `q₁ = q₂`, zero `m = n`, zero `x.sk = y.sk`! Cascading `.ht2` (`inc := rfl`) $\to$ `.ht1` $\to$ `.ht0` yields `(Payment.result l.x .ht0).2.2 = (Payment.result r.x .ht0).2.2`.

3. **Drop-in Generalized Theorem for `opus-g1` (if comparing two `Reached` receipts directly at `{q₁ q₂}` or via `EligibleAt`)**:
   ```lean
   theorem Receipt.At.ownerCarryAtPlace {q₁ q₂ : TicketRow.Key}
       (al : l.At s w m q₁ z) (ar : r.At s v n q₂ y)
       (left : s.Reached D w m z) (right : s.Reached D v n y)
       (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
       (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
       (tl : l.Calls) (tr : r.Calls) (place : l.x.p = r.x.p) :
       (Payment.result l.x .ht0).2.2 = (Payment.result r.x .ht0).2.2
   ```
   And because `orderedData d (f.withCarry input memberCarry)` defines `s.menu` from `memberCarry`, factoring `ownerCarryAtPlace` through the menu-independent predicate `EligibleAt t.val.2.1.1 (ordinaryHash t) p l` (Definition 6.3 & Lemma 6.5, which packages the exact 6 single-receipt outputs `l.x.p = p`, `l.Calls`, `TopReplay.trueLeaf`, `CoeffAt`, `Scheduled`, `DirectReads`) gives **both** ticket-key/message independence (`q₁ ≠ q₂`, `m ≠ n`, `w.sk ≠ v.sk`) **and** non-circularity before `orderedData` in one 35-line proof! *(Verified empirically in Suite `F3` of `tools/falsify_reached_paid_cells.py` across 128 distinct-key, distinct-message, divergent-tag-3 trials.)*

---

### 7. Worked Paper Proof for Part (2): Census `9.4.2` Four-Model Construction (`resultAcross` & `ringAcrossOfTarget`)

We work in `Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment` (importing `Uniform2752NoncePhysicalPair`, `Uniform2752NonceReplayWon`, `Uniform2752NonceBuilderShared`, `ReaderInstalledSelectedResult2752`, `R9aPaymentChain2752`, and `SignLogReturnReports2752`).

#### 7.1 Auxiliary Bridge: `ModelRun` Under `x.h` $\to$ `ReplayWon` Under `y.h` via Off-Tag-3 Agreement

**Lemma 7.1 (`heapAllowed_agree`)**.
*Let `p : Place`, `l : Layer`, `qs : List Query`, and `h₁ h₂ : Hash`. If `allow : heapAllowed p l qs` and `same : ∀ q, unpackWord q.2 0 ≠ 3 → h₁ q = h₂ q`, then `∀ q ∈ qs, h₂ q = h₁ q`.*

*Proof*. By definition, `heapAllowed p l qs` means `∀ q ∈ qs, permitted (addr (judgeIndex l) p) q`. In `SignLogTarget2752.lean:32`, `permitted u q` is defined as `unpackWord q.2 0 ≠ 3 ∧ ∀ b, row2752 q = some b → b = u`. Hence for any `q ∈ qs`, `(allow q hq).1 : unpackWord q.2 0 ≠ 3`, so `(same q (allow q hq).1).symm : h₂ q = h₁ q`. *(Zero packet-decoding cases needed!)* $\square$

**Lemma 7.2 (`ModelRun.toReplayWon`)**.
*Suppose `run : ModelRun y l n h₁ p I (some G) zs t` and `ag : ∀ q ∈ zs, h₂ q = h₁ q`. Then `ReplayWon y l n h₂ p I G zs t`.*

*Proof*. Unpack `run` as `⟨⟨j, path, trace, room⟩, res, idx, pos, tab, lf⟩`. Since `tag = some G`, `res : FinishAt h₁ l I (some G) t` has first projection `res.1 : Won l I G t` (which does not mention `h₁`). Applying `Issue.replay path trace ag` (`SignLogTraceReplay2752.lean:119`) yields `⟨path₂, trace₂⟩` with the **same** step count `j` (so `j + 7000 ≤ CYCLE_LIMIT` is unchanged) and the **same** endpoint `t` (so `idx, pos, tab, lf` are unchanged). Packing `⟨⟨j, path₂, trace₂, room⟩, res.1, idx, pos, tab, lf⟩` gives `ReplayWon y l n h₂ p I G zs t` (`Uniform2752NonceReplayWon.lean:23`). $\square$

---

#### 7.2 Complete Worked Proof of `resultAcross` (Census `9.4.2`)

**Theorem 7.3 (`resultAcross`)**.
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

*Proof*.
1. **Cross-entry `CallSide`**:
   `have side₀ : CallSide l s r := searchSide a b place top inc` (`Uniform2752NoncePhysicalPair.lean:48`).

2. **Physical and model builds for BOTH `a` and `b` under `x.h`**:
   Apply `Entry.commonBuild` (`SignLogLowerReturnBuild2752.lean:37`) at `h := x.h` to both entries:
   - `obtain ⟨tx, qs, I, bx_phys, sx_sh, tree_I, _, _, _, _, mb_xb, mb_xt⟩ := a.commonBuild lx x.h`
   - `obtain ⟨ty, us, J, by_phys, sy_sh, _, _, _, _, allow_us, mb_yc₀, mb_yv₀⟩ := b.commonBuild ly x.h`.

3. **Same-key builder reindexing (`J → I`)**:
   - Unpack `⟨ux, ex, out_x⟩ := bx_phys.cut` and `⟨uy, ey, out_y⟩ := by_phys.cut` (`Leaf.Built l x.h ux tx` and `Leaf.Built l x.h uy ty`).
   - **Equal tree register (`ux.getReg .x11 = uy.getReg .x11`)**: By `a.physicalTree`, `b.physicalTree`, and `place`, `s.getReg .x11 = r.getReg .x11` via `BitVec.eq_of_toNat_eq`. Composing `ex.kept .x11 (by decide)` and `(ey.kept .x11 (by decide)).symm` gives `tree_eq : ux.getReg .x11 = uy.getReg .x11`.
   - **Equal 128-bit installation seed (`seedWords ux = seedWords uy`)**: By `ex.mem 24`, `ex.mem 16`, `ey.mem 24`, `ey.mem 16` (`LowerFrames.Leaf` preserves `[0, 32)`), `seedWords ux = seedWords s` and `seedWords uy = seedWords r`. By `a.req.seed` (from `lx.seed` preserved through `a.req.fields` at `16, 24`), `b.req.seed` (from `ly.seed`), and `key : x.sk = y.sk`, `seedWords s = seedWords r`, hence `key_eq : seedWords ux = seedWords uy`.
   - Applying `SignLogA5Triples2752.agreement out_x out_y key_eq tree_eq` gives `∀ f' < leaves l, ∀ k < 9, tx.getMem (source f' k) = ty.getMem (source f' k)`.
   - Together with `bx_phys.tree : tx.getMem 0xb2008 = s.getReg .x11` and `by_phys.tree : ty.getMem 0xb2008 = r.getReg .x11`, we obtain `dom : SameDomain l I J` (`Uniform2752NonceBuilderShared.lean:18`):
     - `dom.1 : I.tree = J.tree := sx_sh.1.symm.trans (bx_phys.tree.trans (s_x11_eq_r_x11.trans (by_phys.tree.symm.trans sy_sh.1)))`,
     - `dom.2 : ∀ f' < leaves l, ∀ k < 9, I.triple f' k = J.triple f' k := fun f' hf hk => (sx_sh.2.1 f' hf k hk).symm.trans ((agreement out_x out_y key_eq tree_eq hf hk).trans (sy_sh.2.1 f' hf k hk))`.
   - Reindex the right physical shared state and both right `ModelBuild`s to `I`:
     - `sy_sh_I : Shared l I ty := dom.shared sx_sh sy_sh`
     - `mb_yc : ModelBuild y r l (input y l) x.h us I (baseAt y.p l) := dom.model sx_sh mb_yc₀`
     - `mb_yv : ModelBuild y r l (input y l) x.h us I (chosenAt y.p l) := dom.model sx_sh mb_yv₀`.

4. **Physical `setupSeek` and `Traverse.together` under `x.h`**:
   - Unpack `⟨sx_seek, _, _, _, _, pa⟩ := bx_phys.setupSeek sx_sh a.counts` and `⟨sy_seek, _, _, _, _, pb⟩ := by_phys.setupSeek sy_sh_I b.counts`.
   - `have ⟨cs_x, _⟩ := pa.caller sx_sh a.req.pad` (`SignLogLowerReturnModel2752.lean:22`).
   - `have across : Side l sx_seek sy_seek := side₀.atSeek pa pb`.
   - Invoke `Traverse.together` (`SignLogLowerReturnLoop2752.lean`):
     `obtain ⟨tag, rs, _, valid, _, allow_rs, models⟩ := Traverse.together x.h tree_I pa.seek cs_x (fun w fr => a.callbackAllowed (pa.frame.trans fr)) shape_zero rfl links_zero Produced.empty (zeroArchive l I x.h)`.
   - Notice `models : ∀ a', AtSeek l I H₀ a' → Caller l I a' → Side l sx_seek a' → ∃ v', FinishRun l I x.h H₀ a' tag rs v'`. For the right entry `sy_seek`, define:
     `models_y : ∀ a', AtSeek l I H₀ a' → Caller l I a' → Side l sy_seek a' → ∃ v', FinishRun l I x.h H₀ a' tag rs v'`
     by `fun a' hk hc sd => models a' hk hc ⟨across.digit.trans sd.digit, across.parent.trans sd.parent, across.target.trans sd.target, across.pad.trans sd.pad, across.count.trans sd.count⟩`.

5. **Run all FOUR models under `x.h` via unmodified `ModelBuild.run`**:
   - `obtain ⟨xb, mx_b⟩ := mb_xb.run a pa models` (`ModelRun x l (input x l) x.h (baseAt x.p l) I tag (qs ++ rs) xb`)
   - `obtain ⟨xt, mx_t⟩ := mb_xt.run a pa models` (`ModelRun x l (input x l) x.h (chosenAt x.p l) I tag (qs ++ rs) xt`)
   - `obtain ⟨yc, my_c⟩ := mb_yc.run b pb models_y` (`ModelRun y l (input y l) x.h (baseAt y.p l) I tag (us ++ rs) yc`)
   - `obtain ⟨yv, my_v⟩ := mb_yv.run b pb models_y` (`ModelRun y l (input y l) x.h (chosenAt y.p l) I tag (us ++ rs) yv`).

6. **Rule out `tag = none` using left `hit`**:
   Case-split on `tag`:
   - `case none =>` `mx_b.result : xb.pc = resultPC l ∧ xb.getReg .x10 = 0 ∧ xb.getReg .x2 = 0x18d0`, and `mx_b.path` gives `⟨j, pre, _, room⟩` with `j + 7000 ≤ CYCLE_LIMIT` (so `j + 4 ≤ CYCLE_LIMIT` by `omega`). Then `Retry.base_zero pre mx_b.result.1 mx_b.result.2.1 (by omega)` (`SignLogReturnReports2752.lean:80`) proves `(evalWithAnswerFn x.h (run x.v l (input x l) (baseAt x.p l))).1.pc ≠ successPC l`, contradicting `(Payment.flag x l).mp hit` (`R9aPaymentTag2752.lean:42`)!
   - `case some G =>` proceed with `G : Heap`.

7. **Extract `Won`, apply `Won.shared` three times, replay `yc, yv` to `y.h`, and apply `selectedAcross`**:
   - Let `wb : Won l I G xb := mx_b.result.1`, `wt : Won l I G xt := mx_t.result.1`, `wc : Won l I G yc := my_c.result.1`, `wv : Won l I G yv := my_v.result.1`.
   - `obtain ⟨pa_pair, pick_xb, _, _⟩ := wb.shared wb (baseAt x.p l)`
   - `obtain ⟨pe_pair, pick_yc, _, _⟩ := wc.shared wc (baseAt y.p l)`
   - `obtain ⟨pd_pair, pick_xt, pick_yv, cells⟩ := wt.shared wv x.p` (`cells : SameCells l x.p xt yv pd_pair`), and `rw [place] at pick_yv` (`pick_yv : Picked y.p l pd_pair yv`).
   - Rewriting `← place` in `allow_us : heapAllowed y.p l us` gives `heapAllowed x.p l us`. Combined with `allow_rs : heapAllowed x.p l rs`, `allow_urs : heapAllowed x.p l (us ++ rs)` holds (`fun q mem => (List.mem_append.mp mem).elim (allow_us' q) (allow_rs q)`). By Lemma 7.1, `ag_urs : ∀ q ∈ us ++ rs, y.h q = x.h q := heapAllowed_agree allow_urs same`.
   - By Lemma 7.2 (`ModelRun.toReplayWon`), `ry_c := my_c.toReplayWon ag_urs` and `ry_v := my_v.toReplayWon ag_urs` give `ReplayWon y l (input y l) y.h _ I G (us ++ rs) _` on `yc` and `yv`.
   - Construct all four `Selected` witnesses (`SignLogLowerReturnModel2752.lean:68`, `Uniform2752NonceReplayWon.lean:59`):
     - `bx : Selected x.h x.v l (input x l) (baseAt x.p l) (baseAt x.p l) xb pa_pair (qs ++ rs) := mx_b.selected pick_xb rfl (by cases l <;> rfl)`
     - `cx : Selected x.h x.v l (input x l) (chosenAt x.p l) x.p xt pd_pair (qs ++ rs) := mx_t.selected pick_xt (by cases l <;> rfl) rfl`
     - `by_r : Selected y.h y.v l (input y l) (baseAt y.p l) (baseAt y.p l) yc pe_pair (us ++ rs) := ry_c.selected pick_yc rfl (by cases l <;> rfl)`
     - `cy : Selected y.h y.v l (input y l) (chosenAt y.p l) y.p yv pd_pair (us ++ rs) := ry_v.selected pick_yv (by cases l <;> rfl) rfl`.
   - Finally, `exact selectedAcross place bx cx by_r cy cells` (`ReaderInstalledSelectedResult2752.lean:45`) concludes `(result x l).2 = (result y l).2`. $\square$

---

#### 7.3 Worked Proof of `ringAcrossOfTarget` (Three-Layer Cascade `.ht2 → .ht1 → .ht0`)

**Theorem 7.4 (`ringAcrossOfTarget`)**.
```lean
theorem ringAcrossOfTarget {x y : Paid} {d w e f u : MachineState}
    (lx : Launch x d w) (cx : RingCut x d w u) (ly : Launch y e f)
    (arr : Arrived y.t y.h f) (key : x.sk = y.sk) (place : x.p = y.p)
    (top : w.getMem 0x18f0 = f.getMem 0x18f0)
    (same : ∀ q, unpackWord q.2 0 ≠ 3 → x.h q = y.h q) :
    ∃ v, RingCut y e f v ∧ (result x .ht0).2.2 = (result y .ht0).2.2
```

*Proof*.
1. **Unpack left `RingCut` (`R9aPaymentChain2752.lean:77`)**:
   - `obtain ⟨u₀, s₀, t₀, z₀, c₀, h₀⟩ := cx`
   - Invert `c₀ : Chain x d w .ht0 u₀` (`| low c₁ h₁ =>`) and `c₁ : Chain x d w .ht1 _` (`| mid c₂ h₂ =>`) and `c₂ : Chain x d w .ht2 w` (`| top _ =>`).
   - Extract the three lefthits via `Search.tag` (`R9aPaymentTag2752.lean:48`):
     - `hit₂ : (result x .ht2).2.1 = true := h₂.search.tag.mpr h₂.one`
     - `hit₁ : (result x .ht1).2.1 = true := h₁.search.tag.mpr h₁.one`
     - `hit₀ : (result x .ht0).2.1 = true := h₀.search.tag.mpr h₀.one`.
2. **Layer `.ht2`**:
   - Start the right chain with `cy₂ : Chain y e f .ht2 f := .top arr`.
   - `obtain ⟨sy₂, ty₂, ry₂⟩ := Payment.search ly cy₂.facts.2.1` (`R9aPaymentBank2752.lean:30`).
   - `have eq₂ : (result x .ht2).2 = (result y .ht2).2 := resultAcross lx ly h₂.search.entry ry₂.entry key place top rfl hit₂ same`.
   - `have yhit₂ : (result y .ht2).2.1 = true := (congrArg Prod.fst eq₂).symm.trans hit₂`.
   - `obtain ⟨zy₂, hy₂⟩ := ry₂.carry yhit₂` (`R9aPaymentTag2752.lean:64`).
   - Since `input x .ht1 = (result x .ht2).2.2` and `input y .ht1 = (result y .ht2).2.2`, `inc₁ : input x .ht1 = input y .ht1 := congrArg Prod.snd eq₂`. Rewrite `← inc₁` (or noticing `hy₂` already has target `(result y .ht2).2.2 = input y .ht1`) to form `cy₁ : Chain y e f .ht1 _ := .mid cy₂ hy₂`.
3. **Layer `.ht1`**:
   - `obtain ⟨sy₁, ty₁, ry₁⟩ := Payment.search ly cy₁.facts.2.1`.
   - `have eq₁ : (result x .ht1).2 = (result y .ht1).2 := resultAcross lx ly h₁.search.entry ry₁.entry key place top inc₁ hit₁ same`.
   - `have yhit₁ : (result y .ht1).2.1 = true := (congrArg Prod.fst eq₁).symm.trans hit₁`.
   - `obtain ⟨zy₁, hy₁⟩ := ry₁.carry yhit₁`, forming `cy₀ : Chain y e f .ht0 _ := .low cy₁ hy₁` and `inc₀ : input x .ht0 = input y .ht0 := congrArg Prod.snd eq₁`.
4. **Layer `.ht0`**:
   - `obtain ⟨sy₀, ty₀, ry₀⟩ := Payment.search ly cy₀.facts.2.1`.
   - `have eq₀ : (result x .ht0).2 = (result y .ht0).2 := resultAcross lx ly h₀.search.entry ry₀.entry key place top inc₀ hit₀ same`.
   - `have yhit₀ : (result y .ht0).2.1 = true := (congrArg Prod.fst eq₀).symm.trans hit₀`.
   - `obtain ⟨zy₀, hy₀⟩ := ry₀.carry yhit₀`.
   - Return `⟨(Issue.treeRun y.h _ .ht0).1, ⟨_, sy₀, ty₀, zy₀, cy₀, hy₀⟩, congrArg Prod.snd eq₀⟩`. $\square$

*(Remark on one-hit different-key `eligibleResult` / `eligibleRing` in `NonceUpperAcross2752.md`: replacing step (2)–(3) of Theorem 7.3 with `b.commonBuild ly y.h` + `builderAcross` + `togetherPublic` + `ModelBuild.replayWon` — exactly as already implemented in `Search.commonWon` at `Uniform2752NoncePhysicalPair.lean:66`, but replacing `two : b.getReg .x10 = 1` by the `tag = none` elimination of step (6) — immediately proves one-hit `eligibleResult` and `eligibleRing` in ~25 lines if needed alongside `resultAcross`.)*

---

### 8. `PaidInactiveSuccess` at Inactive Places and the Non-Circular `offerCarry` Construction of `f`

`opus-g1` raised a sharp follow-up question on `paidOrderedDraw` (`Uniform2752NonceOwnerRanks.lean:51`):
in addition to `ReachedStart` / `ReachedCarry` (for active places), `paidOrderedDraw` requires
```lean
def PaidInactiveSuccess : Prop :=
  let rs := paidOrderedRows d f hb Q
  ∀ (z : carrier rs Q sites × Half × Half)
    (ok : (installedDraw rs Q sites back).usable z.1) (p : P),
    let t := indexAt rs Q sites back ⟨z.1,ok⟩
    let w := runTrial rs Q sites back inside z
    ¬ (rs t).menu.active p → Offered w.sk w.h p →
      ∃ r, Ordered.observed p (Count.physicalZeros w.sk w.h p) w.h
        (f.start t p) (f.higher t p) = some r
```
With `f := f₀.withCarry input k`, `f.start t p = ownerStartAt input p (k t p)` is used at **every** `(t, p)` — both active and inactive — and `(rs t).menu.active p` itself depends on `f.start t p` (via `orderedCache` $\to$ `orderedTable`), so patching `f` piecewise on `active p` vs `¬ active p` would be circular.

We answer both parts of `opus-g1`'s question directly and give the exact non-circular replacement **`offerCarry`** (quantifying over **`x : Paid` with `Launch` + `RingCut`** instead of `l : Receipt`).

#### 8.1 Direct Diagnosis: Both Arbitrary Carry (`0`) and `Receipt`-Only `memberCarry` Fail `PaidInactiveSuccess`

1. **`PaidInactiveSuccess` does NOT hold at an arbitrary carry value (such as `0`)**:
   - `ownerStartAt input p k` satisfies `LocalSeek p k.val b`, which sets `(b.getMem 0x18f0).toNat = k.val` (`Uniform2752NonceMixedSeek.lean:18`).
   - During the owner search from `b`, `0x18f0` is the `.ht0` target word checked by `OwnerOffer` (`mixedOffer` at `Uniform2752NonceMixedSeek.lean:41` and `ReturnedOffer.mixedReturn` at `Uniform2752NonceMixedReached.lean:36` require `k.val = (Payment.result x .ht0).2.2`).
   - If `k.val = 0 ≠ (Payment.result x .ht0).2.2`, the synthetic owner walk from `b` checks its owner roots against `0` instead of `(Payment.result x .ht0).2.2`, can exit with `x10 = 0` (`zeroExit`), and `Ordered.observed` returns `none`, falsifying `PaidInactiveSuccess`.

2. **§6.2's `Receipt`-only `memberCarry` has a genuine gap at ring-less inactive `Offered` places**:
   - In `Supplier.Cache.active` (`ReaderPhysicalSupplier2752.lean:32`), `(rs t).menu.active p` is `c.success p ∧ ∀ s, s.p = widen (packed p) → VariableSlot s → (c.labels s).Nodup`.
   - Meanwhile, `Offered w.sk w.h p` (`Uniform2752NonceOffered.lean:39`) is:
     $$\exists (x : \text{Paid})\; (v_0\; t_0 : \text{MachineState}),\; x.sk = w.sk \wedge x.h = w.h \wedge x.p = p \wedge \text{Arrived } (\text{tailEntry } x.sk\; x.m)\; x.h\; x.t \wedge \text{ReturnedOffer } x\; v_0\; t_0.$$
   - Crucially, `Offered` requires **only `ReturnedOffer`** (the owner offer succeeded *before* the final ring opening stage), whereas a `Receipt` (`Uniform2752NonceReturnReceipt.lean:191`) additionally requires the final ring opening stage to succeed (`l.r.payload = some sig`)!
   - Therefore, if at some `(t, p)` an `Offered w.sk w.h p` witness `x` exists with `(Payment.result x .ht0).2.2 ≠ 0`, **but the post-`OwnerOffer` ring stage fails on every trial so no `Receipt` exists at `(t, p)`** (and `¬ (rs t).menu.active p` holds, e.g. due to a duplicate menu label `¬ Nodup`), §6.2's `Receipt`-only `memberCarry t p` falls into `else 0` and breaks `PaidInactiveSuccess`! *(Reproduced and caught in Suite `F6` of `tools/falsify_reached_paid_cells.py`.)*

3. **`f.higher t p` requirement**:
   In `Ordered.observed p z h b U = checked p (focused p z h) b U ...` (`Uniform2752NonceCheckedObservation.lean:24,55`), `U` (`f.higher t p`) is the second conjunct of `Checked` (`¬ U → Ordered.observed = none` by `checkedNone`). None of the four occurrences of `.higher` in `OrderedData` / `OwnerOrdered` / `OwnerRanks` ever requires `¬ f.higher t p`; they only require `f.higher t p` to hold whenever `Offered w.sk w.h p` holds.

---

#### 8.2 The Non-Circular Solution: `EligiblePaid` & `offerCarry` (Quantifying Over `Paid` + `Launch` + `RingCut` Instead of `Receipt`)

Unfold `ReturnedOffer x v₀ t₀` (`R9aPaymentSplit2752.lean:27`):
```lean
def ReturnedOffer (x : Paid) (v t : MachineState) : Prop :=
  ∃ d w u s a b, Launch x d w ∧ RingCut x d w u ∧
    Front x d w (result x .ht0).2.2 u s a b ∧
    ∃ n m, Prefix image x.h ownerStop s v n ∧ Prefix image x.h ownerStop v t m ∧
      AtSelection x v t
```
**Every `ReturnedOffer x v₀ t₀` — BOTH `l.offer` inside an active `Receipt` AND `ret_out` inside an inactive `Offered w.sk w.h p` — already carries `Launch x d₀ w₀` and `Payment.RingCut x d₀ w₀ u₀`!** And `RingCut x d₀ w₀ u₀` (`R9aPaymentChain2752.lean:77`) unpacks directly into all three lower `Search` hits (`.ht2`, `.ht1`, `.ht0`, each with `one : _.getReg .x10 = 1`) with **zero `Receipt` needed**.

**Definition 8.1 (Menu- and Receipt-Independent `EligiblePaid` and `offerCarry`)**.
For `r : RawTable`, `h : Hash`, `p : P`, and `x : Paid`, define:
```lean
def EligiblePaid (r : RawTable) (h : Hash) (p : P) (x : Paid) : Prop :=
  x.p = p ∧
  (∃ d₀ w₀ u₀, Launch x d₀ w₀ ∧ Payment.RingCut x d₀ w₀ u₀) ∧
  evalWithAnswerFn x.h (Top.leaves x.sk) =
    evalWithAnswerFn (TopReplay.mixed r h)
      (Uniform2752.Reader.PlaceLayers.layerLeaves 0 3 0) ∧
  TopReplay.CoeffAt x.sk r x.h ∧
  TopReplay.Scheduled r h x.h ∧
  (∀ q, DirectGate.Direct q → x.h q = h q)

noncomputable def offerCarry
    (t : Member F T a D R) (p : P) : Fin (2^64) :=
  if h : ∃ x : Paid, EligiblePaid t.val.2.1.1 (ordinaryHash t) p x then
    ⟨(Payment.result h.choose .ht0).2.2, carry_lt_two_pow_64 h.choose⟩
  else 0
```
Construct `f : OwnerInputs (Member F T a D R)` **before** `orderedData` with **zero active/inactive branching**:
```lean
noncomputable def offerInputs
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (f₀ : OwnerInputs (Member F T a D R)) : OwnerInputs (Member F T a D R) :=
  { (f₀.withCarry input offerCarry) with
    higher := fun t p => ∃ x : Paid, EligiblePaid t.val.2.1.1 (ordinaryHash t) p x }
```
*(Or simply `f₀.withCarry input offerCarry` if `f₀.higher` is `fun _ _ => True` or an upstream upper-availability predicate already implied by `Offered w.sk w.h p`; notice `ReachedStart d (offerInputs input f₀) hb Q t` holds directly from `ownerStartAt_spec` via the same 5-line proof as `reachedStart_iff.mpr`!)*

---

#### 8.3 Worked Proof That `offerCarry` Simultaneously Satisfies Active `ReachedCarry` AND Inactive `PaidInactiveSuccess`

**Lemma 8.2 (Carry Uniqueness on `EligiblePaid`)**.
*For any `x₁, x₂ : Paid` satisfying `EligiblePaid r h p x₁` and `EligiblePaid r h p x₂`, `(Payment.result x₁ .ht0).2.2 = (Payment.result x₂ .ht0).2.2` and `(Payment.result x₁ .ht0).2.2 < 2^64`.*

*Proof*. Identical to Lemma 6.5: `TopReplay.passRead` + `SignerHeap.topFields lx₁ lx₂ (p₁.trans p₂.symm)` equates `w₁.getMem 0x18f0 = w₂.getMem 0x18f0`. Inverting `cut₁ : RingCut x₁ d₁ w₁ u₁` (`c₀` via `low c₁ h₁`, `c₁` via `mid c₂ h₂`) extracts `(h₂.search, h₂.one)`, `(h₁.search, h₁.one)`, `(h₀.search, h₀.one)` at `.ht2, .ht1, .ht0`, and similarly for `cut₂`. Three applications of `Search.commonWon` (`Uniform2752NoncePhysicalPair.lean:66`) across `.ht2 → .ht1 → .ht0` yield `(Payment.result x₁ .ht0).2.2 = (Payment.result x₂ .ht0).2.2`, and `readTarget s = (s.getMem 0x18f0).toNat < 2^64` gives the `Fin (2^64)` bound. $\square$

**Theorem 8.3 (Active `ReachedCarry` / `ReachedStart` for `offerCarry`)**.
*For `f := offerInputs input f₀` (or `f₀.withCarry input offerCarry`), `ReachedStart d f hb Q t` holds unconditionally, hence `ReachedPaidCells` holds unconditionally.*

*Proof*. Given `s.Reached D w m z` and `al : l.At s w m q z`, `l.offer : ReturnedOffer l.x l.v l.i` unpacks (`R9aPaymentSplit2752.lean:27`) to `⟨d₀, w₀, u₀, _, _, _, lx, cut, _⟩`. Together with `TopReplay.trueLeaf`, `al.setupBuilder`, and `al.directReads` (Lemma 6.4), this gives `el : EligiblePaid t.val.2.1.1 (ordinaryHash t) l.x.p l.x`. Thus `offerCarry t l.x.p` takes `dif_pos ⟨l.x, el⟩`, Lemma 8.2 gives `(offerCarry t l.x.p).val = (Payment.result l.x .ht0).2.2`, and `ownerStartAt_spec` supplies `LocalSeek l.x.p (Payment.result l.x .ht0).2.2 (f.start t l.x.p)` and `Stores.Menu.High _ (f.start t l.x.p)`. $\square$

**Theorem 8.4 (Every Usable `Offered w.sk w.h p` Witness — Active or Inactive — Satisfies `EligiblePaid`, So `offerCarry t p` Never Defaults to `0` on `Offered`)**.
*Let `f := offerInputs input f₀`, `rs := paidOrderedRows d f hb Q`, `z : carrier rs Q sites × Half × Half`, `ok : (installedDraw rs Q sites back).usable z.1`, `p : P`, `t := indexAt rs Q sites back ⟨z.1, ok⟩`, and `w := runTrial rs Q sites back inside z`. If `offered : Offered w.sk w.h p`, then there exist `x : Paid` and `v₀ t₀ : MachineState` with `x.sk = w.sk`, `x.h = w.h`, `x.p = p`, `ReturnedOffer x v₀ t₀`, `EligiblePaid t.val.2.1.1 (ordinaryHash t) p x`, `f.higher t p`, and:*
$$(\text{offerCarry } t\; p).\text{val} = (\text{Payment.result } x\; .ht0).2.2, \qquad \text{LocalSeek } x.p\; (\text{Payment.result } x\; .ht0).2.2\; (f.\text{start } t\; p).$$

*Proof*.
1. Unpack `⟨x, v₀, t₀, hsk, hh, hp, _, ret_out⟩ := offered` (`Uniform2752NonceOffered.lean:39`) and `⟨d₀, w₀, u₀, _, _, _, lx, cut, _⟩ := ret_out` (`R9aPaymentSplit2752.lean:27`).
2. Let `B := installedDraw rs Q sites back` and `ω : {o // B.usable o} := ⟨z.1, ok⟩`. Exactly as in `orderedInactive` (`Uniform2752NonceOrderedData.lean:115–122`) and `directOptional` (`Uniform2752NonceDirectCache.lean:90–96`) — **using zero `menu.active` hypothesis**:
   - `attach : Attached (compiled rs Q t).menu (rs t).seed (ordinaryHash t) w.sk (B.gate ω z.2.1 z.2.2) := attachedExpanded (prepare (compiled rs Q)) sites (Q - 6) back ω z.2.1 z.2.2`
   - `keep : Keeps (B.gate ω z.2.1 z.2.2) D w.h := lastKeeps B ω z.2.1 z.2.2`
   - `coeff : TopReplay.CoeffAt w.sk t.val.2.1.1 w.h := installedCoeff rs Q sites back ω z.2.1 z.2.2` (`Uniform2752NonceTopStep.lean:300`)
   - `fixed : DirectGate.Fixed (compiled rs Q t).menu := directFixed (paidOrderedData d f hb Q) hb Q t`
   - `pack : (compiled rs Q t).menu.chainPacket = (UpperWalk.undo t.val.2.1.1 (ordinaryHash t) D).packet hb := rfl`.
3. Rewriting `← hsk` (`w.sk = x.sk`) and `← hh` (`w.h = x.h`):
   - `TopReplay.trueLeaf attach keep hb coeff pack` (`Uniform2752NonceTopStep.lean:248`) gives the `Top.leaves` equality;
   - `TopReplay.scheduled attach keep hb pack` (`Uniform2752NonceBuilderSchedule.lean:51`) gives `TopReplay.Scheduled t.val.2.1.1 (ordinaryHash t) x.h`;
   - `DirectGate.read attach keep hb fixed` gives `∀ q, DirectGate.Direct q → x.h q = ordinaryHash t q`.
   Combining with `hp : x.p = p` and `⟨d₀, w₀, u₀, lx, cut⟩` proves **`el_x : EligiblePaid t.val.2.1.1 (ordinaryHash t) p x`**!
4. Therefore `hex : ∃ x', EligiblePaid t.val.2.1.1 (ordinaryHash t) p x'` holds (`⟨x, el_x⟩`), which immediately proves `f.higher t p` AND forces `offerCarry t p` into its `dif_pos hex` branch! Lemma 8.2 applied to `hex.choose_spec` and `el_x` gives `(offerCarry t p).val = (Payment.result x .ht0).2.2`, and `ownerStartAt_spec input p (offerCarry t p)` rewritten by `← hp` gives `LocalSeek x.p (Payment.result x .ht0).2.2 (f.start t p)` and `Stores.Menu.High _ (f.start t p)`. $\square$

**Corollary 8.5 (Feeding `PaidInactiveSuccess` via `mixedReached` + `GoodAt.observed`)**.
At any inactive place `off : ¬ (rs t).menu.active p` with `offered : Offered w.sk w.h p`, Theorem 8.4 supplies `(x, v₀, t₀, ret_out)`, `seek : LocalSeek x.p (Payment.result x .ht0).2.2 (f.start t p)`, `high : Stores.Menu.High _ (f.start t p)`, and `upper : f.higher t p`. Then:
1. `snapshotOfReturned ret_out` (`ReaderPhysicalHit2752.lean:141`) produces `⟨r₀, real, paid⟩` with `r₀.Realized x.sk x.h` and `r₀.ForPaid x`.
2. `mixedReached paid real seek high (Ordered.focusedVector (physicalZeros x.sk x.h x.p) x.h).symm (fun _ pub => Ordered.focusedSame _ _ (.inl pub))` (`Uniform2752NonceMixedReached.lean:58`) already yields `⟨j, n, right_good, first_hit, cov, same_present, _⟩` at `b := f.start t p` under `Ordered.focused x.p (physicalZeros x.sk x.h x.p) x.h`.
3. Lifting `right_good : good ...` in `AcrossBudget` (`Uniform2752NonceAcrossBudget.lean:16`) to `path_goodAt : GoodAt x.p (Ordered.focused x.p (physicalZeros x.sk x.h x.p) x.h) (Hot (d := height x.p) i₀) (f.start t p) j n` (the tracked-read upgrade of `NonceMixedTrace2752.md` / Census `5.4.3.3.7.1–2`, using `Uniform2752NonceMixedTrace.lean`, `Uniform2752NonceMixedPackets.lean`, and `Uniform2752NonceAcrossOffer.lean`) feeds **`GoodAt.observed`** (`Uniform2752NonceMixedObserved.lean:19`):
   ```lean
   GoodAt.observed path_goodAt real ret size first_hit upper cov same_present :
     Ordered.observed p (Count.physicalZeros w.sk w.h p) w.h (f.start t p) (f.higher t p) =
       some (Ordered.endpoint p (f.start t p) j)
   ```
   which closes `PaidInactiveSuccess`! *(Note for `opus-g1`: On `4bd0292a0b`, `paidOrderedDraw` keeps `installed : PaidInactiveSuccess d f ...` as a separate parameter precisely because threading `GoodAt` through `AcrossBudget` is Census `5.4.3.3.7`; using **`offerCarry` (`EligiblePaid`)** instead of `Receipt`-only `memberCarry` guarantees that `f` is **non-circularly defined** before `orderedData` AND makes `PaidInactiveSuccess` **true and provable** when `5.4.3.3.7` is plugged in, whereas `Receipt`-only `memberCarry` would have made `PaidInactiveSuccess` false at ring-less `Offered` places!)*

---

### 9. Executable Falsification & Verification Report (`tools/falsify_reached_paid_cells.py`)

Command:
```sh
python3 -B tools/falsify_reached_paid_cells.py
```
Result: **`6/6` suites passed in `< 0.35 s` (`measured`)**:

| Suite | What Was Tested | Coverage / Count (`measured`) | Outcome |
|---|---|---|---|
| **`F1_git_lean_audit`** | Single batched `git show` against `4bd0292a0b` (`astra-w23-issued-roots`) and `w21-measure`; verifies all `24` `Uniform2752NonceOwner*.lean` modules (`1,865` LoC), `6` across/replay modules (`672` LoC), and `30` exact Lean theorem/structure anchors | `36` files, `30` Lean anchors | **PASS** |
| **`F2_ticket_paths_and_paid_cells`** | Explicit non-physical `Shared`-only counterexample + all `4` owner profiles $K \in \text{Fin } 4$ ($D_p \in \{3, 4, 5\}$, `176` owner rows) under **both** `TreeEq` and distinct-heap-address + shuffled-cache `R_val`, verifying `related_observed` and all `5` `PaidCells` fields | `4` profiles, `176` owner rows × `2` layouts + counterexample | **PASS** |
| **`F3_noncircular_member_carry`** | Menu-independent carry computation before `orderedData` across `4` distinct trials per scenario (distinct fitted keys, distinct messages, divergent tag-`3` oracle answers) across `.ht2 → .ht1 → .ht0` | `32` scenarios, `128` multi-key/message trials | **PASS** |
| **`F4_four_model_result_across`** | Full 4-model `(xb, xt, yc, yv)` simulator across `.ht2 → .ht1 → .ht0` in both Mode 1 (same-key off-tag-3 Option A) and Mode 2 (distinct-key `qs ≠ us` Option B), with column-9 mismatch `I.triple(0, 9) ≠ J.triple(0, 9)` | `48` three-layer chains (`144` 4-model layer runs) | **PASS** |
| **`F5_ablations`** | `8` non-tautological ablations (`nodeHigh < 2`, `0x144c` turn bit, physical `TreeEq`, tag-`2` PRF on `us`, tag-`0/4` upper on `rs`, `0x18f0` top target, left `hit`, joint vs separate `Won.shared`) | `8/8` ablations | **PASS** |
| **`F6_paid_inactive_success_offer_carry`** | Tests `16` places spanning active `Receipt` places, inactive `Offered` places with duplicate menu labels (`¬ Nodup`), ring-less `Offered` places (`ReturnedOffer` holds, **no `Receipt`**), and unreached places: **(1)** falsifies `carry = 0` (`12` failures), **(2)** catches `Receipt`-only `memberCarry` failing `PaidInactiveSuccess` on all `4` ring-less `Offered` places, and **(3)** verifies `Paid`/`RingCut`-based **`offerCarry`** (`EligiblePaid`) passes **both** `ReachedCarry` and `PaidInactiveSuccess` with zero circularity | `16` places (`4` active, `6` inactive `Offered`, `4` ring-less caught) | **PASS** |
