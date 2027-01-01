# Zero-bignum, stage-memoized, prefix-record verifier for `Alias29Check` (`C3`) at 2,752 bytes

Base revision: `origin/main` at `9a38d48909dbdc541d6ea124a7cae6cdebba8eae`, cross-checked against `finalassembly_closure_01f2b8d812.txt` (54 MB base closure) and the 126 MB 22-input union.

## 1. Closure side, budget identity (`C3`), and root-cause diagnosis of `Check28B`

### 1.1 Closure side and non-overlapping relationship to `TimeBudget2752` (`C3`) and `CheckSparse2752`

All **`220` `Alias29Check*` modules (`880,082 B` measured on `origin/main`)** sit **100% inside the 54 MB base closure (`01f2b8d812`)**, and therefore inside the 126 MB 22-input union: `Alias29Bundle01to04 .. Alias29Bundle27to28` import `Alias29Check{01..28}{H,I}` (`LiteralProof k (q - 1)` for all three widths, required on all 28 `k = 2` [$u = 64$] cells and the 23 non-`chosen` $u \in \{16, 32\}$ `ScalarCell`s). No external module in `01f2b8d812` references any intermediate `q*LLLLL` subtree theorem of the **`110` `*B..F.lean` stage files (`638,415 B` measured, `5,656` `q*` subtree theorems measured)**.

* **Budget accounting rule (zero double-counting):** This design **is** cut **`C3`** in [`TimeBudget2752.md`](TimeBudget2752.md) (not additive to `C3`), and is a zero-bignum **alternative** to [`CheckSparse2752.md`](CheckSparse2752.md) (`astra-w17-t10`), never summed with `CheckSparse2752`.
* **Measured timing and memory anchors:**
  1. On the macOS build queue, `83/110` `*B..F` modules measured **`10,496.72` clipped CPU s** ([`WritingPlan2752.md`](WritingPlan2752.md) `T10`).
  2. On the 24 GiB Linux VM, full parallel `lake build` of `Alias29Check28B` previously hit **`23.34 GiB` peak RSS** ([`LinuxMemory2752.md`](LinuxMemory2752.md)).
  3. In a fresh Linux VM replay probe, **`Alias29Check28B` took `290 s` async build CPU vs. `2,076 s` single-threaded sequential kernel replay at `4.1 GiB` peak RSS (`7.16×` replay-to-async-CPU ratio, measured)**. Because `comparator` replays every theorem sequentially on **1 pinned CPU**, `Check28B` alone consumes `5.8%` of the entire `36,000 s` venue budget if left unreduced.

### 1.2 Four kernel bottlenecks in `broad` / `uncached` / `fastStep`

Direct inspection of [`Alias29IntegerAdjusted.lean`](../../src/Alias29IntegerAdjusted.lean), [`Alias29IntegerStep.lean`](../../src/Alias29IntegerStep.lean), [`Alias29IntegerBase.lean`](../../src/Alias29IntegerBase.lean), [`Alias29Host.lean`](../../src/Alias29Host.lean), and [`Alias29Check28A.lean`](../../src/Alias29Check28A.lean)–[`Alias29Check28G.lean`](../../src/Alias29Check28G.lean)—modeled across all 22 loads $q \in \{7..28\}$ by `Alias29CheckFast2752.py` (all loop-model operation counts below are **estimated**)—identifies four compounding inefficiencies:

1. **`35,051,278` estimated exponentiations of up-to-`584,641`-bit (`73 KB`) bignums (`1,061,694` in `Check28B` alone):**
   * `R = 2^720`, so `pair p = 1 + p * (2^720 + 2^20880)` is a `20,881`-bit integer and `(pair 1)^(q - k)` at $q = 28, k = 0$ is a **`584,641`-bit (`73 KB`) GMP integer**.
   * Both `broad` (`Alias29IntegerStep.lean:23`, checked in every `w_1..w_{10}` theorem) and `rare` (`Alias29IntegerAdjusted.lean:19`) write `coef (pair 1^(q - k)) a c` **inside** the inner `(c, a)` double loop instead of using its closed-form trinomial value $\binom{q-k}{a+c}\binom{a+c}{a}$, **and** `fastStep` calls `rare u q j k U` on every leaf (`225,732` estimated calls across $q = 7..28$ instead of `2,360` distinct `(q, d, k)` entries).
   * Simultaneously, `poly n y z ty tz p D` (`Alias29IntegerStep.lean:14-16`) builds a `584,640`-bit 2D polynomial up to degree 28 in $R^{29}$, even though `fastStep` (`Alias29IntegerAdjusted.lean:26-31`) **only ever reads $a + c \le 6$** (28 coefficients out of 841). Replacing `^` by shift-and-add `roll` (`CheckSparse2752.md`) still constructs `584,641`-bit bignums `1,061,694` times in `Check28B`.
2. **`307,038` estimated unmemoized 66-lane `terminal` evaluations inside `Alias29Check28B` (`6,459,448` across `Check07B..28B`):**
   * In `Alias29Host.lean:92` (`if j < 10 then`), `Suggest.eval` emits no lookup `Tree` for `a0 = stopAt q` at stage $d = 0$ ($j = 10$, every `*B.lean` file). Thus in `Alias29Check28B`, `a1 = uncached 16 28 0 v0 a0` calls unmemoized `stopAt 28` (`terminal 16 28`: two length-28 `List.replicate` folds and 66 250-bit `ceil` divisions producing a `31,680`-bit word) an estimated **`307,038` times**, even though only **`506` distinct `(k', l', z', tz')` terminal inputs** occur at $q = 28, d = 0$ (`606.8×` redundant).
3. **`6,459,890` estimated repeated `known.read` 5,760-bit `row` unpacks:**
   * Non-scalar `edge` calls unpack `row b s 0 k a c i`, `row b s 2 k a c i`, `mass`, and `excess` from `Alias29CachedRows.known` (`6,459,890` estimated calls), whereas across all 220 `(q, d)` stages there are only **`54,670` distinct non-scalar `(k, a, c, i)` stage items** (`118.2×` redundant).
4. **`(z, tz)`-independent `groupDebt` re-evaluated across all `(z, tz)` (`19,197,489` $\to$ `3,803,317` estimated `edge` calls):**
   * Inside `groupDebt j b s k a c x y tx ty q p D U F` (`Alias29IntegerAdjusted.lean:6-13`), the caller's `(z, tz)` **never occurs** (`rem = min y (q - t - x)`, `tz_in = min ty rem`); `(z, tz)` affects only the incoming scalar multiplier $m = \lceil p S / (D^{a+c}\,\mathrm{divisor}) \rceil$. Recomputing `groupDebt` for every `(z, tz)` executes an estimated `6,459,890` 31,680-bit `lane` multiplications instead of **`1,407,770`** (`4.59×` reduction across $q = 7..28$).

---

## 2. Four-part drop-in verifier (`Alias29CheckFast.lean`, zero `eval%`, zero changes to `suggestTables`)

All `suggestTables` host trees `data` and all public declarations (`v0..v10`, `c1..c10`, `V0..V10`, `C1..C10`, `result`, `W32.result`, `W64.result`) remain unchanged; only the kernel checker predicates and transport theorems are replaced.

### 2.1 Kernel-strict `SBank` memoization without `eval%`

```lean
inductive SBank (α : Type)
  | leaf (v : α)
  | bit (l r : SBank α)

def SBank.get {α : Type} [Inhabited α] : SBank α → Nat → α
  | .leaf v, _ => v
  | .bit l r, idx => if idx % 2 == 0 then l.get (idx / 2) else r.get (idx / 2)

def strictNatLeaf (x : Nat) : SBank Nat :=
  FastRows.canon x SBank.leaf

def strictNatBit (l r : SBank Nat) : SBank Nat :=
  match l with
  | .leaf xl =>
      match r with
      | .leaf xr => FastRows.canon xl fun xl' => FastRows.canon xr fun xr' => .bit (.leaf xl') (.leaf xr')
      | .bit rl rr => FastRows.canon xl fun xl' => .bit (.leaf xl') (.bit rl rr)
  | .bit ll lr =>
      match r with
      | .leaf xr => FastRows.canon xr fun xr' => .bit (.bit ll lr) (.leaf xr')
      | .bit rl rr => .bit (.bit ll lr) (.bit rl rr)

def buildStrictNat (f : Nat → Nat) : Nat → Nat → Nat → SBank Nat
  | 0, base, _ => strictNatLeaf (f base)
  | d + 1, base, stride =>
      strictNatBit (buildStrictNat f d base (2 * stride))
                   (buildStrictNat f d (base + stride) (2 * stride))

def withStrictNat {β : Type} (b : SBank Nat) (k : SBank Nat → β) : β :=
  match b with
  | .leaf x => FastRows.canon x fun x' => k (.leaf x')
  | .bit l r => k (.bit l r)
```

When `withStrictNat (buildStrictNat f D 0 1) k` reduces in Lean 4's C++ kernel WHNF reducer, `strictNatBit` pattern-matches on both `l` and `r` down to `strictNatLeaf`, where `FastRows.canon` reduces each `f idx` **once** to a GMP `LitVal::Nat` literal. Thus `k` receives a literal constructor tree with zero unevaluated thunks, and `withStrictNat_get : ∀ f D k idx, idx < 2^D → withStrictNat (buildStrictNat f D 0 1) k = k (buildLazy f D 0 1) ∧ (buildStrictNat f D 0 1).get idx = f idx` follows by structural induction on `D` and `canonEq`. (The same strict pattern-matching constructor `SBank` applies to finite tuple/record leaves `StageItem` and `PrefixRec` by `canon`-forcing each `Nat` field in `strictLeaf`.)

### 2.2 Part `C3a` · Trinomial `choose` for `broad` (`w_d` / `B_d`) and `rare`, plus 7-scalar univariate `poly`

1. **Exact trinomial replacement for `broad` (`w_1..w_{10}`, `B_1..B_{11}`) and `rare` ($N = q - k \le 28$):**
   Since $R = 2^{720}$ and $\mathrm{pair}\;1 = 1 + R + R^{29}$, for all $N \le 28$ and $a + c \le N$, every trinomial coefficient satisfies $\binom{N}{a+c}\binom{a+c}{a} \le 3^{28} < 2^{45} < R$ and $a \le N \le 28 < 29$, so $(a, c) \mapsto a + 29 c$ has zero carry and zero $X^{29} = Y$ wrap-around:

   ```lean
   def trinom (N a c : Nat) : Nat :=
     if N ≤ 28 ∧ a + c ≤ N then choose N (a + c) * choose (a + c) a
     else coef (pair 1 ^ N) a c

   theorem trinom_eq (N a c : Nat) (hac : a + c ≤ N) :
       trinom N a c = coef (pair 1 ^ N) a c

   def broadAtFast (u q j k : Nat) (uBank : SBank Nat) : Nat :=
     let s := start u j
     let N := q - k
     summ (fun c => summ (fun a =>
       if blocked s a c then 0 else
       ceil (trinom N a c * plainTail (shape j) s k a c uBank.get) (2048 ^ (a + c)))
         (if s ≥ 2 then 1 else N - c + 1)) (if s = 4 then 1 else N + 1)

   def checkBroadFast (u q j : Nat) (U : Nat → Nat) (zTree : Tree) : Bool :=
     if q < 32 then
       withStrictNat (buildStrictNat U 5 0 1) fun uBank =>
         Tree.test (fun k => broadAtFast u q j k uBank) zTree
     else
       Tree.test (fun k => broad u q j k (memo U)) zTree

   theorem certifyBroadFast (u q d : Nat) (U : Nat → Nat) (zTree : Tree)
       (hU : U = uniform u q d)
       (ht : checkBroadFast u q (10 - d) U zTree = true) :
       Tree.read (fun k => broad u q (10 - d) k (memo U)) zTree = uniform u q (d + 1)
   ```

   *Proof sketch of `certifyBroadFast`:* For $q < 32$, inside `broadAtFast` every queried index satisfies $i \le k + a + c \le k + (q - k) = q < 32 = 2^5$ (when $k \le q$; if $k > q$, $N = 0, a = c = 0$, and $k$ in `zTree = fetch data _` is in `0..q`, handled generally by guarding `if k ≤ q` inside `broadAtFast`), so `uBank.get i = U i = memo U i` and `trinom (q - k) a c = coef (pair 1 ^ (q - k)) a c`. Thus `broadAtFast` agrees pointwise on `zTree` with `fun k => broad u q (10 - d) k (memo U)`, and `cached _ _ zTree _ (by rw [hU]; rfl)` yields `uniform u q (d + 1)`. $\square$

   Similarly, `fastRare (u q j k : Nat) (uBank : SBank Nat)` replaces `coef (pair 1^(q - k)) a c` by `trinom (q - k) a c`, and precomputing `rareBank := buildStrictNat (fastRare u q j · uBank) 4 0 1` (16 leaves covering $k \in \{0..10\}$) cuts `rare` evaluations across $q = 7..28$ from **`225,732` to `2,360` estimated (`95.6×`)**.

2. **Exact 7-scalar univariate degree-6 polynomial for `poly` (`max` scalar = `79` bits vs. `584,641` bits):**
   Write $X = R = 2^{720}$, $Y = R^{29}$, $U_{\mathrm{var}} = X + Y$, $d_1 = D / 2048$, $d_2 = D / 1024$. Then
   $$\mathrm{poly}\;n\;y\;z\;ty\;tz\;p\;D \;=\; \underbrace{(1 + d_1 Y)^{y - ty}(1 + d_2 Y)^{ty}}_{B(Y)} \cdot \underbrace{(1 + d_1 U_{\mathrm{var}})^{z - tz}(1 + d_2 U_{\mathrm{var}})^{tz}(1 + p U_{\mathrm{var}})^n}_{A(U_{\mathrm{var}})}.$$
   **Tightened no-carry and no-wrap bound:** On all valid keys (`ty ≤ y`, `tz ≤ z`, enforced by `Alias29Host.lean:15-16`, with $n + y + z \le 28$), the $X$-degree of $A(X + Y)$ is $(z - tz) + tz + n = z + n \le 28 < 29$, so **zero $X^{29} \to Y$ wrap-around can occur** (note that without `tz ≤ z`, an off-domain input with $n = 28, z = 0, tz = 1$ would reach $X^{29} = Y$). Across all widths $u \in \{16, 32, 64\}$ and blocks $b \in \{0..10\}$, $p = \mathrm{num}\;u\;b \le 32 \cdot 64 - 31 = 2,017$ and $d_2 = \mathrm{den}\;u\;b / 1024 \le 128 \cdot 63 = 8,064$, so evaluating all factors at $X = Y = 1$ bounds the sum of all 2D coefficients by $(1 + 2 \cdot 8064)^{28} = 16129^{28} < 2^{392} \ll 2^{720} = R$ (zero base-$R$ carry). Guarding with the domain test makes `fastPolyCoef` equal to `coef (poly ...)` **unconditionally**:

   ```lean
   def step7 (wt : Nat) (c : List Nat) : List Nat :=
     let c0 := c.getD 0 0; let c1 := c.getD 1 0; let c2 := c.getD 2 0
     let c3 := c.getD 3 0; let c4 := c.getD 4 0; let c5 := c.getD 5 0; let c6 := c.getD 6 0
     [c0, c1 + wt * c0, c2 + wt * c1, c3 + wt * c2, c4 + wt * c3, c5 + wt * c4, c6 + wt * c5]

   def fastPolyCoef (n y z ty tz p D a c : Nat) : Nat :=
     if ty ≤ y ∧ tz ≤ z ∧ n + y + z ≤ 28 ∧ p ≤ 2048 ∧ D ≤ 131072 * 63 ∧ a + c ≤ 6 then
       let alpha := Nat.iterate (step7 p) n
         (Nat.iterate (step7 (D / 1024)) tz (Nat.iterate (step7 (D / 2048)) (z - tz) [1,0,0,0,0,0,0]))
       let beta := Nat.iterate (step7 (D / 1024)) ty
         (Nat.iterate (step7 (D / 2048)) (y - ty) [1,0,0,0,0,0,0])
       summ (fun r => beta.getD r 0 * alpha.getD (a + c - r) 0 * choose (a + c - r) a) (c + 1)
     else coef (poly n y z ty tz p D) a c

   theorem fastPolyCoef_eq (n y z ty tz p D a c : Nat) :
       fastPolyCoef n y z ty tz p D a c = coef (poly n y z ty tz p D) a c
   ```

   Together, `checkBroadFast`, `rareBank`, and `fastPolyCoef` cut `584,641`-bit power calls across `broad` + `rare` + `poly` from **`35,051,278` to `0` estimated** (`1,061,694` to `0` in `Check28B`).

### 2.3 Part `C3b` · Stage-0 (`d = 0`, `*B.lean`) `stopAt q` `SBank` memoization (`606.8×` estimated cut on `Check28B`)

At $d = 0$ ($j = 10$), `F = memo (stopAt q)`, where `stopAt q` unpacks `(k', x', y', z', _, _, tz')` and calls `terminal 16 q k' (q - k' - x' - y' - z') z' tz'`. Because $l' = q - k' - (x' + y') - z'$ depends on `(x', y')` only through $s_{xy} = x' + y'$, and inside non-tail groups $k' + s_{xy} + z' \le 10$ with $tz' \in \{0, 1\}$, indexing `(k', s_{xy}, z', tz')` in a depth-9 `buildStrictNat` (`512` leaves, built once when `d = 0`) reduces stage-0 `terminal` evaluations across `Check07B..28B` from **`6,459,448` to `10,488` estimated (`615.9×`)**, and inside `Alias29Check28B` from **`307,038` to `506` estimated (`606.8×`)**.

### 2.4 Part `C3c` · Explicit `checkStageFast`, `certifyFast`, and `runWithFast`

1. **Stage-wide `StageItem` bank, lazy-`other` 7-field `PrefixRec`, and `checkStageFast`:**
   Note one crucial semantic invariant of `edge` (`Alias29IntegerStep.lean:38-55`, confirmed against `Alias29Check12` in `Alias29CheckFast2752.py`): `other := f (if j < 10 then 1 else 0)` is evaluated **only** when `¬(k + a + c ≥ 7 ∨ k = 0 ∨ i = 0)` **and** `¬(C = 0 ∨ j < 8)` (at $i = 0$, $x' = t - i$ can be $0$ while $h = 1$, which is outside `Suggest.keys` whenever $C = 0$ or scalar!). Preserving that exact guard:

   ```lean
   structure StageItem where
     isScalar : Bool
     sc : Nat
     A : Nat
     C : Nat
     G : Nat
     exc : Nat
     M : Nat
     deriving Inhabited

   structure PrefixRec where
     valid : Bool
     D : Nat
     Z : Nat
     H : Nat
     O : Nat
     L : Nat
     J : Nat
     V : Nat
     deriving Inhabited

   def maskFlat11 : Nat :=
     summ (fun i => (S - 1) * (S * S) ^ i) 11

   def buildPrefixRec (items : Nat → StageItem) (j q k x y tx ty a c : Nat)
       (F : Nat → Nat) : PrefixRec :=
     let t := k + a + c
     let rem := min y (q - t - x)
     let tz := min ty rem
     let rec loop : Nat → PrefixRec
       | 0 => ⟨true, 0, 0, 0, 0, 0, 0, 0⟩
       | i' + 1 =>
           let acc := loop i'
           let w := F (tagKey i' (t - i') x rem 0 tx tz)
           let val := w % B
           let it := items (itemIdx k a c i')
           let (di, zi, hi, li, ji) :=
             if it.isScalar then (it.sc * val, 0, 0, 0, 0)
             else
               let n := 18 - a - c
               let v := padded w
               if it.C = 0 ∨ j < 8 then
                 (it.exc * val, it.G * val, 0, lane (n + 1) (it.A * B + it.C) v, 0)
               else
                 let other := F (tagKey i' (t - i') x rem (if j < 10 then 1 else 0) tx tz)
                 (it.exc * val, (it.G - it.M) * val, it.M * (other % B),
                  lane n it.A v, lane (n + 1) it.C (padded other))
           let vi := (S - (di % S)) % S
           ⟨true, acc.D + di, acc.Z + zi, acc.H + hi, acc.O + (hi % 2),
            acc.L + li, acc.J + ji, acc.V + vi * (S * S) ^ i'⟩
     loop (t + 1)

   def evalGroupFromRec (r : PrefixRec) (m : Nat) : Triple :=
     let eCorr := (((m % S) * r.V) &&& maskFlat11) % (S * S - 1)
     ⟨(m * r.D + eCorr) / S,
      m * r.Z + (m * r.H + (m % 2) * r.O) / 2,
      m * r.L + ((m + 1) / 2) * r.J⟩

   def checkStageFast (u q d : Nat) (U F : Nat → Nat) (tTree : Tree) : Bool :=
     let uSt := firstWidth u (10 - d)
     let j := 10 - d
     if q > 28 ∨ q ≥ 32 then Tree.test (uncached u q d U F) tTree
     else
       withStrictNat (buildStrictNat U 5 0 1) fun uBank =>
       withStrictItems (buildStageItems (shape j) (start uSt j)) fun itemBank =>
       withStrictNat (buildPlainTailBank (shape j) (start uSt j) q uBank.get) fun ptBank =>
       withStrictNat (buildStrictNat (fastRareFromPT uSt q j ptBank.get) 4 0 1) fun rareBank =>
       withOptStopBank d q F fun F' =>
       withStrictPrefixBanks (buildDemandedPrefixes itemBank.get j uSt q F') fun prefBanks =>
         Tree.test (fastAtWithBanks uSt q j ptBank.get rareBank.get prefBanks F') tTree
   ```

2. **Theorem (`certifyFast`) and proof sketch:**
   ```lean
   theorem certifyFast (u q d : Nat) (U F : Nat → Nat) (tTree : Tree)
       (hU : U = uniform (firstWidth u (11 - d)) q d)
       (hF : F = phase (firstWidth u (11 - d)) q d)
       (ht : checkStageFast u q d U F tTree = true) :
       Tree.read (uncached u q d U F) tTree = phase u q (d + 1)
   ```
   *Proof sketch:* By `phaseNext u q d U F hU hF` and `cached`, it suffices to prove `fastAtWithBanks ... v = uncached u q d U F v` for every leaf key `v` tested in `tTree`. Unfolding `unfoldKey`, `withStrictNat_get` identifies `uBank.get`, `itemBank.get`, `ptBank.get`, `rareBank.get` (`trinom_eq`), and `F'` (at $d = 0$, $hF$ gives `F = stopAt q`, which depends only on `(k', x'+y', z', tz')` for $k' + x' + y' + z' \le 10$). On non-tail groups ($t + x + \mathrm{rem} < 11$, hence $t \le 10$), `fastPolyCoef_eq` supplies `p = coef v a c`, and `evalGroupFromRec (buildPrefixRec ...) m = total3 (edge ... m ...) (t + 1)` holds unconditionally for all $m \in \mathbb{N}$:
   * **`.flat`:** For each $0 \le i \le t$, $v_i = (S - d_i \bmod S) \bmod S < S = 2^{192}$, so $(m \bmod S) v_i < S^2 = R_{\mathrm{flat}}$ has **zero inter-slot carry** in base $S^2$. Masking by `maskFlat11` extracts $e_i := ((m \bmod S) v_i) \bmod S \in [0, S - 1]$, and since $\sum_{i=0}^t e_i \le 11(S - 1) < S^2 - 1$, reducing modulo $S^2 - 1$ yields $\sum_{i=0}^t e_i$. Because $m d_i + e_i \equiv m(d_i + v_i) \equiv 0 \pmod{S}$ and $0 \le e_i < S$, $S$ divides $m d_i + e_i$ **exactly** and $(m d_i + e_i)/S = \lceil m d_i / S \rceil$; summing exact quotients gives $(m \sum d_i + \sum e_i)/S = \sum \lceil m d_i / S \rceil$.
   * **`.zero`:** For each $i$, $2 \mid (m h_i + (m \bmod 2)(h_i \bmod 2))$ with $(m \bmod 2)(h_i \bmod 2) \in \{0, 1\}$, so $(m h_i + (m \bmod 2)(h_i \bmod 2))/2 = \lceil m h_i / 2 \rceil$; summing exact quotients gives $(m H + (m \bmod 2) O)/2$.
   * **`.many`:** `ceil m 2 = (m + 1) / 2` factors directly out of $\sum_{i=0}^t J_i$ by `Nat.left_distrib`. $\square$

3. **Equivalence theorem for `runWithFast` (`*G.lean`, covering `u ∈ {16, 32, 64}`):**
   In `Alias29Check{07..28}G.lean` (`W16`, `W32`, `W64`), `f11 = uncached u q 10 g10 f10` and `g11 = fun k => broad u q 0 k (memo g10)` evaluate unmemoized `g10` and `f10` across $k \in \{0..q\}$ (`Alias29Check28G.lean:18-60`). Wrapping the $j = 1$ vectors (`v10, c10` for `u = 16`, or `g10, f10` for `u \in \{32, 64\}`) once in strict `SBank`s before evaluating `j = 0` (`k \in \{0..min 10 q\}` for `f11` and `k \in \{11..q\}` for `g11`):

   ```lean
   def finishTwoStagesFast (u q r : Nat) (U9 F9 : Nat → Nat) : Nat :=
     if q > 28 then
       let f10 := uncached u q 9 U9 F9
       let g10 := fun k => broad u q 1 k (memo U9)
       runWith u q r (fun k => broad u q 0 k (memo g10)) (uncached u q 10 g10 f10)
     else
       withStrictNat (buildStrictNat (fun k => broadFastOne u q 1 k U9) 5 0 1) fun g10Bank =>
       withStrictNat (buildF10BankFast u q U9 F9) fun f10Bank =>
         summ (fun k =>
           let val := if k ≥ 11 then merge (broadAtFast u q 0 k g10Bank)
                      else fastStepJ0 u q k g10Bank.get f10Bank.get
           choose q k * (u - 1) ^ (q - k) * ((val >>> (W * r)) % B)) (q + 1)

   theorem finishTwoStagesFast_eq (u q r : Nat) (U9 F9 : Nat → Nat)
       (hU : U9 = uniform u q 9) (hF : F9 = phase u q 9) :
       finishTwoStagesFast u q r U9 F9 = finishAt u q r
   ```
   *(Verified bit-for-bit across all 6 certified `finishAt` theorems of `src/Alias29Check12G.lean` — `u ∈ {16, 32, 64}`, `r ∈ {0, 16}` — by `Alias29CheckFast2752.py`!)*

4. **Collapsing the `5,656` `q*LLLLL` subtree theorems in `Alias29Check07..28{B..F}.lean`:**
   Replacing 16–32 `q*LLLLL` subtree theorems + `Tree.join` pyramids per stage by **one** `certifyFast` theorem (or two `t1.left` / `t1.right` half-tree theorems at $d = 0$ if desired) cuts **`480,000–544,000 B` estimated** from the **measured `638,415 B`** of the 110 `*B..F.lean` files.

---

## 3. Non-overlapping savings ledger (cut `C3`, on `01f2b8d812` & the 126 MB 22-input union)

All operation counts, post-cut RSS figures, post-cut source sizes, and wall-time savings are **estimated** (from the Python loop model and measured baselines); only pre-cut file counts/bytes on `origin/main` and existing macOS/Linux VM logs are **measured**.

| Metric | Pre-cut (`origin/main` / `01f2b8d812`) | Post-cut (`Alias29CheckFast` = `C3`) | Delta / Saving (range) | Evidence status (measured vs. estimated) |
|---|---:|---:|---:|---|
| `584,641`-bit (`73 KB`) bignum powers (`q = 7..28`) | `35,051,278` *(est.; `1,061,694` in `Check28B`)* | **`0`** (`≤ 79`-bit scalars) | **$-100\%$** | **Estimated** by Python loop model (`Alias29CheckFast2752.py`) |
| Stage-0 `terminal` 66-lane calls (`*B.lean`) | `6,459,448` *(est.; `307,038` in `Check28B`)* | **`10,488`** *(est.; `506` in `Check28B`)* | **$615.9\times$ reduction** | **Estimated** by Python loop model |
| Non-scalar `known.read` 5,760-bit row unpacks | `6,459,890` *(est.)* | **`54,670`** *(est.)* | **$118.2\times$ reduction** | **Estimated** by Python loop model |
| 31,680-bit `lane` multiplies (`groupDebt`) | `6,459,890` *(est.)* | **`1,407,770`** *(est.)* | **$4.59\times$ reduction** | **Estimated** by Python loop model |
| Total `edge` evaluations (`q = 7..28`) | `19,197,489` *(est.)* | **`3,803,317`** *(est.)* | **$5.05\times$ reduction** | **Estimated** by Python loop model |
| `Alias29Check28B` Linux peak RSS | **`23.34 GiB` measured** (full build); **`4.1 GiB` measured** (1-CPU replay) | **`1.5–3.2 GiB`** *(est.)* | Clears 24 GiB gate in both build & replay | **Measured** pre-cut VM logs; **estimated** post-cut RSS |
| 1-CPU serial comparator replay $R$ | `10,000–13,000 wall s` *(est. at $1\times$ macOS CPU; up to `25,000–45,000 s` under `Check28B` `2,076 s` / `7.16×` replay sensitivity!)* | **`600–1,800 wall s`** *(est.)* | **`8,600–11,800 wall s` saved** *(booked at `7,000–11,000 s` in `TimeBudget2752` `C3`; up to `23,000–42,000 s` if `7.16×` holds family-wide)* | **Estimated** from **measured** `10,496.72 s` (`83/110` files) and **measured** `2,076 s` `Check28B` VM replay |
| 2-CPU build + export (`KTC` active) | `600–1,000 wall s` *(est.)* | **`150–350 wall s`** *(est.)* | **`450–650 wall s` saved** *(est.)* | **Estimated** (`5,656 → ~220` `decide +kernel` declarations) |
| **Raw `.lean` source size (`01f2b8d812` & 126 MB union)** | **`880,082 B` measured** (`220` files; `638,415 B` in `110` `*B..F` files) | **`336,000–400,000 B`** *(est.)* | **$-480,000\text{ to }-544,000\text{ B}$** *(est.)* | **Measured** pre-cut `src/` bytes; **estimated** post-cut size; **`0 μG`** |

---

## 4. Reproducible source-driven Python verification (`Alias29CheckFast2752.py`)

Run `python3 -I -B docs/reduction/scripts/Alias29CheckFast2752.py` from the repository root. Every algebraic identity is now verified directly against **real Lean objects parsed from `src/`**:

1. Parses all **`978` certified `Cache.entry` literals** of `Alias29.FastRows.known` from [`src/Alias29CachedRows.lean`](../../src/Alias29CachedRows.lean), the `cellNum` table from [`src/Alias29IntegerBase.lean`](../../src/Alias29IntegerBase.lean), and all **`6` certified `finishAt` theorem constants** (`u ∈ {16, 32, 64}`, `r ∈ {0, 16}`) from [`src/Alias29Check12G.lean`](../../src/Alias29Check12G.lean).
2. Executes a complete end-to-end multi-stage rollout at $q = 12$ across all stages $d = 0..10$ ($j = 10..0$) and all three widths $u \in \{16, 32, 64\}$, comparing our 7-field `(D, Z, H, O, L, J, V)` prefix-record reconstruction + `StageItem` bank bit-for-bit against the exact Lean `edge` / `groupDebt` definitions across **all `161,733` real non-tail `groupDebt` evaluations** (`real_groupdebt_checks=161733`), and asserting exact equality on **all `6` certified `finishAt` integers** in `src/Alias29Check12G.lean` (`certified_finish12_checks=6`), plus trinomial `choose` and 7-scalar degree-6 `poly` checks against `584,641`-bit bignums.
3. Simulates all `Suggest.keys` loops across $q = 7..28$ ($d = 0..9$) to emit the 5-line deterministic ledger registered in `docs/reduction/replay.toml` (LF SHA-256 `17529dcae9539c1d5c7f775f3740966f103edfa83210dfdbfbbf65f94180dcbc`):

```text
closure_inventory: total_files=220 total_bytes=880082 bf_files=110 bf_bytes=638415 subtree_q_theorems=5656
real_src_verification: cached_rows_parsed=978 real_groupdebt_checks=161733 certified_finish12_checks=6
c3a_zero_bignum_poly_and_rare: pow584k_calls=35051278->0 check28b_pow584k=1061694->0 max_deg6_scalar_bits=79 rare_calls=225732->2360
c3b_stage0_terminal_memo: stage0_terminal_calls=6459448->10488 check28b_terminal_calls=307038->506
c3c_prefix_records_and_items: edges=19197489->3803317 nonscalar_edges=6459890->1407770 stage_item_unpacks=6459890->54670
```
