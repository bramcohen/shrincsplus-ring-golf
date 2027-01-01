# Zero-bignum, stage-memoized, prefix-record verifier for `Alias29Check` at 2,752 bytes

Base revision: `origin/main` at `76a15a51ef57e33c15fb18809ea91304862c78ae`, cross-checked against `finalassembly_closure_01f2b8d812.txt` (54 MB base closure) and the 126 MB 22-input union.

## 1. Closure side, root-cause diagnosis of `Check28B` (23.34 GiB RSS), and comparison with `CheckSparse2752`

### 1.1 Closure side in the 126 MB 22-input union

All **`220` `Alias29Check*` modules (`880,082 B` measured)** are **100% live inside the 54 MB base closure (`01f2b8d812`)** (and therefore inside the 126 MB 22-input union): `Alias29Bundle01to04 .. Alias29Bundle27to28` import `Alias29Check{01..28}{H,I}` (`LiteralProof k (q - 1)` for all three widths, required in particular on all 28 `k = 2` [$u = 64$] cells and the 23 non-`chosen` $u \in \{16, 32\}$ `ScalarCell`s). No external module in `01f2b8d812` references any intermediate `q*LLLLL` subtree theorem of the **`110` `*B..F.lean` stage files (`638,415 B`, `5,656` subtree theorems)**.

On the macOS queue, `83/110` `*B..F` modules measured **`10,496.72` clipped CPU s** (`WritingPlan2752.md` `T10`; full 220-module family **`12,000–15,000 CPU s`**, **`10,000–13,000 wall s` of 1-CPU serial comparator replay $R$**), and `Alias29Check28B` hit **`23.34 GiB` peak RSS** on the 24 GiB Linux VM (`LinuxMemory2752.md`).

### 1.2 Four kernel bottlenecks explaining `Check28B` (23.34 GiB RSS) and the `10,000–13,000 s` replay cost

Direct inspection of `Alias29IntegerAdjusted.lean`, `Alias29IntegerStep.lean`, `Alias29IntegerBase.lean`, and `Alias29Check28A..G.lean`—quantified across all 22 loads $q \in \{7..28\}$ by `Alias29CheckFast2752.py`—reveals four compounding kernel inefficiencies in `uncached` / `fastStep` / `broad`:

1. **`35,051,278` exponentiations of up-to-`584,641`-bit (`73 KB`) bignums (`1,061,694` in `Check28B` alone!):**
   * `R = 2^720`, so `pair p = 1 + p * (2^720 + 2^20880)` is a `20,881`-bit integer and `(pair 1)^(q - k)` at $q = 28, k = 0$ is a **`584,641`-bit (`73 KB`) GMP integer**.
   * Both `broad` (`Alias29IntegerStep.lean:23`) and `rare` (`Alias29IntegerAdjusted.lean:19`) write `coef (pair 1^(q - k)) a c` **inside** the inner `(c, a)` double loop instead of hoisting it or using its closed-form trinomial value $\binom{q-k}{a+c}\binom{a+c}{a}$, **and** `fastStep` calls `rare u q j k U` on **every leaf** (`225,732` calls across $q = 7..28$ instead of `2,360` distinct `(q, d, k)` entries!).
   * Simultaneously, `poly n y z ty tz p D` builds a `584,640`-bit 2D polynomial up to degree 28 in $R^{29}$, even though `fastStep` (`Alias29IntegerAdjusted.lean:26-31`) **only ever reads $a + c \le 6$** (28 coefficients out of 841!). Note that `CheckSparse2752.md` (`astra-w17-t10`, `525–1,312 s` estimated saving) replaces `^` with shift-and-add `roll`, which **still constructs `584,641`-bit (`73 KB`) bignums `1,061,694` times inside `Check28B`** (`~77 GB` of cumulative GMP allocations in one kernel environment!).
2. **`307,038` unmemoized 66-lane `terminal` evaluations inside `Alias29Check28B` (`6,459,448` across `Check07B..28B`):**
   * In `Alias29Host.lean:85` (`if j < 10`), `suggestTables` emits no lookup `Tree` for `a0 = stopAt q` at stage $d = 0$ ($j = 10$, every `*B.lean` file). Thus in `Alias29Check28B`, `a1 = uncached 16 28 0 v0 a0` calls unmemoized `stopAt 28` (`terminal 16 28`, executing two length-28 `List.replicate` folds and 66 250-bit `ceil` divisions to build a `31,680`-bit word) **`307,038` times**, even though only **`506` distinct `(k', l', z', tz')` terminal inputs** exist at $q = 28, d = 0$ (`606.8×` redundant)!
3. **`6,459,890` repeated `known.read` 5,760-bit `row` unpacks:**
   * Non-scalar `edge` calls unpack `row b s 0 k a c i`, `row b s 2 k a c i`, `mass`, and `excess` from `Alias29CachedRows.known` (`24` 136-bit extracts + `24` 480-bit shifts) **`6,459,890` times**, whereas across all 220 `(q, d)` stages there are only **`54,670` distinct non-scalar `(k, a, c, i)` stage items** (`118.2×` redundant).
4. **`(z, tz)`-independent `groupDebt` re-evaluated across all `(z, tz)` (`19.20M` $\to$ `3.80M` edges):**
   * Inside `groupDebt j b s k a c x y tx ty q p D U F` (`Alias29IntegerAdjusted.lean:5-12`), the caller's `(z, tz)` **never occurs** (`rem = min y (q - t - x)`, `tz' = min ty rem`); `(z, tz)` affects only the incoming scalar multiplier $m = \lceil p S / (D^{a+c}\,\mathrm{divisor}) \rceil$. Recomputing `groupDebt` for every `(z, tz)` executes `6,459,890` 31,680-bit `lane` multiplications instead of **`1,407,770`** (`4.59×` redundant across all $q = 7..28$, and `~7–8×` at $q = 28$).

---

## 2. Four-part drop-in verifier (`Alias29CheckFast.lean`, zero `eval%`, zero changes to `suggestTables`)

Following the transport pattern of `CheckSparse.certify`, we keep **all** `suggestTables` host trees and **all** public declarations (`V1..V10`, `C1..C10`, `result`, `W32.result`, `W64.result`, `load01..load28`, `sizeAll`) **100% unchanged**, and prove one extensional equivalence:

```lean
theorem certifyFast (u q d : Nat) (U F : Nat → Nat) (t : Tree)
    (h : checkStageFast u q d U F t = true) :
    t.test (uncached u q d U F) = true
```

### 2.1 Zero-`eval%` strict kernel trie sharing (`withStrictBank`)

To memoize stage tables inside a single `decide +kernel` call **without** `eval%` AST bloat in `.olean` or `lean4export` and **without** WHNF `let`-zeta re-evaluation, force every leaf to a canonical GMP `Nat` literal bottom-up via `FastRows.canon`:

```lean
inductive SBank (α : Type) where
  | leaf : α → SBank α
  | bit : SBank α → SBank α → SBank α

def SBank.get {α : Type} (dflt : α) : SBank α → Nat → α
  | .leaf x, _ => x
  | .bit l r, n => if n % 2 = 0 then l.get dflt (n / 2) else r.get dflt (n / 2)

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

**Why this works in Lean 4's kernel WHNF reducer:** When `withStrictNat (buildStrictNat f D 0 1) k` reduces, the outer `match` forces `whnf(buildStrictNat f D 0 1)`. At depth $d + 1$, `strictNatBit` pattern-matches on **both** `l` and `r`, recursively forcing `whnf` all the way down to `strictNatLeaf (f idx)`, where `FastRows.canon` reduces `f idx` **once** to a kernel GMP `Nat` literal. Thus `k` receives a **100% literal constructor tree with zero unevaluated thunks**, and every subsequent `SBank.get` across thousands of tree leaves executes in $D$ pointer hops with zero re-evaluation, while `withStrictNat_get` is proved in 15 lines using `canon_apply`!

### 2.2 Part `C3a` · Trinomial `choose` for `broad`/`rare` and 7-scalar univariate `poly` (`35.05M` `584k`-bit powers $\to 0$)

1. **Exact trinomial coefficient for `broad` and `rare` ($N = q - k \le 28$):**
   Since $R = 2^{720}$ and $\mathrm{pair}\;1 = 1 + R + R^{29}$, for all $N \le 28$ every trinomial coefficient $\binom{N}{a+c}\binom{a+c}{a} \le 3^{28} < 2^{45} < R$ and every active index has $a \le N < 29$, so $(a, c) \mapsto a + 29 c$ has zero carry and zero aliasing:

   ```lean
   theorem coef_pair_one_pow {N a c : Nat} (hN : N ≤ 28) (ha : a ≤ N) :
       coef (pair 1 ^ N) a c = choose N (a + c) * choose (a + c) a
   ```

   *Proof sketch:* Induction on $N \le 28$ using `(1 + R + R^29)^(N+1) = (1 + R + R^29)^N * (1 + R + R^29)`, `Alias29.Radix` slot extraction on base $R = 2^{720}$, and Pascal's identity $\binom{N}{s}\binom{s}{a} + \binom{N}{s-1}\binom{s-1}{a-1} + \binom{N}{s-1}\binom{s-1}{a} = \binom{N+1}{s}\binom{s}{a}$. $\square$

   Furthermore, `rareBank` (`buildStrictNat (fun k => fastRare u q j k U) 4 0 1`, 16 leaves covering $k \in \{0..10\}$) reduces `rare` evaluations across $q = 7..28$ from **`225,732` to `2,360` (`95.6×`)**.

2. **Exact 7-scalar univariate degree-6 polynomial for `poly` (`max` scalar = `72` bits vs `584,641` bits):**
   Write $X = R$, $Y = R^{29}$, $U_{\mathrm{var}} = X + Y$, $d_1 = D / 2048$, $d_2 = D / 1024$. Then
   $$\mathrm{poly}\;n\;y\;z\;ty\;tz\;p\;D \;=\; \underbrace{(1 + d_1 Y)^{y - ty}(1 + d_2 Y)^{ty}}_{B(Y)} \cdot \underbrace{(1 + d_1 U_{\mathrm{var}})^{z - tz}(1 + d_2 U_{\mathrm{var}})^{tz}(1 + p U_{\mathrm{var}})^n}_{A(U_{\mathrm{var}})}.$$
   For $n + y + z \le 28$ and all block parameters $(p, D)$ ($p \le 993$, $D/1024 \le 4032$), the sum of all coefficients of $\mathrm{poly}$ is at most $(1 + 4032)^{28} < 2^{336} \ll 2^{720} = R$, so **zero carry occurs in base $R$ across the entire 2D expansion** (even when $ty > y$ or $tz > z$, where natural subtraction gives $0$ identically on both sides!). Truncating the two 1D polynomials modulo $U_{\mathrm{var}}^7$ and $Y^7$ via 7-tuple lists $\alpha, \beta$ (`max` entry verified **`72` bits** across all $q \le 28$):

   ```lean
   def step7 (wt : Nat) (c : Array Nat) : List Nat := ... -- 7-term tuple (c₀, c₁ + wt*c₀, ..., c₆ + wt*c₅)

   theorem coef_poly_deg6 {n y z ty tz p D a c : Nat}
       (hdeg : n + y + z ≤ 28) (hp : p ≤ 1024) (hD : D ≤ 131072 * 63) (hac : a + c ≤ 6) :
       coef (poly n y z ty tz p D) a c =
         summ (fun r => beta7 y ty D r * alpha7 n z tz p D (a + c - r) * choose (a + c - r) a) (c + 1)
   ```

   **Impact:** Reduces `584,641`-bit power calls from **`35,051,278` to `0`** (and from **`1,061,694` to `0`** inside `Alias29Check28B`!).

### 2.3 Part `C3b` · Stage-0 (`d = 0`, `*B.lean`) `stopAt q` `SBank` memoization (`606.8×` cut on `Check28B`)

At $d = 0$ ($j = 10$), `F = memo (stopAt q)`, where `stopAt q` unpacks `(k', x', y', z', _, _, tz')` and calls `terminal 16 q k' (q - k' - x' - y' - z') z' tz'`. Notice `l' = q - k' - (x' + y') - z'` depends on `(x', y')` **only through $s_{xy} = x' + y'$**, and inside non-tail groups $k' + s_{xy} + z' \le 10$ with $tz' \in \{0, 1\}$. Indexing `(k', s_{xy}, z', tz')` by triangular rank `< 512` (depth-9 `buildStrictNat` built **once** when `d = 0`) reduces stage-0 `terminal` evaluations across `Check07B..28B` from **`6,459,448` to `10,488` (`615.9×`)**, and inside `Alias29Check28B` from **`307,038` to `506` (`606.8×`)**.

### 2.4 Part `C3c` · Stage-wide `(k, a, c, i)` `Item` table (`118.2×`) + `(z, tz)`-free 7-field group record (`4.59–5.05×`) + whole-stage `certify` (`-480k to -544k B`)

1. **Stage-wide `Item` & `plainTail` strict banks:**
   At the top of `checkStageFast u q d U F t`, build one strict bank of `(A, C, G, M, extra)` for the $\le 126$ non-scalar `(k, a, c, i)` tuples ($1 \le k$, $k + a + c \le 6$, $1 \le i \le k + a + c$) and one strict bank of `plainTail (shape j) s k a c U` for $k \le 10, a + c \le 6$ ($\le 286$ entries). Non-scalar `known.read` 5,760-bit row unpacks drop from **`6,459,890` to `54,670` (`118.2×`)**.
2. **`(z, tz)`-free group prefix record `(D_sum, Z_sum, H_sum, O_cnt, L_sum, J_sum, V_pack)`:**
   Using the exact base-$S^2$ (`S = 2^192`, `R_flat = 2^384`) residue-sum representation from `ReaderTime2752.md` §2.2 (verified bit-for-bit on `Alias29IntegerAdjusted.groupDebt` by `Alias29CheckFast2752.py`), evaluate each non-tail `(k, x, y, tx, ty, a, c)` group **once per stage** in a strict record bank (`≤ 4,096` active prefixes per stage, or split by `(tx, ty) ∈ {0,1}²` into 4 depth-10 banks of 1,024 entries!), and reconstruct `groupDebt` for each `(z, tz)` in $O(1)$ arithmetic:
   ```lean
   let eCorr := (((m % S) * rec.V) &&& maskFlat11) % (S * S - 1)
   let flat  := (m * rec.D + eCorr) / S
   let zero  := m * rec.Z + (m * rec.H + (m % 2) * rec.O) / 2
   let many  := m * rec.L + ((m + 1) / 2) * rec.J
   ```
   31,680-bit `lane` multiplications drop from **`6,459,890` to `1,407,770` (`4.59×`)**, and total `edge` evaluations drop from **`19,197,489` to `3,803,317` (`5.05×`)**.
3. **Also in `*G.lean` (`W32` and `W64`):** Wrapping `g10` and `f10` in a depth-5 `withStrictNat` inside `runWithFast` prevents `g11` and `f11` from re-evaluating `g10` quadratically across $k \in \{0..q\}$.
4. **Collapsing the `5,656` `q*LLLLL` subtree theorems (`AliasStage2752.md` + `certifyFast`):**
   Because one stage check `checkStageFast` now runs in `< 1–3 s` and `< 2–3 GiB` RSS (with zero `584k`-bit bignums), every stage $d \in \{0..8\}$ in `Alias29Check07..28{B..F}.lean` collapses from 16–32 `q*LLLLL` theorems + `Tree.join` pyramids into **one** `certifyFast` theorem (or two half-tree `t1.left` / `t1.right` theorems at $d = 0$ if desired), cutting **`480,000–544,000 B`** from the `638,415 B` `*B..F.lean` files!

---

## 3. Non-overlapping savings ledger (on `01f2b8d812` & the 126 MB 22-input union)

| Metric | Pre-cut (`origin/main` / `01f2b8d812`) | Post-cut (`Alias29CheckFast`) | Delta / Saving (range) | Measured vs. estimated |
|---|---:|---:|---:|---|
| `584,641`-bit (`73 KB`) bignum powers (`q = 7..28`) | `35,051,278` (`1,061,694` in `Check28B`) | **`0`** (`≤ 72`-bit scalars) | **$-100\%$** | **Measured** exact loop count (`Alias29CheckFast2752.py`) |
| Stage-0 `terminal` 66-lane calls (`*B.lean`) | `6,459,448` (`307,038` in `Check28B`) | **`10,488`** (`506` in `Check28B`) | **$615.9\times$ reduction** | **Measured** exact loop count |
| Non-scalar `known.read` 5,760-bit row unpacks | `6,459,890` | **`54,670`** | **$118.2\times$ reduction** | **Measured** exact loop count |
| 31,680-bit `lane` multiplies (`groupDebt`) | `6,459,890` | **`1,407,770`** | **$4.59\times$ reduction** | **Measured** exact loop count |
| `Alias29Check28B` Linux peak RSS | **23.34 GiB** (**measured**) | **`1.8–3.5 GiB`** | **$-19.8\text{ to }-21.5\text{ GiB}$** | **Estimated** from eliminating `77 GB` of `584k`-bit MPZ churn + 2-half `t1` option |
| 1-CPU serial comparator replay $R$ | `10,000–13,000 wall s` | **`600–1,400 wall s`** | **`8,600–11,800 wall s` saved** | **Estimated** from **measured** `10,497 s` (`83/110` files) & $5\text{--}600\times$ op cuts |
| 2-CPU build + export (`KTC` active) | `600–1,000 wall s` | **`150–350 wall s`** | **`450–650 wall s` saved** | **Estimated** (`5,656 → ~220` `decide +kernel` invocations) |
| **Total wall time (`KTC` active)** | `10,600–14,000 wall s` | **`750–1,750 wall s`** | **`9,050–12,450 wall s` saved** *(conservatively booked at `7,000–11,000 s` in `TimeBudget2752`)* | **Estimated**; **`0 μG`** |
| **Raw `.lean` source size (`01f2b8d812` & 126 MB union)** | `880,082 B` (**measured**, 220 files) | **`336,000–400,000 B`** | **$-480,000\text{ to }-544,000\text{ B}$** | **Estimated** from **measured** `638,415 B` across `110` `*B..F` files (`5,656` subtree theorems removed) |

---

## 4. Reproducible Python verification (`Alias29CheckFast2752.py`)

Run `python3 -I -B docs/reduction/scripts/Alias29CheckFast2752.py` from the repository root. In ~16 seconds it algebraically verifies the trinomial `choose` identity against `584,641`-bit `(pair 1)^N`, the 7-scalar degree-6 `poly` formula against full `584,640`-bit `poly` (including off-domain $ty > y, tz > z$ natural subtraction), and the 7-field `(z, tz)`-free base-$S^2$ group record reconstruction, then simulates all `Suggest.keys` loops across $q = 7..28$ (`d = 0..9`) to emit the 4-line deterministic ledger registered in `docs/reduction/replay.toml` (SHA-256 `a6dab914854661110f726750dbefaa51596fd59a58e35fc515c7c268c4dfc7bf`):

```text
closure_inventory: total_files=220 total_bytes=880082 bf_files=110 bf_bytes=638415 subtree_q_theorems=5656
c3a_zero_bignum_poly_and_rare: pow584k_calls=35051278->0 check28b_pow584k=1061694->0 max_deg6_scalar_bits=72 rare_calls=225732->2360
c3b_stage0_terminal_memo: stage0_terminal_calls=6459448->10488 check28b_terminal_calls=307038->506
c3c_prefix_records_and_items: edges=19197489->3803317 nonscalar_edges=6459890->1407770 stage_item_unpacks=6459890->54670
```
