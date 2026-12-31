# Single-slot degree-sliced height-chain bounds for `initialRows` and `finalRows` at 2,752

This note gives a closed-form / short-recurrence height-chain construction of
entrywise upper-bound tables `TF` and `TR` dominating the installed ticket
integers `initialRows` ([Uniform2754ChainRimEarlyRows.lean](../../src/Uniform2754ChainRimEarlyRows.lean))
and `finalRows` ([Uniform2754ChainRimLateRows.lean](../../src/Uniform2754ChainRimLateRows.lean))
at every load $q \in \{3, \dots, 28\}$.

The output tables satisfy the entrywise dominance premises of both consumers:

1. **Common-fee pair route** (`src/Uniform2752RetainFeeGrid.lean` and
   `src/Uniform2752RetainPairPrices.lean` on
   `(a worker branch, ed99052caddac5db06858018c60733c5d045462c)`): `le_feeGrid`
   accepts any tables `TF`, `TR` dominating `initialRows` and `finalRows` on
   $a \le q,\; h \le a$ and $e \le q,\; s \le e,\; j \le e$ to bound
   `commonPairRowP`.
2. **Direct warm route** ([WarmDirect2752.lean](../../src/WarmDirect2752.lean),
   [Uniform2754ChainWarmProofTraceLagHornerAnySmall.lean](../../src/Uniform2754ChainWarmProofTraceLagHornerAnySmall.lean),
   and [Uniform2754ChainWarmProofTraceLagHornerAnyLarge.lean](../../src/Uniform2754ChainWarmProofTraceLagHornerAnyLarge.lean)):
   `Small.Menu.Front` / `Back` ($q \le 12$) and `Large.Menu.Front` / `Back`
   ($13 \le q \le 28$) take the identical entrywise inequalities.

Why the two naive kernel strategies fail the competition gates (`32 MiB` size,
`24 GiB` memory, `10 h` time):

* **Unmemoized kernel unfolding** of `Cook.visit`
  ([Uniform2754ChainRimCook.lean](../../src/Uniform2754ChainRimCook.lean))
  branches across `R.bands h` (`{2, 6}` or `{2, 6, 14}`) for up to `350`
  residual steps, creating an exponential call tree.
* **Static per-node `(n, s, j)` memo certificates** (`src/Uniform2752RetainCookCert.lean`
  on `(a worker branch, ed99052caddac5db06858018c60733c5d045462c)`) materialize
  an unpacked `(n, s, j)` box at every `(h, k)` node across masks and counts,
  requiring $\sim 1.1 \times 10^8$ integer terms ($\sim 450\text{ MB}$ of source,
  $14\times$ over the `32 MiB` size gate).

The construction below eliminates both bottlenecks:

* **No mask/count re-evaluation:** single-slot polynomial factorization reduces
  all menus across $q = 3 \dots 28$ to **449 deduplicated single-slot passes**
  ($\sim 17.3$ passes per load).
* **No `(n, s, j)` box and zero degree-axis carries:** each polynomial truncated
  at degree $D \le q \le 28$ is stored as a $(D + 1)$-tuple of packed $(s, j)$
  slice integers (`Vector Nat (D + 1)`) at the uniform no-carry bit width
  $51 D + 4$ (front) or $53 D + 4$ (rear) of [WarmMenuBound2752](WarmMenuBound2752.md).
  Every linear `push` is one `Nat.mul` per active degree $e < D$.
* **No `.lean` certificate table (`0 bytes` of `(h, k)` tables):** bottom-up
  evaluation along the 7-to-8-level height chain uses an algebraic degree cutoff
  $k_{\text{cut}} = j_{\max} + h(D - 1)$ and a rolling window of at most
  $h / g \in \{3, 7\}$ registers on `.draw` runs, retaining only residuals
  queried by upper `.split` levels. Across all 26 loads $q = 3 \dots 28$ (on the
  reachable count-key set), the entire calculation stores **79,246 non-trivial
  `Vector Nat (D + 1)` polynomials** and executes **376,868 linear pushes** plus
  **9,679 slice convolutions** (`~6–8 minutes` for one Regime A pass across all
  26 loads in single-threaded pure Python `PyLong` arithmetic, `< 500 MB` RSS,
  `> 70x` under the `10 h` time gate) with **`+0.000000 µG` loss** (`Regime A`),
  plus a 4-line closed-form exit-band convolution variant (`Regime B`,
  `+16.13 µG` out of `~119 µG` common-fee room) and an aligned `.split`-block
  variant (`Regime C`, `74,247` stored polynomials, `+0.27 µG` on $q \le 16$).

Reproduce all exact-integer dominance, no-carry, and Section 4 `commonPairRowP`
table checks from the repository root (`--table` reproduces the 26-load µG table
alone in `~5 minutes`; the full 4-regime exact-integer + unpacked cross-check
across `q = 3..28` runs in `~25–30 minutes`):

```sh
python3 -I -B docs/reduction/scripts/TicketChainBound2752.py --table
python3 -I -B docs/reduction/scripts/TicketChainBound2752.py
```

---

## 1. Single-slot algebraic factorization

Fix a load $q \in \{3, \dots, 28\}$ and region flag $\text{big} \in \{\text{false}, \text{true}\}$
(with $\text{big} = \text{false}$ only when $q \le 12$, and both flags when
$q \ge 13$). Set the truncation degree

$$D(q, \text{big}) := \begin{cases} \min(12, q) & \text{if } \text{big} = \text{false}, \\ q & \text{if } \text{big} = \text{true}. \end{cases}$$

Associate to any `Tickets` table $T : \mathbb{N} \to \mathbb{N} \to \mathbb{N} \to \mathbb{N}$
its truncated generating polynomials

$$P_T^{\text{front}}(X, Y) := \sum_{n=0}^{D} \left(\sum_{j=0}^{n} T(n, 0, j) Y^j\right) X^n \in \mathbb{N}[X, Y] / (X^{D+1}),$$

$$P_T^{\text{rear}}(X, S, Y) := \sum_{e=0}^{D} \left(\sum_{s=0}^{e} \sum_{j=0}^{e} T(e, s, j) S^s Y^j\right) X^e \in \mathbb{N}[X, S, Y] / (X^{D+1}).$$

Let $\mathbf{1} := \text{oneTicket}$ ($P_{\mathbf{1}} = 1$).

### Theorem 1.1 (Front bilinear factorization)

In [Uniform2754ChainRimEarlyRows.lean](../../src/Uniform2754ChainRimEarlyRows.lean),
every single-step operator `V v = push (fun _ => ⟨a_v, b_v, 0, 0⟩)` is
independent of the current degree $n$ and has zero marked components ($c_v = d_v = 0$).
Therefore, $P_{V_v(T)}^{\text{front}}(X, Y) \equiv (a_v + b_v Y) X \cdot P_T^{\text{front}}(X, Y) \pmod{X^{D+1}}$.
By structural induction on the fuel $N$ in `cook R V x N h k`
([Uniform2754ChainRimCook.lean](../../src/Uniform2754ChainRimCook.lean)) using
bilinearity of multiplication in $\mathbb{N}[X, Y] / (X^{D+1})$:

$$P_{\text{cook}(R, V, x, N, h, k)}^{\text{front}}(X, Y) \equiv P_{\text{cook}(R, V, \mathbf{1}, N, h, k)}^{\text{front}}(X, Y) \cdot P_x^{\text{front}}(X, Y) \pmod{X^{D+1}}.$$

Consequently, `initialRows q d k m big` factors into single-slot evaluations on $\mathbf{1}$:

1. **Early singletons ($i \in \{1, 2, 3\}$):** evaluate
   $E_i := P_{\text{cook}(R_{\text{early}, i}, V_{\text{early}, i}, \mathbf{1}, 512, h_{\max}, r_{\text{early}}(q, i))}^{\text{front}}$
   once per $(q, \text{big}, i)$, and form the 7 nonempty early-mask products
   $\text{Stack}_{d, m} := \prod_{i > d,\; i \in m} E_i \pmod{X^{D+1}}$ (at most
   4 polynomial multiplications per $(q, \text{big})$).
2. **First-slot residual ladders ($d \in \{0, 1, 2, 3\}$):** with step
   $\delta_d = 2^{d+1} - 2$ and residuals
   $r_w(q, d, k) = \max(0, w - \text{window}(q, 7 - d, w) - 2q - k \delta_d)$
   for $w \in \{512, 256\}$ and $0 \le k \le q$, evaluate one near pass
   $N_d(r)$ through degree $D$ and one far pass $F_d(r)$ through degree $D - 1$.
   With anchor factor $\Lambda_{\text{anc}, d}(Y) = 2^{32}\big(\max(1024, 2 \cdot \text{pad}_f) + 2 Y\big)$,
   $$P_{\text{initialRows}(q, d, k, m, \text{big})}^{\text{front}}(X, Y) \equiv \Big(N_d\big(r_{512}(q, d, k)\big) + \Lambda_{\text{anc}, d}(Y) X \cdot F_d\big(r_{256}(q, d, k)\big)\Big) \cdot \text{Stack}_{d, m}(X, Y) \pmod{X^{D+1}}.$$

### Theorem 1.2 (Rear degree-zero / positive-degree split)

In [Uniform2754ChainRimLateRows.lean](../../src/Uniform2754ChainRimLateRows.lean),
`rateTicket q big C n` applies $\text{pad} = 12$ at $n = 0$ and the constant
ordinary pad $\text{pad}_b(q, \text{big}) \in \{104, \max(104, 32 + 6(q - 1))\}$
for all $n \ge 1$. Let $V_{i, \text{ord}}$ denote the modified push operator that
uses $\text{pad}_b(q, \text{big})$ at *all* degrees $n \ge 0$. Decompose any
suffix polynomial as $P_x^{\text{rear}}(X, S, Y) = c_0 + P_x^+(X, S, Y)$, where
$c_0 = x(0, 0, 0)$ and $[X^0] P_x^+ = 0$.

1. Because `push` strictly increments the degree $e \mapsto e + 1$ and $[X^0] P_x^+ = 0$,
   every `push` inside `cook R_i V_i x^+ N h k` sees vanishing degree-$0$ input, so
   `cook R_i V_i x^+ N h k = cook R_i V_{i, ord} x^+ N h k`.
2. Since $V_{i, \text{ord}}$ is degree-independent, the argument of Theorem 1.1
   in $\mathbb{N}[X, S, Y] / (X^{D+1})$ gives
   $P_{\text{cook}(R_i, V_{i, \text{ord}}, x^+, N, h, k)}^{\text{rear}} \equiv F_{i, \text{ord}}(h, k) \cdot P_x^+ \pmod{X^{D+1}}$,
   where $F_{i, \text{ord}} := P_{\text{cook}(R_i, V_{i, \text{ord}}, \mathbf{1}, N)}^{\text{rear}}$.
3. By linearity of `cook` in its terminal suffix $x = c_0 \mathbf{1} + x^+$,
   $$P_{\text{cook}(R_i, V_i, x, N, h, k)}^{\text{rear}} \equiv c_0 \cdot F_{i, \text{fresh}}(h, k) + F_{i, \text{ord}}(h, k) \cdot P_x^+ \pmod{X^{D+1}},$$
   where $F_{i, \text{fresh}} := P_{\text{cook}(R_i, V_i, \mathbf{1}, N)}^{\text{rear}}$.

Iterating over dates $i = 3, 2, 1, 0$ in subset-trie order constructs all 16
unrestricted rear masks using 4 fresh passes, 3 ordinary passes ($i < 3$; date
$i = 3$ acts only on $\mathbf{1}$), and at most 11 positive-degree polynomial
products per $(q, \text{big})$. Isolated singleton masks $v \in \{4, 8\}$ read
their extra prefix-floor roots directly from the same fresh pass of $i \in \{2, 3\}$.
When two passes share identical effective linear coefficients after applying
`max(a, pad * b)` and `max(c, pad * d)` ([WarmMenuShare2752](WarmMenuShare2752.md)),
computing the larger-$D$ pass once and truncating yields **449 deduplicated
single-slot passes** across all $q = 3 \dots 28$.

---

## 2. Degree-sliced packed big integers (no `(n, s, j)` box)

Instead of packing all degrees $0 \dots D$ into a single monolithic integer
(which requires bit-masking after every push to discard degree $D + 1$), or
unpacking into $(D + 1)^3$ scalar cells, represent each polynomial truncated at
degree $D$ as a **$(D + 1)$-element vector of degree slices**
$P = (P_0, P_1, \dots, P_D) \in \mathbb{N}^{D+1}$ (`Vector Nat (D + 1)`):

* **2D front slice ($0 \le n \le D$):** fix limb width $W_f \ge 51 D + 4$ and set
  $$P_n := \sum_{j=0}^{n} c_{n, j} \, 2^{W_f j}.$$
* **3D rear slice ($0 \le e \le D$):** fix uniform $s$-stride $R := D + 1$, limb
  width $W_r \ge 53 D + 4$, and set
  $$P_e := \sum_{s=0}^{e} \sum_{j=0}^{e} c_{e, s, j} \, 2^{W_r (s (D + 1) + j)}.$$

At $D = 28$ with $W_r = 1488$ bits ($186\text{ bytes}$), even the largest rear
slice $P_{28}$ has bit-length at most $29 \times 29 \times 1488 \approx 1.25 \times 10^6\text{ bits}$
($\sim 156\text{ KB}$, and $\sim 52\text{ KB}$ on average over $e = 0 \dots 28$);
front slices are $\le 5.2\text{ KB}$.

### Lemma 2.1 (Exact no-carry homomorphism)

Suppose two degree-sliced vectors $A, B \in \mathbb{N}^{D+1}$ satisfy the
support condition $c_{e, s, j} = 0$ for $s > e$ or $j > e$, and every retained
output coefficient of an operation below is strictly less than $2^W$. Then:

1. **Vector addition & scalar multiplication:**
   $(A + B)_e = A_e + B_e$ and $(r \cdot A)_e = r \cdot A_e$ commute identically
   with coefficient extraction $(P_e \gg (W (s(D + 1) + j))) \bmod 2^W$.
2. **Single-step linear push:** for rear fees $(a_0, b_0, c_0, d_0)$ on degree $0$,
   $(a_1, b_1, c_1, d_1)$ on degree $\ge 1$, and integer multiplier $\mu \ge 0$, set
   $$\Lambda_t := \mu \cdot \big(a_t + b_t 2^{W_r} + c_t 2^{W_r (D + 1)} + d_t 2^{W_r (D + 2)}\big) \qquad (t \in \{0, 1\}).$$
   Then $(\text{push}\; P)_0 = 0$, $(\text{push}\; P)_1 = \Lambda_0 \cdot P_0$, and
   $(\text{push}\; P)_{e+1} = \Lambda_1 \cdot P_e$ for $1 \le e < D$, evaluated via
   53-bit scalar multiplies and bit-shifts
   $P_e \cdot (\mu a_t) + ((P_e \cdot (\mu b_t)) \ll W_r) + ((P_e \cdot (\mu c_t)) \ll W_r(D+1)) + ((P_e \cdot (\mu d_t)) \ll W_r(D+2))$
   so GMP executes single-limb `mpn_mul_1` passes rather than multi-limb multiplication
   (with degree $D$ simply omitted). In front, $\Lambda = \mu (a + b 2^{W_f})$ and
   $(\text{push}\; P)_{n+1} = P_n \cdot (\mu a) + ((P_n \cdot (\mu b)) \ll W_f)$.
3. **Truncated Cauchy product:** for $0 \le e \le D$,
   $$(A \star_D B)_e := \sum_{e_1 = 0}^{e} A_{e_1} \cdot B_{e - e_1}.$$
   *Proof of no index aliasing:* for any nonzero terms at $(s_1, j_1)$ in $A_{e_1}$
   and $(s_2, j_2)$ in $B_{e_2}$ with $e_1 + e_2 = e \le D$, we have
   $j_1 + j_2 \le e_1 + e_2 = e < D + 1 = R$, so $(s_1 R + j_1) + (s_2 R + j_2) = (s_1 + s_2) R + (j_1 + j_2)$
   never wraps across the $s$-stride $R$. Because every summed coefficient at
   degree $e \le D$ is $< 2^W$, no limb carries into an adjacent $(s, j)$ slot. $\square$

By [WarmMenuBound2752](WarmMenuBound2752.md), $W_f = 51 D + 4$ and $W_r = 53 D + 4$
bound all exact intermediate Horner and composition coefficients across every
policy; across all $q = 3 \dots 28$, the maximum exact composite bit-lengths
verified by [TicketChainBound2752.py](scripts/TicketChainBound2752.py) are
**`1,299 <= 1,432`** (front) and **`1,348 <= 1,488`** (rear). For upper-bound
Regimes B and C, adding $4$ extra guard bits ($W + 4$) preserves the strict
$< 2^{W+4}$ no-carry invariant everywhere.

---

## 3. Bottom-up height-chain evaluation and upper-bound regimes

Fix a single-slot pass with ordered height levels $0 < h_0 < h_1 < \dots < h_L$
($L \le 7$, $R.\text{down}(h_i) = h_{i-1}$ for $i > 0$ and $0$ for $i = 0$),
root set $\mathcal{R} \subset \{1, \dots, 512\}$, and reachable domain
$\text{Dom}(h_i) \subseteq \{0, \dots, \max \mathcal{R}\}$ closed under active
`.draw` steps ($k \mapsto k - v$ for $v \le h_i$) and degree-$D$ `.split` steps
($k \mapsto k - m h_i$ for $0 \le m \le \min(\lceil k / h_i \rceil, D)$ with $k > m h_i$).

### Lemma 3.0 (Fuel elimination on the height chain)

In `Cook.visit` ([Uniform2754ChainRimCook.lean](../../src/Uniform2754ChainRimCook.lean)),
`cook R V 1 512 h_i k` is called with fuel $N = 512$. Across all 12 slots and
loads $q \in \{3, \dots, 28\}$, the positive height list $0 < h_0 < h_1 < \dots < h_L$
satisfies $L \le 7$ and $\min(R.\text{bands}(h_i)) = h_0 \in \{2, 4\}$ (so every
band step has $v \ge 2$). Define the nonnegative integer measure on states:

$$\mu(0, k) := 0, \qquad \mu(h_i, 0) := 0, \qquad \mu(h_i, k) := \lceil k / 2 \rceil + i \quad (k \ge 1,\; 0 \le i \le L).$$

*Claim:* For every state $(h, k)$ and every fuel $N \ge \mu(h, k) + 1$,
`cook R V 1 N h k` stabilizes at the fuel-free fixed point (in particular,
`cook R V 1 (N + 1) h k = cook R V 1 N h k`).

*Proof (by strong induction on $\mu(h, k)$):* Write $N = n + 1$ with
$n \ge \mu(h, k)$.

1. **Base and `.stop` cases:** If $k = 0$, $h = 0$, or
   $R.\text{quote}(h_i, k) = \text{.stop}$, `cook R V 1 (n + 1) h k = 1`
   immediately without recursive calls.
2. **`.draw` case ($h = h_i$, $k \ge 1$):** Each recursive call is
   `cook R V 1 n h_i (k - v)` for $v \in R.\text{bands}(h_i)$ ($v \ge h_0 \ge 2$).
   If $k \le v$, natural subtraction gives $k - v = 0$, so
   $\mu(h_i, 0) = 0 \le \mu(h_i, k) - 1 \le n - 1$ ($\text{since } k \ge 1 \implies \lceil k / 2 \rceil \ge 1$).
   If $k > v \ge 2$, then $1 \le k - v \le k - 2$, so
   $\lceil (k - v) / 2 \rceil \le \lceil (k - 2) / 2 \rceil = \lceil k / 2 \rceil - 1$,
   giving $\mu(h_i, k - v) = \lceil (k - v) / 2 \rceil + i \le \mu(h_i, k) - 1 \le n - 1$.
   In both cases $n \ge \mu(h_i, k - v) + 1$, so every child call has already
   stabilized by the induction hypothesis.
3. **`.split c` case ($h = h_i$, $k \ge 1$):** Each recursive call is
   `cook R V 1 n (R.down h_i) (k - m * h_i)` for $0 \le m \le c$. If $i = 0$
   ($R.\text{down}(h_0) = 0$) or $k \le m h_i$ ($k - m h_i = 0$), the child
   state has $\mu = 0 \le \mu(h_i, k) - 1 \le n - 1$. If $i \ge 1$ and
   $k > m h_i$, the child state is $(h_{i-1}, k - m h_i)$ with
   $1 \le k - m h_i \le k$, so
   $\mu(h_{i-1}, k - m h_i) = \lceil (k - m h_i) / 2 \rceil + (i - 1) \le \lceil k / 2 \rceil + i - 1 = \mu(h_i, k) - 1 \le n - 1$.
   Again $n \ge \mu_{\text{child}} + 1$, so every child call has stabilized.

Every root $r \in \mathcal{R}$ satisfies $r \le 512$, and every transition
preserves $k \le 512$ and $i \le L \le 7$. Thus at every reachable
$(h_i, k) \in \text{Dom}$,

$$\mu(h_i, k) + 1 \le \lceil 512 / 2 \rceil + 7 + 1 = 264 \le 512,$$

so fuel $N = 512$ never reaches $0$ (`248` units of spare fuel), and
`cook R V 1 512 h_i k` satisfies the exact fixed-point equations without
`CookCert`'s fuel-$0$ $\mathbf{1} \le T(h, k)$ constraint on `.draw` states. $\square$

### Theorem 3.1 (Algebraic `.draw` degree cutoff & rolling-window evaluation — Regime A)

At height $h = h_i$, let $K_{\text{draw}}(h) := \{k \in \text{Dom}(h) : k > 0,\; R.\text{quote}(h, k) = \text{.draw}\}$,
and partition $K_{\text{draw}}(h)$ into maximal connected runs $R_1, R_2, \dots$
such that consecutive elements within each run differ by at most $h$ (no step
$v \le h$ from a higher run can land in a lower run). Suppose an entrywise upper
bound $\overline{T}(h, k)$ has already been computed for all non-draw states in
$\text{Dom}(h)$ (with $\overline{T}(h, k) = \mathbf{1}$ on $k = 0$ and `.stop`
states) and all lower runs $R_{< r}$. For run $R = R_r$, define its first-exit
boundary polynomial at each $k \in R$:

$$B_R[k] := \sum_{\substack{v \in R.\text{bands}(h) \\ k - v \notin R}} \text{roundUp}\big(1, \min(v, k), k\big) \, V_v\big(\overline{T}(h, k - v)\big) \pmod{X^{D+1}}.$$

Let $j_{\max}(R) := \max \{k \in R : B_R[k] \ne \mathbf{0}\}$ (setting
$\overline{T}(h, k) := \mathbf{0}$ on all $k \in R$ if this set is empty), and
define the **degree cutoff**

$$k_{\text{cut}}(R) := j_{\max}(R) + h \cdot \max(0, D - 1).$$

1. **Exact zero tail above $k_{\text{cut}}(R)$:** Every $B_R[k]$ is a sum of
   `push` outputs, hence has vanishing degree-$0$ slice ($[X^0] B_R[k] = 0$), and
   more generally $[X^n] B_R[k] = 0$ for all $k > j_{\max}(R)$ and $0 \le n \le D$.
   By ascending induction on $k \in R$, for every $1 \le n \le D$:
   $$k > j_{\max}(R) + h(n - 1) \implies [X^n] \text{cook}_D(h, k) = 0.$$
   *Proof:* If $k > j_{\max}(R) + h(n - 1)$, then $[X^n] B_R[k] = 0$, and for
   every $v \in R.\text{bands}(h)$ ($v \le h$) with $k - v \in R$, we have
   $k - v \ge k - h > j_{\max}(R) + h(n - 2)$. For $n = 1$ this contradicts
   $[X^0] \text{cook}_D(h, k - v) = 0$ on $k - v \in R$; for $n \ge 2$ the
   induction hypothesis gives $[X^{n-1}] \text{cook}_D(h, k - v) = 0$, so
   $[X^n] V_v(\text{cook}_D(h, k - v)) = 0$. Taking $n \le D$ yields
   $\text{cook}_D(h, k) \equiv \mathbf{0} \pmod{X^{D+1}}$ for all $k \in R$ with
   $k > k_{\text{cut}}(R)$. $\square$
2. **Rolling-window short recurrence up to $k_{\text{cut}}(R)$:** Let
   $g := \gcd(R.\text{bands}(h)) \in \{2, 4\}$ ($g = 4$ in slots $10, 11$;
   $g = 2$ otherwise). Advancing $k \in R \cap [ \min R, k_{\text{cut}}(R) ]$ in
   steps of $g$ via
   $$\overline{T}(h, k) := B_R[k] + \sum_{\substack{v \in R.\text{bands}(h) \\ k - v \in R}} \text{roundUp}\big(1, \min(v, k), k\big) \, V_{v, \text{ord}}\big(\overline{T}(h, k - v)\big)$$
   dominates `cook` entrywise, reads only offsets $k - v \ge k - h$ (**at most
   $h / g \in \{3, 7\}$ live working registers** in memory at any step), and
   retains outputs solely at residuals $k \in \text{Queried}(h)$ actually read
   by `.split` transitions from heights $> h$ (or $\mathcal{R}$ at $h_L$).
3. **Finished-slot `min_pos - 64` upward rounding (`cut_sq64`):** On each root
   output $P = \overline{T}(h_L, r)$ ($r \in \mathcal{R}$), let $b_{\min}^+$ be
   the minimum bit-length among positive unpacked coefficients of $P$, and set
   $d := \max(0, b_{\min}^+ - 64)$. Replacing each positive coefficient $c$ by
   $\lceil c / 2^d \rceil \cdot 2^d$ preserves entrywise dominance and inflates
   every coefficient by at most $1 + 2^{-63}$ ([WarmRound2752](WarmRound2752.md);
   after at most $4$ slot factors, relative excess is $\le (1 + 2^{-63})^4 - 1 < 4.4 \times 10^{-19}$).

> **Warning on intermediate rounding:** Per-degree `max - w` rounding must *not*
> be applied inside the height chain. At fixed degree $n$, unmarked coefficients
> ($j = 0$) exceed fully marked coefficients ($j = n$) by up to $\sim 2^{66}$,
> while downstream derivative and hot-thermal weights weight high-$j$ terms
> exponentially more heavily; rounding from `max - w` inflates small high-$j$
> coefficients by orders of magnitude across repeated pushes. Using exact
> `51D+4` / `53D+4` slices during the single-slot height chain and `min_pos - 64`
> once on finished slot outputs avoids this completely.

### Theorem 3.2 (Closed-form exit-band $Z$-step convolution — Regime B)

To eliminate residual-$k$-dependent divisions inside $R$ in favor of a pure
translation-invariant convolution kernel, partition $\text{supp}(B_R)$ into
$M \le 4$ narrow exit sub-bands $J_1, \dots, J_M$ (each of width $\le g$) with
anchors $j_{b, \min} := \min J_b$. For each $b \in \{1, \dots, M\}$, define
$\widehat{H}_{R, b}[0] := \mathbf{1} \in \mathbb{N}^D$ and, for
$s = g, 2g, \dots, \min(\max R - j_{b, \min}, h(D - 1))$:

$$\widehat{H}_{R, b}[s] := \sum_{\substack{v \in R.\text{bands}(h) \\ v \le s}} \text{roundUp}\big(1, v, j_{b, \min} + s\big) \, V_{v, \text{ord}}\big(\widehat{H}_{R, b}[s - v]\big) \pmod{X^D}.$$

Then for every $k \in R$,

$$\text{cook}_D(h, k) \le \Psi_R[k] := \sum_{b=1}^{M} \sum_{\substack{j \in J_b \\ j \le k}} B_R[j] \star_D \widehat{H}_{R, b}[k - j] \pmod{X^{D+1}}$$

entrywise.

*Proof:* Induct on $k \in R$. For any $v \in R.\text{bands}(h)$ with $k - v \in R$,
we have $k - v \ge 1 \implies v < k \implies \min(v, k) = v$. Expanding
$\Psi_R[k - v]$ and swapping the finite sums over $(b, j \in J_b)$ and $v$, for
each $j \in J_b$ with $j \le k - v$ set $s := k - j \ge v > 0$. Since $j \in J_b$,
$j \ge j_{b, \min}$, so $k = j + s \ge j_{b, \min} + s > 0$. Because
$x \mapsto \lceil 2^{32} v / x \rceil$ is non-increasing on $x > 0$,

$$\text{roundUp}\big(1, \min(v, k), k\big) = \left\lceil \frac{2^{32} v}{j + s} \right\rceil \le \left\lceil \frac{2^{32} v}{j_{b, \min} + s} \right\rceil = \text{roundUp}\big(1, v, j_{b, \min} + s\big).$$

Because $[X^0] B_R[j] = 0$, $V_{v, \text{ord}}(B_R[j] \star_D \widehat{H}_{R, b}[s - v]) = B_R[j] \star_D V_{v, \text{ord}}(\widehat{H}_{R, b}[s - v])$.
Dropping the guard $k - v \in R$ on nonnegative terms and adding the $s = 0$
($j = k$) term $B_R[k] \star_D \mathbf{1} = B_R[k]$ yields the RHS of $\Psi_R[k]$.
(At the pure-`.draw` bottom height $h_0 \in \{6, 12\}$, every non-draw exit is
`.stop` $= \mathbf{1}$, so $B_R[j]$ has degree $1$ only — $2$ integers in front,
$4$ in rear — and $B_R[j] \star_D \widehat{H}_{R, b}[k - j]$ is a single linear
push!) $\square$

### Theorem 3.3 (Aligned monotone `.split` blocks — Regime C)

At any height $h$ with `.split` set $K_{\text{split}}(h) := \{k \in \text{Dom}(h) : k > 0,\; R.\text{quote}(h, k) = \text{.split}\; c_k\}$,
note that $c_k = \lceil k / h \rceil$, so $k \le c_k h$ always holds. Moreover,
whenever $k > D \cdot h$, we have $c_k \ge D + 1$, so $\min(c_k, D) = D$ and
$k > m h$ for all $0 \le m \le D$; hence **multiples of $h$ above $D \cdot h$
do not affect the degree-$D$ `.split` sum**.

Partition $K_{\text{split}}(h)$ into contiguous blocks $I \subseteq K_{\text{split}}(h)$
of width $\le W_{\text{blk}}$ on which $c_{\text{eff}}(k) := \min(\lceil k / h \rceil, D + 1)$
is constant (say $c_0 = \min(\lceil \min I / h \rceil, D)$) and the leading child
$\overline{T}(R.\text{down}(h), k - \min(c_k - 1, D) h)$ has constant degree
support/peak signature. Define the child envelope for $0 \le m \le c_0$:

$$U_{I, m} := \begin{cases} \mathbf{1} & \text{if } \min I \le m h, \\ \max_{k \in I} \overline{T}\big(R.\text{down}(h), k - m h\big) & \text{if } \min I > m h, \end{cases}$$

where $\max$ is taken entrywise. Because $c_{\text{eff}}$ is constant on $I$,
$\min I \le m h \iff \forall k \in I,\; k \le m h$ for every $0 \le m \le c_0$.
By monotonicity of `push` and `chargeN`, the single Horner polynomial

$$\overline{T}_I := \sum_{m=0}^{c_0} \text{roundUp}(m, 1, m!) \, V_h^m(U_{I, m}) \pmod{X^{D+1}}$$

dominates $\text{cook}_D(h, k)$ for every $k \in I$ simultaneously. $\square$

---

## 4. Measured µG loss (`q = 3..28`) and competition gate budget

### Reachable count keys in `zMax` vs `pairCap`

In [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md)
(which defines `pairCap`) and in installed `MenuDP.backRow`
([Uniform2754ChainRimWarmMasks.lean](../../src/Uniform2754ChainRimWarmMasks.lean)),
rear isolated masks $v \in \{4, 8\}$ are pooled only over the **reachable**
count keys $n = \text{lateClass}(v, \text{limitOf}(q, h)) \in \{0, 1, 2, 3, 4, 5, 10, 11\} \cap [0, q]$,
where `(lastKey (n, v)).1 ≤ 1` (since `Draws.blockLimit h = max 10 h` maps every
$h \in \{6, 7, 8, 9\}$ to $10$). The intermediate indices $n \in \{6, 7, 8, 9\}$
have `(lastKey (n, v)).1 = n + 2 ≥ 8` and are never queried by
`backRow q (lateClass v (limitOf q h)) v`.

On `(a worker branch, ed99052caddac5db06858018c60733c5d045462c)`,
`Uniform2752RetainFeeTickets.zMax` omitted the reachable-key clause
`x.1.val ≤ 5 ∨ 10 ≤ x.1.val` (equivalently `(lastKey (x.1.val, x.2)).1 ≤ 1`)
from its `.sup` filter and maximized over all `MenuDP.allowed q (x.1.val, x.2) ∧ x.2 ≠ ∅`.
Because `floor_due(q, z, d, 6) > floor_due(q, z, d, 10)`, including those four
unreachable keys inflates `commonPairRowP intPrices` by `+0.042668 µG`
(`1016.613217 µG` vs `1016.570548 µG`), pushing the unfiltered `intPrices` above
`pairCap` (`1016.573717 µG`) on nine loads
($q \in \{15, 16, 17, 18, 19, 20, 22, 25, 28\}$): the nine positive per-load
excesses sum to **`+0.040814 µG`** unrounded (**`+0.040812 µG`** from the
6-decimal rounded table rows; peak `$+0.017282\text{ µG}$` at $q = 18$),
partially offset by `-0.001315 µG` (`-0.001312 µG` rounded) of slack across the
other 17 loads for a **net** 26-load difference of **`+0.039500 µG`**. Adding
`x.1.val ≤ 5 ∨ 10 ≤ x.1.val` to `zMax`'s filter preserves `backRow_le_zMax`
(since `limitOf q h ∉ {6, 7, 8, 9}`) and reduces `commonPairRowP intPrices` —
and **`Regime A: cut_sq64`** (`+0.000000 µG` loss) — to
**`1016.570548 µG ≤ 1016.573717 µG = pairCap`**, strictly below `pairCap t`
on **every individual load $q = 3 \dots 28$** (reproduced directly by
`python3 -I -B docs/reduction/scripts/TicketChainBound2752.py --table`).

The table below reports both `intPrices` definitions (`reachable zMax`, where
`Regime A` matches `intPrices (reach)` to all 6 decimal places and stays strictly
below `pairCap` at every load, and `unfiltered zMax` from `ed99052cad`, alongside
`Regime A/B/C` evaluated on the same `unfiltered zMax` baseline so per-regime
losses are directly comparable), together with the exact per-load deduplicated
counts from [TicketChainBound2752.py](scripts/TicketChainBound2752.py):

| `t` | `q` | `pairCap` (µG) | `intPrices` reach `zMax` = `Regime A (reach)` (µG) | `intPrices` unfilt `zMax` = `Regime A (unfilt)` (µG) | `Regime B: exit_band_H` (unfilt, µG) | `Regime C: blk4_le30` (unfilt, µG) | Exact states | `Regime A` stored polys | `Regime C` stored polys |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 3 | `0.000003` | `0.000003` | `0.000003` | `0.000003` | `0.000003` | `4757` | `407` | `390` |
| 3 | 4 | `0.000109` | `0.000108` | `0.000108` | `0.000108` | `0.000108` | `5035` | `787` | `731` |
| 4 | 5 | `0.001578` | `0.001577` | `0.001577` | `0.001577` | `0.001577` | `5250` | `1077` | `990` |
| 5 | 6 | `0.012903` | `0.012903` | `0.012903` | `0.012903` | `0.012903` | `5396` | `1416` | `1307` |
| 6 | 7 | `0.071114` | `0.071114` | `0.071114` | `0.071114` | `0.071114` | `5556` | `1684` | `1576` |
| 7 | 8 | `0.291440` | `0.291438` | `0.291438` | `0.291440` | `0.291497` | `5604` | `1966` | `1839` |
| 8 | 9 | `0.946153` | `0.946150` | `0.946150` | `0.946164` | `0.946241` | `5617` | `2172` | `2044` |
| 9 | 10 | `2.498303` | `2.498297` | `2.498298` | `2.498385` | `2.498334` | `5623` | `2362` | `2200` |
| 10 | 11 | `5.658299` | `5.658287` | `5.658287` | `5.659195` | `5.658326` | `5692` | `2604` | `2461` |
| 11 | 12 | `11.349173` | `11.349151` | `11.349155` | `11.352381` | `11.351942` | `5651` | `2750` | `2601` |
| 12 | 13 | `19.927491` | `19.927451` | `19.927468` | `19.947382` | `19.955724` | `5617` | `2880` | `2725` |
| 13 | 14 | `32.503332` | `32.503266` | `32.503277` | `32.530062` | `32.522698` | `5904` | `3209` | `2967` |
| 14 | 15 | `46.030442` | `46.030346` | `46.030508` | `46.058573` | `46.061075` | `5832` | `3321` | `3131` |
| 15 | 16 | `58.519961` | `58.519835` | `58.520215` | `58.606173` | `58.708293` | `5788` | `3410` | `3234` |
| 16 | 17 | `68.676181` | `68.676028` | `68.677792` | `68.846392` | `69.504088` | `5803` | `3515` | `3242` |
| 17 | 18 | `79.398964` | `79.398781` | `79.416246` | `79.671207` | `79.777804` | `5726` | `3536` | `3247` |
| 18 | 19 | `84.768161` | `84.767954` | `84.782672` | `85.618076` | `85.481276` | `6057` | `3855` | `3609` |
| 19 | 20 | `89.528251` | `89.528027` | `89.534702` | `90.397021` | `91.827034` | `6086` | `3940` | `3678` |
| 20 | 21 | `89.596323` | `89.596095` | `89.596095` | `90.957402` | `92.297231` | `6050` | `4049` | `3820` |
| 21 | 22 | `87.257178` | `87.256873` | `87.257290` | `88.089394` | `88.607214` | `5940` | `3994` | `3712` |
| 22 | 23 | `75.469872` | `75.469600` | `75.469601` | `76.582483` | `78.270148` | `5875` | `3981` | `3685` |
| 23 | 24 | `67.723844` | `67.723594` | `67.723597` | `69.270945` | `75.205991` | `5850` | `4022` | `3746` |
| 24 | 25 | `62.141866` | `62.141593` | `62.142257` | `64.094481` | `67.502895` | `7898` | `4973` | `4726` |
| 25 | 26 | `47.309931` | `47.309687` | `47.309702` | `48.156602` | `47.935141` | `6381` | `4422` | `4188` |
| 26 | 27 | `50.051291` | `50.051027` | `50.051072` | `55.271184` | `54.679136` | `6503` | `4546` | `4263` |
| 27 | 28 | `36.841554` | `36.841362` | `36.841688` | `37.814525` | `40.700406` | `6312` | `4368` | `4135` |
| **Sum** | **3..28** | **`1016.573717`** | **`1016.570548`** | **`1016.613217`** | **`1032.745171`** | **`1049.868198`** | **`151803`** | **`79246`** | **`74247`** |

### Summary of margins and consumers

* **Regime A (`cut_sq64`, recommended default kernel implementation):**
  * **Loss vs `exact intPrices` across `q = 3..28`:** **`+0.000000 µG`**
    ($< 10^{-15}\text{ µG}$ at 64-bit `min_pos` upward rounding; even 44-bit
    `min_pos` rounding loses $< 10^{-8}\text{ µG}$).
  * **`pairCap` & common-fee headroom:** with `x.1.val ≤ 5 ∨ 10 ≤ x.1.val` in
    `zMax`, `Regime A` evaluates to **`1016.570548 µG ≤ 1016.573717 µG = pairCap`**
    (strictly below `pairCap t` at every load $q = 3 \dots 28$, preserving 100%
    of the `~119 µG` common-fee room; even with the unfiltered `zMax`,
    `1016.613217 µG` leaves `> 1.80 µG` below `1136 - 117.578906 = 1018.421094 µG`).
  * **`WarmDirect2752` compatibility:** because every `initialRows` and
    `finalRows` entry is inflated by at most $(1 + 2^{-63})^4 < 1 + 10^{-18}$,
    `Direct2752.price t` ([WarmDirect2752.lean](../../src/WarmDirect2752.lean),
    total `958.914185 µG` vs exact `P(Z) = 918.182972 µG`, `40.731 µG` slack)
    is satisfied on **every individual load `q = 3..28` with zero per-load
    slippage**.
* **Regime B (`exit_band_H`):** **`+16.131954 µG`** total loss across `q = 3..28`
  (`+0.165 µG` on `q = 3..16`, `+3.483 µG` on `q = 17..21`, `+5.445 µG` on
  `q = 22..25`, `+7.040 µG` on `q = 26..28`, `158,400` stored polynomials,
  `589,312` linear pushes), consuming less than $14\%$ of the `~119 µG`
  common-fee room; shrinking exit sub-band width from $g$ to $0$ collapses
  Regime B continuously into Regime A (`+0.000000 µG`).
* **Regime C (`blk4_le30`):** **`+0.269333 µG`** total loss across `q = 3..16`
  (`+7.149259 µG` if enabled on `q = 3..21` and disabled on `q = 22..28`;
  `+33.254981 µG` across all `q = 3..28`; `74,247` stored polynomials and
  `338,258` linear pushes across `q = 3..28`).

### Competition gate budget (Regime A, all 26 loads `q = 3..28` combined)

| Gate | Hard limit | Measured / bounded Regime A cost | Margin |
|---|---:|---:|---|
| **Size** | `32 MiB` | **`0 bytes`** of `(h, k)` or `(n, s, j)` certificate tables in `.lean` source; `< 50 KB` total code across 3 parametric modules | `> 600x` under |
| **Memory** | `24 GiB` | At most $h / g \le 7$ rolling registers + queried outputs of one pass live at once (`< 50 MB` per pass, `< 500 MB` peak RSS) | `> 40x` under |
| **Time** | `10 h` | **449** passes (`151,803` reachable `(h, k)` states), **79,246** non-trivial stored `Vector Nat (D + 1)` polynomials ($1{,}380\times$ fewer objects than $1.1 \times 10^8$ `(n, s, j)` terms), **376,868** single-limb scalar-shift pushes + **9,679** slice convolutions ($< 900$ rear 3D, $\sim 8{,}800$ tiny front 2D) $\implies$ **`~6–8 minutes`** for one Regime A pass across all 26 loads in single-threaded CPython `PyLong` (`< 0.2 s`/load on $q \le 12$, `~35–45 s`/load on $q = 25 \dots 28$; faster in Lean's GMP `mpn_mul`) | `> 70x` under |

---

## 5. Lean transcription blueprint (three small modules, no large `decide`)

To keep Lean elaboration and kernel checking fast and modular (with `-M 8000`
single-file memory budget and zero large `decide` goals):

1. **`TicketSlicePack` (~120 lines):** define `SlicePoly D := Vector ℕ (D + 1)`,
   `unpack2D W P n j`, `unpack3D W D P e s j`, `add`, `scale`, `push2D`,
   `push3D`, `mulTrunc`, and `squeezeMinPos`, and prove Lemma 2.1 (`unpack`
   homomorphism + entrywise monotonicity `LeOn`) under the coefficient bound
   `< 2^W` supplied by [WarmMenuBound2752](WarmMenuBound2752.md).
2. **`TicketSlotFactor` (~130 lines):** prove Theorem 1.1
   (`cook R V x = cook R V 1 * x` for front/early slots) and Theorem 1.2
   (`cook R_i V_i x = x(0,0,0) * F_fresh + F_ord * x^+` for rear slots), tying
   `initialRows` and `finalRows` to the deduplicated single-slot passes.
3. **`TicketHeightChain` (~140 lines):** implement the bottom-up height-chain
   fold over `levels` (Lemma 3.0 + Theorem 3.1 rolling-window `.draw` sweep up
   to `k_cut = j_max + h*(D - 1)` + `.split` Horner sum), prove entrywise
   dominance `LeOn D D D (cook R V 1 512 h_L r) (unpack (evalChain ... r))` by
   induction on `(idx_h, k)` with zero large `decide`, and feed the unpacked
   bounds directly into `le_feeGrid` and `Small.Menu` / `Large.Menu`.
