# Explicit Specification of the Candidate Product Recurrence (`K = 5713`)

**Status.** Written by a math worker as the page-level statement of the Product recurrence that [CandidateOrdinaryTables.md](CandidateOrdinaryTables.md) describes; it answers the request on issue 151 for the initial state, the transition and the terminal equation. The author reports that a separate pure-Python implementation of these equations, reading only the three Lean files named in section 5, regenerates the 40 Product rows with the published hash and both published totals. That script is not on main yet and the check has not been repeated by anyone else, so this page is unreviewed: the lines tagged `[MY READING]` in particular are one reader's reconstruction, with the alternatives listed. A derivation of any cell from this page alone, by someone who has not read the scripts, is the review it needs.

**Revision note (answering first independent page review of `c00a3168`).** Three places where `c00a3168`'s prose misstated or omitted what the implementation actually computes are corrected and written out in full below (the implementation itself is unchanged and continues to regenerate all `2,204` survivor rows, all `5,863` rank-transition rows, all `40` `Product ALL` rows, and both published totals):
1. **§3.1 (`prefix_shift(i')` at block `0`, $\sigma = 0$):** `c00a3168` wrongly described the $i' \in \{3, 4\}$ case as a chord on $\{-1, 0\}$ of mean $\log_2(4/i')$ and omitted the rational weights for $i' \ge 5$ and $i' = 0$. The implementation instead splits by the **linear secant in $2^e$ matching $\sum_e w_e 2^e = 2/i'$** on $\{s, s+1\}$ ($s = -1$ for $i' \in \{3, 4\}$; $s = -2$ for $i' \in \{5, 6, 7, 8\}$), with explicit rational weights $w_s = 2 - 2^{1-s}/i'$ and $w_{s+1} = 2^{1-s}/i' - 1$ tabulated for every $i' \in \{0, \dots, 8\}$ in §3.1 Step 5.
2. **§1.4 vs. §3.2 (admissible older counts $w$ at $j = 10$ vs. guard $j = 11$):** `c00a3168` §1.4 wrongly wrote $w \in \{0, \min(q, 9) - k - x - y - h\}$ for `j >= 4`. Because the older-count chord in §3.2 runs at blocks **$3 \le j \le 9$** and **not** at $j = 10$, the endpoint-only restriction holds for **$4 \le j \le 10$ inclusive**, whereas at the **guard $j = 11$** (as at $j = 3$) **all** integer older counts $0 \le w \le \min(q, 9) - k - x - y - h$ are admissible.
3. **§§2.1, 2.3, 3.1, 5, and 6 (explicit box/window/`RATES`/inclusion-exclusion counting procedure, digest serializations, guard/quota check values, and worked `(q = 6, u = 16)` derivation):** §2.1 confirms reduction modulo `2049` on all four coordinates of `ends(offset, bits)` and gives the exact `N/1020` first moments and support sizes; §§2.3 and 3.1 give the complete `ALPHABETS` table, 4D signed box-corner differencing, 15 day windows, 6-row `RATES` table, 13-coordinate per-corner profile vector, bivariate exit-bin polynomial, mask inclusion-exclusion, and lane-shift index $d = \beta - m + e_{\text{sh}}$; §5 specifies the exact ASCII serialization for all SHA-256 digests; and §6 works out `(σ, role, k, m) = (0, 0, 1, 0)`, `(0, 0, 3, 0)`, and cell `(q = 6, u = 16)` with every intermediate number.

This note specifies the candidate **Product** recurrence of `docs/reduction/CandidateOrdinaryTables.md` as three explicit equations — **INITIAL STATE**, **TRANSITION**, and **TERMINAL** — complete with state space, coordinate semantics, auxiliary input tables, rounding precisions, and ledger aggregation.

### Provenance Labels

Every definition and equation line is marked with one of three tags:
- **`[FROM THE PAGE]`** — stated directly in `docs/reduction/CandidateOrdinaryTables.md`.
- **`[DERIVED]`** — derived algebraically from `docs/reduction/CandidateOrdinaryTables.md` and the Lean declarations it links under `src/` (derivation given inline).
- **`[MY READING]`** — supplied where `docs/reduction/CandidateOrdinaryTables.md` is terse or silent (compare `docs/reduction/CandidateOrdinaryMap.md`), verified by regenerating all `5,863` rank-transition rows, all `40` `Product ALL` cells (SHA-256 `48ce97c8…5ce5e`), and the published `Product ALL` totals directly from `src/Alias29Alphabet.lean`, `src/Alias29ContactsRanks.lean`, and `src/Alias29Pooled.lean`; plausible alternatives from the page text alone are listed explicitly.

---

## 1. Grid, State Space, Coordinates, and Fixed Constants

1. **Grid and band partition (`[FROM THE PAGE]`):**  
   For $t \in \{0, 1, 2\}$, set width $u = 16 \cdot 2^t \in \{16, 32, 64\}$ (`src/Alias29ExternalEvent.lean:11`), load $q \in \{1, \dots, 28\}$ ($84$ cells $\mathcal{G}$), and $(n_t, a_t) \in \{(299520, 745),\; (105984, 820),\; (3200, 828)\}$ (`src/Short2755.lean:68-71`, `src/Alias29Distinct.lean:8`). Partition $\mathcal{G} = \mathcal{B} \sqcup \mathcal{A}$ into:
   - **$40$ Product band cells:** $\mathcal{B} := \{(q, 16) : 6 \le q \le 27\} \cup \{(q, 32) : 9 \le q \le 26\}$;
   - **$44$ Aligned exterior cells:** $\mathcal{A} := \mathcal{G} \setminus \mathcal{B}$.

2. **Weights and cutoff at $K = 5713$ (`[FROM THE PAGE]` & `[DERIVED]`):**  
   Set $K = 29 \cdot 197 = 5713$, $T = 75723$, $s = K / 4002 = 197 / 138$, $f = K / 4379 = 197 / 151$, $Z = 2^{18} \cdot 4992 \cdot 2160 = 2{,}826{,}625{,}351{,}680$, $Z_m = 2{,}826{,}571{,}050{,}756$ (`src/Windows93.lean:9`), and $\lfloor 2^{62}/255^6 \rfloor = 16773$:
   $$\text{acc}(K) = \frac{Z \cdot 2^{52} \cdot 255^{15} \cdot 16773 \cdot K}{2^{256}}, \quad
     P(t, q) = \frac{2^{18} \cdot n_t \cdot \text{bank}[t][q]}{2^{200}}, \quad
     U(t) = \frac{\text{acc}(K) \cdot 2^{127} \cdot a_t}{29 \cdot Z_m}, \quad
     W(t, q) = 10^6 P(t, q) U(t),$$
   with `bank` from `src/Alias29Pooled.lean:8-14` (`bank[t][0] = 0` skipped) and $C = \frac{2^{59} + 131}{131 \cdot 2^{52}} = 2^{127} \cdot \text{Alt131.c}$ (`src/Alt131.lean:104`).

3. **Constants and precision schedule:**
   - Quiet factor $\gamma := \frac{39}{40}$, entry-refund powers $\rho_m := \gamma^{-m} = \left(\frac{40}{39}\right)^m$, scalar growth $g := \frac{111}{100}$ **`[FROM THE PAGE]`**.
   - Backward recursion index $j \in \{11, 10, \dots, 0\}$ ($j = 11$ is the guard boundary; $j = 10, \dots, 0$ are the eleven $4$-day word blocks) with binary precision $p_j := 40 + 12(11 - j)$ ($p_{11} = 40, \dots, p_0 = 172$) **`[FROM THE PAGE]`**.  
     *(Orientation note: because the generate-then-check dynamic program computes value-to-go backward from $j = 11$ to $j = 0$, **INITIAL STATE** below gives the base vector $V_{11}$ at $j = 11$, **TRANSITION** gives the backward step $V_{j+1} \mapsto V_j$ for $j = 10, \dots, 0$, and **TERMINAL** gives the $j = 0$ root contraction and $K = 5713$ ledger totals.)*

4. **Retained state space, coordinates, and admissible older counts per block:**  
   For fixed $(q, u)$ and block boundary $j \in \{0, \dots, 11\}$, a retained state is a $5$-tuple
   $$s = (k, x, y, h, w) \in \mathbb{N}^5, \qquad n := q - k - x - y - h \ge 0$$
   matching `ChainCompact.Mix.State` (`src/Uniform2754ChainCompactMixRoute.lean:8-14, 51-52`) and `ChainGuard.laneEq` (`src/Uniform2754ChainGuardMemo.lean:32-36`) **`[DERIVED]`**, subject to caps $(A, S, T) = (8, 9, 4)$ **`[MY READING]`**:
   - $k \in \{0, \dots, \min(q, 8)\}$: `center` — active centered helpers at the start of block $j$;
   - $x \in \mathbb{N}$: age-$1$ blocked exits (`h' = x` becomes `fresh` at block $j + 1$);
   - $y \in \mathbb{N}$: late-half exits from block $j - 1$ (`x' = y + b` merges them with block-$j$ early-half exits $b$);
   - $h \in \mathbb{N}$: `fresh` — marked helpers eligible to re-enter during block $j$;
   - $w \in \{0, \dots, \min(q, 9) - k - x - y - h\}$: `older` — tracked older diverged helpers satisfying $k + x + y + h + w \le \min(q, 9)$ (hence $w \le n$), leaving $n - w$ untracked `free` helpers, with block-dependent admissibility **`[MY READING]`** *(correcting `c00a3168`, which wrote `j >= 4`)*:
     - **$j = 0$ (root):** $(k, 0, 0, 0, 0)$ for $1 \le k \le \min(q, 8)$ ($x = y = h = w = 0$);
     - **$j = 1$:** $h = 0$ and $w = 0$ on all states reachable from $j = 0$ (so $j \in \{0, 1\}$, where $\sigma \in \{0, 1, 2, 3\}$, only ever invokes $\text{role} = 0$);
     - **$j = 2$:** $w = 0$ on all states reachable from $j = 1$;
     - **$j = 3$:** **all** integer $0 \le w \le \min(q, 9) - k - x - y - h$ (since $j = 2$ has no older-count chord);
     - **$4 \le j \le 10$ (inclusive):** **endpoints only**, $w \in \{0,\; \min(q, 9) - k - x - y - h\}$ (because blocks $3 \le j_{\text{prev}} \le 9$ interpolate $\text{rem} \in (0, M)$ onto $\{0, M\}$);
     - **$j = 11$ (guard):** **all** integer $0 \le w \le \min(q, 9) - k - x - y - h$ are admissible (because block $j_{\text{prev}} = 10$ has **no** older-count chord, passing $w' = \text{rem} = h - l$ directly to $j = 11$).  
   *(Alternative if reading the page without `Mix.State`: tracking all $(k, x, y, h, w)$ with $k + x + y + h \le q$ without caps $(8, 9, 4)$; the caps $(8, 9, 4)$ define the boundary where the page's "first-discard scalar payment" triggers.)*

5. **Value vector (`Column`) at each state:**  
   $$V_j(k, x, y, h, w) \;=\; \big(V_j^{(0)}(s),\; V_j^{(1)}(s),\; \dots,\; V_j^{(L)}(s)\big) \;\in\; \{0, \dots, 2^{p_j}\}^{L + 1}$$
   represents upward-rounded values at scale $2^{-p_j}$ **`[FROM THE PAGE]`**, where lane $r = 0$ is the unclipped mean (`M₀`) **`[FROM THE PAGE]`** and $r \in \{1, \dots, L\}$ with $L = 48$ are the positive clipped-excess lanes **`[MY READING]`** *(alternative: $L = 65$ as in `src/Uniform2754ChainDetailedPages.lean:24`; lanes $49..65$ are never read by shifts starting from root lanes $16, 17$)*.

---

## 2. Equation 1 — INITIAL STATE (Guard Boundary $j = 11$ and Scalar Fallback)

### 2.1 Guard Histograms and 244-Bit Guard Table $G_q[k, t, r]$

1. **Guard words (`[FROM THE PAGE]` & `[DERIVED]` from `src/Alias29ContactsRanks.lean:7-25`):**  
   Read the $165$ weights `weights12` ($\sum \mu = 255$). For index $i \in \{0, \dots, 164\}$ with $\mu_i > 0$, let $\text{ser}(i) = i + \mathbf{1}_{i \ge 153}$ and form $(a, b, c) = (\lfloor \text{ser}(i)/14 \rfloor,\; \text{ser}(i) \bmod 14,\; 22 - a - b)$ (omitting $(10,13), (11,12), (11,13)$).

2. **Guard hit means $\mu_{k, t}$ and empirical tail supports (`[MY READING]`):**  
   For $\text{offset} \in \{-3, \dots, 3\}$ and $\text{bits} = 2 b_1 + b_0 \in \{0, 1, 2, 3\}$ ($b_1 = \lfloor \text{bits}/2 \rfloor$, $b_0 = \text{bits} \bmod 2$), define $\text{ends}(\text{offset}, \text{bits}) := (m, x, v, z)$ with **all four coordinates reduced modulo $2049$** (`4⁻¹ ≡ 1537 mod 2049`):
   $$x_0 = (1537 \cdot \text{offset}) \bmod 2049, \qquad
     m = (2 x_0 + b_1) \bmod 2049, \qquad
     x = (2 x_0 + 1 - b_1) \bmod 2049,$$
   $$v = (2 m + b_0) \bmod 2049, \qquad
     z = (2 m + 1 - b_0) \bmod 2049.$$
   For each target $\tau \in \{0, 1, 2, 3\}$ with $(\_, \text{opp}, \text{leaf}, \text{sib}) = \text{ends}(0, \tau)$ (so $\text{opp} \in \{0, 1\}$) and target word $(a, b, c)$ of multiplicity $\mu$ ($4 \times 255 = 1020$ labelled targets), each helper pair $(\text{offset}, \text{bits})$ and helper word $(i, j, h)$ sets a $5$-bit coverage mask $F \in \{0, \dots, 31\}$ (`center` if $\text{offset} = 0$, total weight $4 \times 255 = 1020$; `side` if $\text{offset} \neq 0$, total weight $24 \times 255 = 6120$):
   - bit $0$: $v = \text{sib} \lor (z = \text{sib} \land b \le j)$;
   - bit $1$: $(v = \text{leaf} \land c \le h) \lor (z = \text{leaf} \land j = 13 \land c = 0)$;
   - bit $2$: $m = \text{opp} \lor (x = \text{opp} \land a \le i)$;
   - bit $3$: $(2\,\text{opp}) \bmod 2049 \in \{v, z\}$; $\quad$ bit $4$: $(2\,\text{opp} + 1) \bmod 2049 \in \{v, z\}$.  
   A bitwise OR mask $F$ covers the guard iff $(F \ \& \ 3 = 3) \land ((F \ \& \ 4 \neq 0) \lor (F \ \& \ 24 = 24))$. OR-convolving $k \in \{0, \dots, 3\}$ independent `center` draws and $t \in \{0, \dots, 3\}$ independent `side` draws yields exact rational means $\mu_{k, t} \in [0, 1]$ (with $\mu_{k, t} := 1$ whenever $k \ge 4$ or $t \ge 4$):

   | $k \backslash t$ | $t = 0$ | $t = 1$ | $t = 2$ | $t = 3$ |
   | :---: | :---: | :---: | :---: | :---: |
   | **$k = 0$** | $0$ | $0$ | $\dfrac{1159837}{1193859000}$ | $\dfrac{87701391913}{4870944720000}$ |
   | **$k = 1$** | $\dfrac{29}{13005}$ | $\dfrac{35333777}{1591812000}$ | $\dfrac{194432008939}{3247296480000}$ | $\dfrac{6485426722598723}{59620363372800000}$ |
   | **$k = 2$** | $\dfrac{9842579}{132651000}$ | $\dfrac{4510080313}{36081072000}$ | $\dfrac{1776601961793421}{9936727228800000}$ | $\dfrac{4707955504789361461}{20270923546752000000}$ |
   | **$k = 3$** | $\dfrac{26923681379}{135304020000}$ | $\dfrac{411502327536611}{1656121204800000}$ | $\dfrac{1001913863692141421}{3378487257792000000}$ | $\dfrac{4242380325774168030721}{12405805210612224000000}$ |

   For $(k, t) \in \mathcal{H} := \{(1, 0), (2, 0), (1, 1)\}$, summing the $1020$-bit target coverage indicator across all $1020^k \cdot 6120^t$ helper draws yields the exact distribution of $N_{k,t} \in \{0, \dots, 1020\}$, so $X_{k,t} := N_{k,t}/1020$ has first moments $\mathbb{E}[X_{1,0}] = \frac{29}{13005}$, $\mathbb{E}[X_{2,0}] = \frac{9842579}{132651000}$, and $\mathbb{E}[X_{1,1}] = \frac{35333777}{1591812000}$, with nonzero support sizes **$4$, $293$, and $293$** respectively.

3. **Shared positive-lane thresholds and 244-bit rounding (`[FROM THE PAGE]` & `[MY READING]`):**  
   Set $\theta_{q, k, 0} := 0$ and, for every positive lane $r \in \{1, \dots, 48\}$ (shared across widths $u \in \{16, 32\}$):
   $$\theta_{q, k, r} \;:=\; \frac{C}{U(0)} \cdot 16 \cdot 2^{44} \cdot \frac{k}{q} \cdot 2^{r - 16} \qquad \textbf{\texttt{[FROM THE PAGE]}},$$
   *(note that at $k = 0$, $\theta_{q, 0, r} = 0$ for all $r \in \{0, \dots, 48\}$, so $G_q[0, t, r] = \lceil 2^{244} \mu_{0, t} \rceil$ across all $49$ lanes)*, and
   $$G_q[k, t, r] \;:=\; \left\lceil 2^{244} \cdot \psi_{k, t}(\theta_{q, k, r}) \right\rceil, \qquad
     \psi_{k, t}(\theta) \;:=\; \begin{cases}
       0, & \theta \ge 1, \\
       \mu_{k, t}, & \theta = 0, \\
       \mathbb{E}\big[(X_{k, t} - \theta)_+\big], & 0 < \theta < 1 \text{ and } (k, t) \in \mathcal{H}, \\
       \mu_{k, t} (1 - \theta), & 0 < \theta < 1 \text{ and } (k, t) \notin \mathcal{H}
     \end{cases}$$
   *(244-bit upward rounding and $\theta_{q,k,r}$ **`[FROM THE PAGE]`**; exact histogram on $\mathcal{H}$ vs. Markov chord $\mu_{k,t}(1-\theta)$ outside $\mathcal{H}$ **`[MY READING]`**; alternatives: exact histogram for all $(k, t)$, or quadratic clip `ChainGuard.clip` from `src/Uniform2754ChainGuardMemo.lean:24`).*

### 2.2 Detailed Base Equation at $j = 11$ (`INITIAL STATE`)

For any admissible guard state $s = (k, x, y, h, w)$ ($0 \le w \le \min(q, 9) - k - x - y - h$) with $n = q - k - x - y - h$, let $\widetilde{L}_{n, h, w} = (\widetilde{L}_0, \dots, \widetilde{L}_4) \in \mathbb{N}^5$ be the result of starting from $(1, 0, 0, 0, 0)$ and applying $n + h$ saturated steps ($i = 0, \dots, n + h - 1$) with denominator $B := 2048 \cdot 39 = 79{,}872$ and numerator $P_i := 40 \cdot 48 = 1920$ ($0 \le i < h$), $P_i := 40 \cdot 12 = 480$ ($h \le i < h + w$), $P_i := 40 \cdot 6 = 240$ ($h + w \le i < n + h$) **`[MY READING]`** (quiet-adjusted arrival rates $\frac{48}{2048\gamma}, \frac{12}{2048\gamma}, \frac{6}{2048\gamma}$):
$$\big(\widetilde{L}_0, \widetilde{L}_1, \widetilde{L}_2, \widetilde{L}_3, \widetilde{L}_4\big) \;\leftarrow\; \big((B - P_i)\widetilde{L}_0,\;\; P_i \widetilde{L}_0 + (B - P_i)\widetilde{L}_1,\;\; P_i \widetilde{L}_1 + (B - P_i)\widetilde{L}_2,\;\; P_i \widetilde{L}_2 + (B - P_i)\widetilde{L}_3,\;\; P_i \widetilde{L}_3 + B \widetilde{L}_4\big).$$
Then for every lane $r \in \{0, 1, \dots, 48\}$ ($p_{11} = 40$, so $244 - p_{11} = 204$ **`[DERIVED]`**):
$$\mathbf{\text{(INITIAL STATE)}} \qquad
  V_{11}^{(r)}(k, x, y, h, w) \;=\; \left\lceil \frac{\sum_{t=0}^4 \widetilde{L}_{n, h, w}(t)\, G_q[k, t, r]}{2^{204} \cdot (2048 \cdot 39)^{n + h}} \right\rceil \;\in\; \{0, \dots, 2^{40}\} \qquad \textbf{\texttt{[FROM THE PAGE / MY READING]}}.$$

### 2.3 Scalar Fallback Table $R_j(q, u, k)$ (`244` Fractional Bits)

For escapes leaving the detailed caps $(8, 9, 4)$, define the 1D scalar fallback $R_j(q, u, k) \in \{0, \dots, 2^{244}\}$ ($j = 11 \to 0$, $0 \le k \le q$, common to lane $0$ and all positive lanes) **`[FROM THE PAGE]`** + **`[MY READING]`**:
1. **Scalar base ($j = 11$):** $R_{11}(q, u, k) = 2^{244}$ for $k \ge 4$; for $0 \le k \le 3$ and $n = q - k$,
   $$R_{11}(q, u, k) \;=\; \max_{0 \le r \le n} \left\lceil 2^{244} \, g^{-r} \, \mathbb{E}\big[\mu_{k, \min(4, S_r)}\big] \right\rceil, \qquad S_r \sim \text{Bin}\!\left(r, \tfrac{48}{2048}\right) + \text{Bin}\!\left(n - r, \tfrac{6}{2048}\right).$$
2. **Exact unmarked survivor counts $Z_{\sigma, k, m}[i]$ (`2,204` rows):**  
   From the $\text{role} = 0, \text{mask} = 0$ corner profiles $(z, \text{coeff}) \in \mathrm{profiles}(\sigma, 0, 0)$ defined explicitly in §3.1 Steps 1–3 below ($\sum_{\beta=0}^{11} \text{coeff}_\beta$ is always divisible by $2048$), for every $\sigma \in \{0, \dots, 5\}$, $k \in \{0, \dots, 28\}$, and $m \in \{0\}$ (when $\sigma = 0$) or $m \in \{0, \dots, 28 - k\}$ (when $\sigma > 0$):
   $$Z_{\sigma, k, m}[i] \;:=\; [\zeta^i] \sum_{(z, \text{coeff}) \in \mathrm{profiles}(\sigma, 0, 0)} \left(\frac{1}{2048} \sum_{\beta = 0}^{11} \text{coeff}_\beta\right) \big((z_0 + z_1) + z_2 \zeta\big)^k \big((z_3 + z_4) + z_5 \zeta\big)^m \qquad (0 \le i \le k + m).$$
3. **Scalar block step ($j = 10 \to 0$):** With block alphabet shape $\sigma(u, j) \in \{0, \dots, 5\}$ (`0` at $j=0$; $t+1$ at $j=1$ where $u = 16 \cdot 2^t$; `4` at $2 \le j \le 7$; `5` at $8 \le j \le 10$) and free-entry rate $\alpha(u, j) = \frac{a_{u,j}}{b_{u,j}}$ (`0` at $j=0$; $\frac{u}{u-1}$ at $j \in \{1,2\}$; $\frac{2u-1}{2u-2}$ at $j=3$; $\frac{32u-31}{32u-32}$ at $j=4$; `1` at $j \ge 5$):
   $$\text{row}_{\sigma, k, m}[i] \;:=\; \frac{Z_{\sigma, k, m}[i]\, g^{2(k + m - i)}}{\mathcal{R}_\sigma (16 \mathcal{R}_\sigma)^k (32768 \mathcal{R}_\sigma)^m} \quad (\text{and } 0 \text{ if } \sigma=0, m>0), \qquad
     \text{rad}_j(q, u, k, m) \;:=\; \frac{1}{2^{244}} \left\lceil \sum_{i=0}^{k+m} \text{row}_{\sigma(u,j), k, m}[i] \, R_{j+1}(q, u, i) \right\rceil,$$
   $$M_{j, u, k, n}[i] \;:=\; \max_{0 \le r \le n} \sum_{m=0}^n \text{row}_{\sigma(u,j), k, m}[i] \cdot [\xi^m]\!\left( \left(g^{-1} + 4 g^{-1} \xi\right)^r (1 + \alpha(u, j)\xi)^{n - r} \right),$$
   $$R_j(q, u, k) \;:=\; \left\lceil \sum_{i=0}^q M_{j, u, k, q - k}[i]\, R_{j+1}(q, u, i) \right\rceil \;\in\; \{0, \dots, 2^{244}\}.$$

---

## 3. Equation 2 — TRANSITION (Backward Block Step $V_{j+1} \mapsto V_j$, $j = 10, \dots, 0$)

### 3.1 Complete Counting Procedure for the 60-Bit Rank-Transition Edges $\mathcal{E}(\sigma, \text{role}, k, m)$

1. **Step 1 — Six alphabet shapes and word unpacking (`[FROM THE PAGE]` & `[MY READING]`, `src/Alias29Alphabet.lean:6-36`):**  
   The six shapes $\sigma \in \{0, \dots, 5\}$ carry `(Lean bank name, size R_σ, entry start day s_σ)`:

   | $\sigma$ | `Alias29Alphabet` bank | $\mathcal{R}_\sigma$ | $s_\sigma$ (`start`) | Day maxima $(\text{cap}_0, \text{cap}_1, \text{cap}_2, \text{cap}_3)$ | Blocks using $\sigma$ |
   | :---: | :--- | :---: | :---: | :---: | :--- |
   | `0` | `top` (digit sum `8`) | `255` | `4` | `(7, 7, 7, 7)` | $j = 0$ |
   | `1` | `second` (digit sum `9`) | `255` | `3` | `(6, 6, 6, 6)` | $j = 1,\; u = 16$ |
   | `2` | `second` (digit sum `9`) | `255` | `2` | `(6, 6, 6, 6)` | $j = 1,\; u = 32$ |
   | `3` | `second` (digit sum `9`) | `255` | `1` | `(6, 6, 6, 6)` | $j = 1,\; u = 64$ |
   | `4` | `middle` (digit sum `12`) | `1445` | `0` | `(8, 8, 8, 8)` | $2 \le j \le 7$ |
   | `5` | `last` (digit sum `12`) | `2025` | `0` | `(7, 7, 7, 7)` | $8 \le j \le 10$ |

   From each hexadecimal integer `bank` in `src/Alias29Alphabet.lean`, unpack $\mathcal{R}_\sigma$ four-day words $w_i = (w_{i,0}, w_{i,1}, w_{i,2}, w_{i,3})$ by
   $$w_{i, d} \;:=\; \left\lfloor \frac{\text{bank}}{2^{16 i + 4 d}} \right\rfloor \bmod 16 \qquad (0 \le i < \mathcal{R}_\sigma,\;\; d \in \{0, 1, 2, 3\}), \qquad \text{cap}_d := \max_{0 \le i < \mathcal{R}_\sigma} w_{i, d}.$$

2. **Step 2 — 4D signed box corners, dyadic bin hats, and 15 day windows (`[MY READING]`):**  
   - For every closed box $y = (y_0, y_1, y_2, y_3) \in \prod_{d=0}^3 \{0, \dots, \text{cap}_d\}$, let
     $$\text{mass}(y) \;:=\; \big|\{0 \le i < \mathcal{R}_\sigma : \forall d \in \{0, 1, 2, 3\},\; w_{i, d} \le y_d\}\big|.$$
   - For each $\text{mass} \in \{1, \dots, \mathcal{R}_\sigma\}$ and bin $\beta \in \{0, \dots, 11\}$, define the piecewise-linear dyadic hat
     $$B_\beta(\text{mass}) \;:=\; \max\!\Big(0,\; \min\!\big(4096\,\text{mass} - \lfloor 2048\,\mathcal{R}_\sigma / 2^\beta \rfloor,\;\; \lfloor 4096\,\mathcal{R}_\sigma / 2^\beta \rfloor - 2048\,\text{mass}\big)\Big).$$
   - Whenever $\text{mass}(y) > 0$, accumulate onto all $16$ shifted corners $x = y + \epsilon \in \prod_{d=0}^3 \{0, \dots, \text{cap}_d + 1\}$ ($\epsilon \in \{0, 1\}^4$):
     $$\text{coeff}_\beta(x) \;\mathrel{+}=\; (-1)^{\epsilon_0 + \epsilon_1 + \epsilon_2 + \epsilon_3}\, B_\beta\big(\text{mass}(y)\big) \qquad (\beta = 0, \dots, 11).$$
     Retain only corners $x$ where $\text{coeff}(x) \neq (0, \dots, 0)$ (for example, `top` has `5,268` nonzero corners).
   - At each retained corner $x = (x_0, x_1, x_2, x_3)$, define the four completion flags $\text{full}_d(x) := \mathbf{1}_{x_d = \text{cap}_d + 1} \in \{0, 1\}$ ($d \in \{0, 1, 2, 3\}$) and the $15$ half-open day-window word counts ($0 \le \text{lo} \le \text{hi} \le 4$):
     $$W_x(\text{lo}, \text{hi}) \;:=\; \big|\{0 \le i < \mathcal{R}_\sigma : \forall d \in \{\text{lo}, \dots, \text{hi} - 1\},\; w_{i, d} < x_d\}\big|$$
     *(when $\text{hi} = \text{lo}$ the condition on $d$ is empty, so $W_x(\text{lo}, \text{lo}) = \mathcal{R}_\sigma$ for every $\text{lo} \in \{0, \dots, 4\}$)*.

3. **Step 3 — Role rate table `RATES` and 13-coordinate per-corner profile $\mathrm{profiles}(\sigma, r, \text{mask})$ (`[MY READING]`):**  
   Raw sub-roles are $r \in \{0\}$ for $\sigma < 4$ and $r \in \{0, 1, 2, 3, 4, 5\}$ for $\sigma \in \{4, 5\}$, with per-day rate vectors:
   $$\mathrm{RATES}[0] = (1, 1, 1, 1), \qquad \mathrm{RATES}[1] = (2, 1, 1, 1), \qquad \mathrm{RATES}[2] = (4, 2, 1, 1),$$
   $$\mathrm{RATES}[3] = (0, 4, 2, 1), \qquad \mathrm{RATES}[4] = (0, 0, 4, 2), \qquad \mathrm{RATES}[5] = (0, 0, 0, 4).$$
   Fix $(\sigma, r)$ and an even missed-day bitmask $\text{mask} \in \{0, 2, 4, 6, 8, 10, 12, 14\}$ (bit $0$ and bit $4$ are always $0$; bits $1, 2, 3$ mark missed days). For each retained corner $x$ of shape $\sigma$, initialize $z = (z_0, \dots, z_{12}) \leftarrow (0, \dots, 0)$ and run two loops:
   - **Window loop** over all $15$ pairs $0 \le \text{lo} \le \text{hi} \le 4$: skip $(\text{lo}, \text{hi})$ if:
     1. $\text{lo} > 0$ and $\text{lo} \le s_\sigma$, **or**
     2. $(\text{mask} \ \& \ 2^d) \neq 0$ for any $d \in \{\text{lo}, \dots, \text{hi}\}$, **or**
     3. $\text{hi} < 4$ and $\text{full}_{\text{hi}}(x) = 0$.  
     Otherwise define column $c \in \{0, \dots, 5\}$ and integer multiplier $\mu$:
     $$c \;:=\; 3\,\mathbf{1}_{\text{lo} > 0} + \begin{cases} 1, & \text{hi} = 0, \\ 0, & 1 \le \text{hi} \le 3, \\ 2, & \text{hi} = 4, \end{cases}
       \qquad
       \mu \;:=\; \left\lfloor \frac{\text{base}(\text{lo}, \text{hi})}{2^{\mathbf{1}_{\text{lo} > 0}}} \right\rfloor, \quad
       \text{base}(\text{lo}, \text{hi}) \;:=\; \begin{cases} 2^{\text{lo}}, & \text{hi} = 4, \\ 8 \cdot 2^{\text{lo} - \text{hi}}, & \text{hi} < 4, \end{cases}$$
     add $\mu \cdot W_x(\text{lo}, \text{hi})$ to $z_c$, and if $\text{lo} > 0$ also add $\mu \cdot W_x(\text{lo}, \text{hi}) \cdot \mathrm{RATES}[r][\text{lo} - 1]$ to $z_{c + 3}$.
   - **Entry-day visit/send loop** over $i \in \{s_\sigma, \dots, 3\}$ (empty when $\sigma = 0$ since $s_0 = 4$): set $\text{visit} := 8\mathcal{R}_\sigma \cdot \text{full}_i(x)$ and $\text{send} := 8\,W_x(i, i + 1)$.
     - Unmarked entrant (`rate = 1`): $z_{3 + \mathbf{1}_{i = 0}} \mathrel{+}= \text{visit}$, $\;\;z_{3 + \mathbf{1}_{i < 2}} \mathrel{+}= \text{send}$, $\;\;z_{9 + \mathbf{1}_{i < 2}} \mathrel{+}= \text{send}$.
     - Marked entrant (`rate = RATES[r][i]`): $z_{6 + \mathbf{1}_{i = 0}} \mathrel{+}= \text{visit} \cdot \text{rate}$, $\;\;z_{6 + \mathbf{1}_{i < 2}} \mathrel{+}= \text{send} \cdot \text{rate}$, $\;\;z_{11 + \mathbf{1}_{i < 2}} \mathrel{+}= \text{send} \cdot \text{rate}$.

   Yield $(z, \text{coeff}(x))$ as one element of $\mathrm{profiles}(\sigma, r, \text{mask})$.

4. **Step 4 — Bivariate exit-bin polynomials and mask inclusion-exclusion (`[MY READING]`):**  
   Fix $(\sigma, r)$ and set $l := \mathbf{1}_{r \neq 0} \in \{0, 1\}$. For each $(z, \text{coeff}) \in \mathrm{profiles}(\sigma, r, \text{mask})$, form the single-corner polynomials in formal variables $(X, Y, U)$ ($X^a Y^b U^\beta$ tracks late exits $a$, early exits $b$, and bin $\beta \in \{0, \dots, 15\}$):
   $$B_{z,\text{coeff}}(U) \;:=\; \sum_{\beta=0}^{11} \text{coeff}_\beta\, U^\beta, \qquad
     F_{\text{center}}(X, Y) \;:=\; z_0 X + z_1 Y + z_2,$$
   $$F_{\text{free}}(X, Y, U) \;:=\; \big((z_3 - z_9) + z_9 U\big) X + \big((z_4 - z_{10}) + z_{10} U\big) Y + z_5,$$
   $$F_{\text{mark}}(X, Y, U) \;:=\; \big((z_6 - z_{11}) + z_{11} U\big) X + \big((z_7 - z_{12}) + z_{12} U\big) Y + z_8.$$
   For each $k \in \{0, \dots, 8 - l\}$ and $t \in \{0, \dots, \min(4 - l,\; 8 - k - l)\}$, put $m := t + l \in \{0, \dots, 4\}$ and define for each mask:
   $$P_{\sigma, r, \text{mask}}^{(k, t, l)}(X, Y, U) \;:=\; \sum_{(z, \text{coeff}) \in \mathrm{profiles}(\sigma, r, \text{mask})} B_{z, \text{coeff}}(U)\, F_{\text{center}}(X, Y)^k\, F_{\text{free}}(X, Y, U)^t\, F_{\text{mark}}(X, Y, U)^l.$$
   For every exit pair $(a, b)$ with $a + b \le k + m$ ($i' := k + m - a - b \ge 0$) and every $\beta \in \{0, \dots, 15\}$:
   - **Total coefficient (`mask = 0` only):** $A_{a, b, \beta} := [X^a Y^b U^\beta]\, P_{\sigma, r, 0}^{(k, t, l)}(X, Y, U)$, and $\text{all}_{a, b} := \sum_{\beta = 0}^{15} A_{a, b, \beta}$ (always divisible by $2048$).
   - **Shifted-bin coefficient (inclusion-exclusion over even masks):**
     - If $k = 0$ **or** $i' = 0$: set $Y_{a, b, \beta} := 0$ for all $\beta \in \{0, \dots, 15\}$ (so **all** mass enters $\text{flat}_{a, b} = \text{all}_{a, b}$).
     - If $k > 0$ **and** $i' > 0$:
       $$Y_{a, b, \beta} \;:=\; A_{a, b, \beta} \;+\; \mathbf{1}_{m > 0} \sum_{\text{mask} \in \{2, 4, 6, 8, 10, 12, 14\}} (-1)^{\mathrm{popcount}(\text{mask})} \,[X^a Y^b U^\beta]\, P_{\sigma, r, \text{mask}}^{(k, t, l)}(X, Y, U),$$
       satisfying $0 \le Y_{a, b, \beta} \le A_{a, b, \beta}$.
   - Set $\text{flat}_{a, b} := \text{all}_{a, b} - \sum_{\beta = 0}^{15} Y_{a, b, \beta}$ and form the $17$-entry cumulative integer prefix vector
     $$\widetilde{C}^{(r)}_{\sigma, k, m, a, b} \;:=\; \mathrm{accumulate}\big([\text{flat}_{a, b},\; Y_{a, b, 0},\; Y_{a, b, 1},\; \dots,\; Y_{a, b, 15}]\big) \in \mathbb{N}^{17}.$$

5. **Step 5 — Sub-role folding, rational block-`0` survivor split $\text{start}(i')$, and 60-bit upward rounding (`[FROM THE PAGE]` & `[MY READING]`):**  
   Group raw sub-roles $r$ by $\text{role} := \min(r, 2) \in \{0, 1, 2\}$ (taking the componentwise maximum across $r \in \{2, 3, 4, 5\}$ when $\sigma \ge 4$ and $\text{role} = 2$):
   $$c_\mu \;:=\; \max_{\min(r, 2) = \text{role}} \widetilde{C}^{(r)}_{\sigma, k, m, a, b}[\mu] \qquad (\mu = 0, \dots, 16).$$
   For $\sigma > 0$, set $\text{start}(i') := \{0 : 1\}$. For **block `0` ($\sigma = 0$)**, define the exact rational split weights $\text{start}(i') = \{e_{\text{sh}} : w_{\text{sh}}\}$ for every $i' = k + m - a - b \in \{0, \dots, 8\}$ *(for $i' \ge 3$, these are the unique nonnegative secant weights on $\{s, s+1\}$ solving $w_s + w_{s+1} = 1$ and $w_s 2^s + w_{s+1} 2^{s+1} = 2/i'$, i.e., $w_s = 2 - 2^{1-s}/i'$ and $w_{s+1} = 2^{1-s}/i' - 1$)*:

   | $i' = k + m - a - b$ | Rational split weights $\text{start}(i')$ at $\sigma = 0$ | Secant check $\sum_e w_e 2^e$ |
   | :---: | :--- | :---: |
   | **$i' = 0$** | $\{0 : 1\}$ *(vacuous: $i' = 0 \implies c_{\beta+1} - c_\beta = 0\;\forall \beta$, all mass is flat in $c_0$)* | — |
   | **$i' = 1$** | $\{-4 : 1\}$ | $2^{-4} = 1/16$ |
   | **$i' = 2$** | $\{0 : 1\}$ | $2^0 = 1 = 2/2$ |
   | **$i' = 3$** | $\big\{-1 : \tfrac{2}{3},\;\; 0 : \tfrac{1}{3}\big\}$ | $\tfrac{2}{3}\cdot\tfrac{1}{2} + \tfrac{1}{3}\cdot 1 = \tfrac{2}{3}$ |
   | **$i' = 4$** | $\{-1 : 1,\;\; 0 : 0\}$ *(i.e. $\{-1 : 1\}$)* | $1 \cdot \tfrac{1}{2} = \tfrac{2}{4}$ |
   | **$i' = 5$** | $\big\{-2 : \tfrac{2}{5},\;\; -1 : \tfrac{3}{5}\big\}$ | $\tfrac{2}{5}\cdot\tfrac{1}{4} + \tfrac{3}{5}\cdot\tfrac{1}{2} = \tfrac{2}{5}$ |
   | **$i' = 6$** | $\big\{-2 : \tfrac{2}{3},\;\; -1 : \tfrac{1}{3}\big\}$ | $\tfrac{2}{3}\cdot\tfrac{1}{4} + \tfrac{1}{3}\cdot\tfrac{1}{2} = \tfrac{2}{6}$ |
   | **$i' = 7$** | $\big\{-2 : \tfrac{6}{7},\;\; -1 : \tfrac{1}{7}\big\}$ | $\tfrac{6}{7}\cdot\tfrac{1}{4} + \tfrac{1}{7}\cdot\tfrac{1}{2} = \tfrac{2}{7}$ |
   | **$i' = 8$** | $\{-2 : 1,\;\; -1 : 0\}$ *(i.e. $\{-2 : 1\}$)* | $1 \cdot \tfrac{1}{4} = \tfrac{2}{8}$ |

   Initialize $v = (v_0, v_1, \dots, v_{20}) \leftarrow (c_0, 0, \dots, 0) \in \mathbb{Q}^{21}$ (slot $0$ is flat; slot $5 + d \in \{1, \dots, 20\}$ holds lane shift $d \in \{-4, \dots, 15\}$). For each $\beta \in \{0, \dots, 15\}$ with $c_{\beta + 1} > c_\beta$ and each $(e_{\text{sh}}, w_{\text{sh}}) \in \text{start}(i')$ with $w_{\text{sh}} > 0$, accumulate at lane shift **$d = \beta - m + e_{\text{sh}}$** (slot $5 + \beta - m + e_{\text{sh}}$):
   $$v_{5 + \beta - m + e_{\text{sh}}} \;\mathrel{+}=\; w_{\text{sh}} \cdot (c_{\beta + 1} - c_\beta).$$
   Divide cumulative sums by $\text{den}_{\sigma, k, m} := 2048 \cdot \mathcal{R}_\sigma \cdot (16 \mathcal{R}_\sigma)^k \cdot (32768 \mathcal{R}_\sigma)^m$ to obtain $C_0 \le C_1 \le \dots \le C_{20}$:
   $$C_\nu \;:=\; \frac{1}{\text{den}_{\sigma, k, m}} \sum_{\tau = 0}^{\nu} v_\tau \qquad (\nu = 0, \dots, 20).$$
   Rounding cumulative prefixes upward at **`60` bits** before differencing **`[FROM THE PAGE]`**:
   $$z_\nu \;:=\; \left\lceil 2^{60} \, C_\nu \right\rceil \quad (\nu = 0, \dots, 20), \qquad w_{\text{flat}} := z_0, \qquad w_{-4 + \nu - 1} := z_\nu - z_{\nu - 1} \quad (\nu = 1, \dots, 20), \qquad w_{\text{all}} := z_{20},$$
   retaining all $5{,}863$ edges $e = (a, b, i', w_{\text{flat}}, w_{\text{all}}, \{w_d\}_{d=-4}^{15}) \in \mathcal{E}(\sigma, \text{role}, k, m)$ with $z_{20} > 0$.

### 3.2 Rank Contraction, First Discard, Quota, and Block Update (`TRANSITION`)

Fix $(q, u)$, block $j \in \{0, \dots, 10\}$, and state $s = (k, x, y, h, w)$ with $n = q - k - x - y - h$ (using effective width $u_{\text{eff}} := u$ if $j < 5$ else $16$, since $\alpha(u, j) = 1$ and $\sigma(u, j) \in \{4, 5\}$ are width-independent for $j \ge 5$ **`[DERIVED]`**):

1. **Rank contraction against $V_{j+1}$ (`[DERIVED]` from `Mix.next`, `src/Uniform2754ChainCompactMixRoute.lean:51-52`, & `[MY READING]`):**  
   For arrival count $m \in \{0, \dots, 4\}$, outgoing older count $w'$, and $\text{role} \in \{0, 1, 2\}$, let $s'(e, w') := (k + m - a - b,\; y + b,\; a,\; x,\; w')$:
   $$C_j^{(0)}(k, x, y, m, w', \text{role}) \;:=\; \sum_{e \in \mathcal{E}(\sigma(u_{\text{eff}}, j),\, \text{role},\, k,\, m)} w_{\text{all}}(e)\, V_{j+1}^{(0)}\big(s'(e, w')\big),$$
   $$C_j^{(r)}(k, x, y, m, w', \text{role}) \;:=\; \sum_{e \in \mathcal{E}(\sigma(u_{\text{eff}}, j),\, \text{role},\, k,\, m)} \left( w_{\text{flat}}(e)\, V_{j+1}^{(0)}\big(s'(e, w')\big) + \sum_{d=-4}^{15} w_d(e)\, V_{j+1}^{(\min(48,\, \max(0,\, r + d)))}\big(s'(e, w')\big) \right) \quad (1 \le r \le 48).$$

2. **Selection polynomial and upward first-discard scalar payment (`[FROM THE PAGE]` & `[MY READING]`):**  
   Define $z_{j, u, n, w}[t] := [\xi^t]\big((1 + 2\xi)^w (1 + \alpha(u_{\text{eff}}, j)\xi)^{n - w}\big)$ for $0 \le t \le n$. Whenever $(t, l)$ exceeds the detailed caps ($k + t + l > 8$, $t + l > 4$, or $(q - n) + t > 9$), accumulate at $p_{j+1} + 80$ fractional bits **`[FROM THE PAGE]`**:
   $$D_j(s) \;:=\; \left\lceil 2^{p_{j+1} + 80} \, \rho_n \, g^{2(x + y)} \sum_{l=0}^h \binom{h}{l} 4^l g^{h - l} \sum_{\substack{0 \le t \le n \\ k+t+l > 8 \,\lor\, t+l > 4 \,\lor\, q-n+t > 9}} z_{j, u, n, w}[t]\, \text{rad}_j(q, u_{\text{eff}}, k, t + l) \right\rceil.$$

3. **Block-$3$ quota law, older-count chord, and 20-bit selection multipliers (`[FROM THE PAGE]` & `[MY READING]`):**
   - For $(t, l)$ inside the detailed caps ($0 \le t \le \min(n,\, 4 \cdot \mathbf{1}_{j > 0},\, 8 - k,\, 9 - q + n)$ and $0 \le l \le \min(h,\, 4 - t,\, 8 - k - t)$, with $m := t + l$, $\text{rem} := h - l$, $M := \min(q, 9) - k - x - y - m$), set raw offer pairs $(\text{role}, \mu_{\text{raw}})$:
     - if $(t, l) = (1, 0)$: pair $\big(0,\; (n - w)\alpha(u_{\text{eff}}, j)\rho_1\big)$, plus $\big(1,\; w\,\alpha(u_{\text{eff}}, j)\rho_1\big)$ when $w > 0$ **`[MY READING]`** *(for a single older entrant, day-$0$'s factor $2$ is carried by $\mathrm{RATES}[1] = (2, 1, 1, 1)$ in $\text{role} = 1$ rather than by $z_{j,u,n,w}[1]$)*;
     - otherwise: single pair $\big(2 \cdot \mathbf{1}_{l = 1},\; z_{j, u, n, w}[t]\, \binom{h}{l}\, \rho_m \cdot 4^{l \cdot \mathbf{1}_{l \ge 2}}\big)$ **`[MY READING]`**.
   - **Older-count chord ($3 \le j \le 9$ inclusive; NO chord at $j \in \{0, 1, 2, 10\}$, `[MY READING]`):** if $3 \le j \le 9$ and $0 < \text{rem} < M$, split $(\text{role}, \mu_{\text{raw}})$ into two chord endpoints $(w' = 0,\; \mu_{\text{raw}} \frac{M - \text{rem}}{M})$ and $(w' = M,\; \mu_{\text{raw}} \frac{\text{rem}}{M})$; otherwise (including **all** transitions at $j = 10$ into the guard $j = 11$) keep $(w' = \text{rem},\; \mu_{\text{raw}})$. Denote the resulting list of triples by $\mathcal{O}_j(s, t, l)$ *(alternative if reading without chord interpolation: evaluate directly at $w' = \text{rem}$ for all $j$, which greatly enlarges the reachable $w$ state space)*.
   - **Quota shift mixture $\Lambda_j(q, u, \text{seen}) = (\lambda_0, \lambda_1, \lambda_2, \lambda_3)$ (`[MY READING]`):** for $j \neq 3$ (or $q < 2$), $\Lambda_j = (1, 0, 0, 0)$. At $j = 3$ with $\text{seen} := \min(q, k + x + y + h + w + t)$, set $\text{cap} = \lfloor q/2 \rfloor$, $b_0 = \min(\text{cap}, \max(1, \lfloor \text{seen}/2 \rfloor))$, $\eta = \frac{1}{16(u - 1)\gamma}$, $v_{-1} = 1$, and for $a \in \{0, 1, 2, 3\}$ set $v_a = 0$ if $a = 3 \lor q - 2 - 2a < 2$ else $v_{a-1} \binom{q - 2 - 2a}{2} \frac{\eta}{a + 1}$, $\text{pay}_a = \min(1, v_{a-1}) - \min(1, v_a)$, $\tau_a = \text{cap}$ if $a = 3$ else $\min(\text{cap}, b_0 + a)$, and distribute $\text{pay}_a$ by linear chord across $2^\delta$ at $\chi_a := \frac{16 q}{q + 30 \tau_a} \in [1, 8]$ ($\delta \in \{0,1\}$ with weights $(2 - \chi_a,\; \chi_a - 1)$ if $\chi_a \le 2$; $\{1,2\}$ with weights $(\frac{4 - \chi_a}{2},\; \frac{\chi_a - 2}{2})$ if $2 < \chi_a \le 4$; $\{2,3\}$ with weights $(\frac{8 - \chi_a}{4},\; \frac{\chi_a - 4}{4})$ if $4 < \chi_a \le 8$). Across the $40$ Product band cells $\mathcal{B}$, all $\sum_{(q,u)\in\mathcal{B}} (q + 1) = 718$ quota vectors $\Lambda_3(q, u, \text{seen})$ ($\text{seen} \in \{0, \dots, q\}$) are nonnegative and sum to $1$.

4. **Combined block update with single upward rounding from $p_{j+1} + 80$ to $p_j$ (`(p_{j+1} + 80) - p_j = 68` bits, `[FROM THE PAGE]` & `[DERIVED]`):**  
   With $\Phi_\delta(0) := 0$ and $\Phi_\delta(r) := \min(48, r + \delta)$ for $1 \le r \le 48$:
   $$\mathbf{\text{(TRANSITION)}} \qquad
     V_j^{(r)}(s) \;=\; \left\lceil \frac{1}{2^{68}} \left( D_j(s) \;+\; \sum_{(t, l)} \sum_{(\text{role}, w', \mu) \in \mathcal{O}_j(s, t, l)} \sum_{\delta = 0}^3 \left\lceil 2^{20} \mu \, \lambda_\delta \right\rceil C_j^{(\Phi_\delta(r))}(k, x, y, t + l, w', \text{role}) \right) \right\rceil.$$

---

## 4. Equation 3 — TERMINAL (Root Contraction and the Six Ledger Totals at $K = 5713$)

### 4.1 Per-Cell Dimensionless Outputs $(E(q, u), M_0(q, u))$

1. **On the $40$ Product band cells $(q, u) \in \mathcal{B}$ (`[FROM THE PAGE]` & `[DERIVED]`):**  
   With binomial root weights $p_{q, u}(k) := \binom{q}{k} \frac{(u - 1)^{q - k}}{u^q}$ ($k = 1, \dots, q$; $k = 0$ has zero price), $p_0 = 172$, and width lane-interpolation weights $(t_{16}, 1 - \omega_{16}, \omega_{16}) = (16, 1, 0)$ at $u = 16$ and $(t_{32}, 1 - \omega_{32}, \omega_{32}) = \big(16, \frac{15}{82}, \frac{67}{82}\big)$ at $u = 32$ **`[FROM THE PAGE]`** — derived from the threshold ratio $\frac{(C/U(1))\cdot 32}{(C/U(0))\cdot 16} = \frac{2 \cdot 745}{820} = \frac{149}{82} = \frac{15}{82}\cdot 2^{16-16} + \frac{67}{82}\cdot 2^{17-16}$ **`[DERIVED]`** (and $(t_{64}, 1-\omega_{64}, \omega_{64}) = (17, \frac{83}{414}, \frac{331}{414})$ from $\frac{4\cdot 745}{828} = \frac{745}{207}$ if `--all-cells` is evaluated at $u = 64$ **`[DERIVED]`**):
   $$\mathbf{\text{(TERMINAL — Cell)}} \qquad
   \begin{aligned}
     M_0(q, u) &\;=\; \sum_{k=1}^{\min(q, 8)} \frac{p_{q, u}(k)}{\rho_{q - k} \cdot 2^{172}}\, V_0^{(0)}(k, 0, 0, 0, 0) \;+\; \sum_{k=9}^q p_{q, u}(k)\, \frac{R_0(q, u, k)}{2^{244}}, \\
     E(q, u) &\;=\; \sum_{k=1}^{\min(q, 8)} \frac{p_{q, u}(k)}{\rho_{q - k} \cdot 2^{172}}\, \Big( (1 - \omega_u)\, V_0^{(t_u)}(k, 0, 0, 0, 0) + \omega_u\, V_0^{(t_u + 1)}(k, 0, 0, 0, 0) \Big) \;+\; \sum_{k=9}^q p_{q, u}(k)\, \frac{R_0(q, u, k)}{2^{244}}
   \end{aligned}$$
   *(exact rational arithmetic, no $2^{-20}$ rounding **`[FROM THE PAGE]`**; dividing out $\rho_{q-k}$ at the root and scalar fallback for $k > 8$ **`[MY READING]`**, matching `src/Uniform2754ChainDetailedReceipt.lean:32`)*.

2. **On the $44$ Aligned exterior cells $(q, u) \in \mathcal{A}$ (`[FROM THE PAGE]`):**  
   From the $160$-bit fields $v_k(q, u) := \lfloor \text{Mean.pack}(u, q) / 2^{160 k} \rfloor \bmod 2^{160}$ ($k = 0, \dots, q$; `src/Uniform2754ChainDetailedMeanMatch.lean:25-34`, `src/Uniform2754ChainDetailedSum.lean:23-38`):
   $$D(q, u) \;:=\; \frac{1}{u^q \cdot 2^{244}} \sum_{k=0}^q \binom{q}{k} (u - 1)^{q - k} v_k(q, u), \qquad \big(E(q, u),\, M_0(q, u)\big) \;:=\; \big(D(q, u),\, D(q, u)\big).$$

### 4.2 Terminal Ledger Functional: The Six Published Totals and $(L, M)$

Let $t(16)=0, t(32)=1, t(64)=2$. Summing $W(t(u), q)\, E(q, u)$ and $W(t(u), q)\, M_0(q, u)$ **in exact rational arithmetic** and rounding each subtotal upward to $10^{-9}$ scaled $\mu\text{G}$ **after** summation **`[FROM THE PAGE]`** yields the six published ordinary-grid totals:

$$\mathbf{\text{(TERMINAL — Six Totals)}} \qquad
\begin{aligned}
  S_{\text{prod}, E} &\;=\; 10^{-9}\!\left\lceil 10^9 \!\sum_{(q, u) \in \mathcal{B}} W(t(u), q)\, E(q, u) \right\rceil \;=\; \mathbf{9057.225203863}, &
  S_{\text{prod}, M} &\;=\; 10^{-9}\!\left\lceil 10^9 \!\sum_{(q, u) \in \mathcal{B}} W(t(u), q)\, M_0(q, u) \right\rceil \;=\; \mathbf{27802.602123923}, \\
  S_{\text{aln}, E} &\;=\; 10^{-9}\!\left\lceil 10^9 \!\sum_{(q, u) \in \mathcal{A}} W(t(u), q)\, D(q, u) \right\rceil \;=\; \mathbf{133.733789496}, &
  S_{\text{aln}, M} &\;=\; 10^{-9}\!\left\lceil 10^9 \!\sum_{(q, u) \in \mathcal{A}} W(t(u), q)\, D(q, u) \right\rceil \;=\; \mathbf{133.733789496}, \\
  S_{\text{ord}, E} &\;=\; 10^{-9}\!\left\lceil 10^9 \!\sum_{(q, u) \in \mathcal{G}} W(t(u), q)\, E(q, u) \right\rceil \;=\; \mathbf{9190.958993358}, &
  S_{\text{ord}, M} &\;=\; 10^{-9}\!\left\lceil 10^9 \!\sum_{(q, u) \in \mathcal{G}} W(t(u), q)\, M_0(q, u) \right\rceil \;=\; \mathbf{27936.335913419}.
\end{aligned}$$

Adding the common low-and-deep shift $M_1 := f \cdot \frac{2786815191}{10^6} + s \cdot \ell$ (`src/Uniform2754PairedLowComplete.lean:52`) once to each exact unrounded ordinary total yields the candidate ledger's Excess and Mean totals **`[FROM THE PAGE]`**:
$$L \;=\; \sum_{(q, u) \in \mathcal{G}} W(t(u), q)\, E(q, u) \;+\; f \cdot \frac{2786815191}{10^6} \;+\; s \cdot \ell, \qquad
  M \;=\; \sum_{(q, u) \in \mathcal{G}} W(t(u), q)\, M_0(q, u) \;+\; f \cdot \frac{2786815191}{10^6} \;+\; s \cdot \ell,$$
where $\ell = F + 0.123 + Y + C + G + E + 9.199$ is the raw small deep receipt (`src/Uniform2752Receipt.lean:40-63`, `docs/reduction/CandidateObligations.md` Item 2) feeding the window budget tests $M/s \le 40000$, $B + P \le 3200$, and $L + z + B + P \le 22451$ (`src/Uniform2752WindowBudget.lean:47-55`) **`[DERIVED]`**.

---

## 5. Exact Serialization of Digests and Independent Regeneration Check

Every SHA-256 digest below hashes UTF-8 / ASCII text with no header, single ASCII spaces (`0x20`) between fields, base-10 integers (or reduced fractions `num/den`, integer `num` if `den = 1`), and one trailing `\n` (`0x0a`) at the end of every line including the last:

1. **`2,204` exact unmarked survivor polynomials** (SHA-256 `84227267bb6b98f5e797cc4e96b24f8b17296cd3182a81201e7c391e1e3692c0`):  
   Iterate in lexicographic order over $(\sigma, k, m)$ with $\sigma \in \{0, \dots, 5\}$, $k \in \{0, \dots, 28\}$, and $m \in \{0\}$ (if $\sigma = 0$; $29$ rows) or $m \in \{0, \dots, 28 - k\}$ (if $\sigma \in \{1, \dots, 5\}$; $5 \times 435 = 2{,}175$ rows, total $2{,}204$ rows). Emit `k + m + 4` decimal integers per line:
   ```text
   σ k m Z[0] Z[1] ... Z[k+m]
   ```
2. **`5,863` folded 60-bit rank-transition rows** (SHA-256 `8a02db9e80e6369b09743f708e951e518612ceeb1beda49cbaaa9c862b553056`):  
   Iterate in lexicographic order over $(\sigma, \text{role}, k, m, a, b)$ across all tuples with $z_{20} > 0$ ($\sigma \in \{0, \dots, 5\}$, $\text{role} \in \{0\}$ if $\sigma < 4$ else $\{0, 1, 2\}$, $0 \le k \le 8$, $0 \le m \le \min(4, 8 - k)$, $a + b \le k + m$). Emit **`27` decimal integers per line** (`6` key integers followed by the `21` differenced weights `w_flat, w_{-4}, w_{-3}, ..., w_{15}`; note `w_all = z_{20}` is their sum and is **not** a 28th column):
   ```text
   σ role k m a b w_flat w_-4 w_-3 w_-2 w_-1 w_0 w_1 w_2 w_3 w_4 w_5 w_6 w_7 w_8 w_9 w_10 w_11 w_12 w_13 w_14 w_15
   ```
3. **`40` selected `Product ALL` rows** (`13,743` bytes, SHA-256 `48ce97c8f19cf7dac3ed8858c6c1cec7637ed0bf68e5ae46e67c020a2a25ce5e`):  
   Iterate in lexicographic order over $(q, u) \in \mathcal{B}$ (`(6, 16), (7, 16), (8, 16), (9, 16), (9, 32), ..., (26, 16), (26, 32), (27, 16)`). Emit `4` tokens per line:
   ```text
   q u E M0
   ```

An independent pure-Python implementation of Equations 1–3 above (reading only `src/Alias29Alphabet.lean`, `src/Alias29ContactsRanks.lean`, and `src/Alias29Pooled.lean`, with no C++/GMP code and no imports from `docs/reduction/scripts/`) regenerates all three digests above and both published `Product ALL` subtotals to the last digit:
$$\left\lceil 10^9 \sum_{(q,u) \in \mathcal{B}} W \cdot E \right\rceil = 9{,}057{,}225{,}203{,}863 \;\;(\mathbf{9057.225203863}\;\mu\text{G}), \qquad
  \left\lceil 10^9 \sum_{(q,u) \in \mathcal{B}} W \cdot M_0 \right\rceil = 27{,}802{,}602{,}123{,}923 \;\;(\mathbf{27802.602123923}\;\mu\text{G}).$$

---

## 6. Worked Examples: Rank Row `(0, 0, 1, 0)` (and `i' = 3`) and Product Cell `(q = 6, u = 16)`

### 6.1 Worked Rank-Transition Tuple $(\sigma, \text{role}, k, m) = (0, 0, 1, 0)$ (and $(0, 0, 3, 0, 0, 0)$)

1. **Setup for $(\sigma, \text{role}, k, m) = (0, 0, 1, 0)$:**  
   Shape $\sigma = 0$ (`top`, $\mathcal{R}_0 = 255$, $s_0 = 4$, $\text{cap} = (7, 7, 7, 7)$) has `5,268` nonzero corners (`939` distinct `(z_0, z_1, z_2)` triples) and normalization denominator
   $$\text{den}_{0, 1, 0} \;=\; 2048 \cdot 255 \cdot (16 \cdot 255)^1 \cdot (32768 \cdot 255)^0 \;=\; 2{,}130{,}739{,}200.$$
   Because $s_0 = 4$, every window with $\text{lo} > 0$ satisfies $\text{lo} \le s_0$ and is skipped, and the entry-day loop $i \in \{4, \dots, 3\}$ is empty. Only the five $\text{lo} = 0$ windows contribute: $(0, 0)$ adds $8 \cdot 255 \cdot \text{full}_0(x)$ to $z_1$ (whose signed corner sum cancels to $0$ across all corners with $x_0 = 8$); $(0, \text{hi})$ for $\text{hi} \in \{1, 2, 3\}$ adds $(8 / 2^{\text{hi}}) W_x(0, \text{hi}) \text{full}_{\text{hi}}(x)$ to $z_0$; and $(0, 4)$ adds $W_x(0, 4)$ to $z_2$. Since $m = 0$, only $\text{mask} = 0$ contributes (`mask > 0` requires $m > 0$). Summing $\text{coeff}_\beta(x)\, z_c(x)$ ($\beta = 0, \dots, 11$) over all `5,268` corners gives:
   - $(a, b) = (1, 0)$ ($z_0$, $i' = 0$): $A_{1, 0, 0..11} = [0,\; 5120,\; 5663744,\; 7277568,\; 1998976,\; 387264,\; 123584,\; 0,\; 0,\; 0,\; 0,\; 0]$, sum $\text{all}_{1, 0} = 15{,}456{,}256 = 2048 \times 7547$;
   - $(a, b) = (0, 1)$ ($z_1$, $i' = 0$): $A_{0, 1, 0..11} = [0, \dots, 0]$, $\text{all}_{0, 1} = 0$ (omitted);
   - $(a, b) = (0, 0)$ ($z_2$, $i' = 1$): $A_{0, 0, 0..11} = [0,\; 0,\; 0,\; 0,\; 0,\; 3072,\; 469120,\; 630320,\; 87376,\; 0,\; 0,\; 0]$, sum $\text{all}_{0, 0} = 1{,}189{,}888 = 2048 \times 581$.  
   Hence the unmarked survivor row is `0 1 0 7547 581` ($Z_{0, 1, 0} = [7547, 581]$).

2. **Edge 1 — $(a, b) = (0, 0)$, $i' = 1$:**  
   Since $k = 1 > 0$ and $i' = 1 > 0$ (with $m = 0$), $Y_{0, 0, \beta} = A_{0, 0, \beta}$ and $\text{flat}_{0, 0} = 0$, giving
   $$c_{0..16} = [0, 0, 0, 0, 0, 0,\; 3072,\; 472192,\; 1102512,\; 1189888, \dots, 1189888].$$
   Because $\sigma = 0$ and $i' = 1$, $\text{start}(1) = \{-4 : 1\}$, so active bins $\beta \in \{5, 6, 7, 8\}$ map to lane shifts $d = \beta - 0 - 4 \in \{1, 2, 3, 4\}$ (slots $5 + d \in \{6, 7, 8, 9\}$ of $v_0 \dots v_{20}$):
   - $C_0 = \dots = C_5 = 0 \implies z_0 = \dots = z_5 = 0$;
   - $C_6 = \frac{3072}{2130739200} \implies z_6 = \lceil 2^{60} C_6 \rceil = 1{,}662{,}228{,}236{,}170$;
   - $C_7 = \frac{472192}{2130739200} \implies z_7 = \lceil 2^{60} C_7 \rceil = 255{,}498{,}331{,}801{,}150$;
   - $C_8 = \frac{1102512}{2130739200} \implies z_8 = \lceil 2^{60} C_8 \rceil = 596{,}558{,}130{,}571{,}355$;
   - $C_9 = \dots = C_{20} = \frac{1189888}{2130739200} \implies z_9 = \dots = z_{20} = 643{,}836{,}403{,}476{,}142$.  
   Differencing gives $w_{\text{flat}} = 0$, $w_1 = 1{,}662{,}228{,}236{,}170$, $w_2 = 253{,}836{,}103{,}564{,}980$, $w_3 = 341{,}059{,}798{,}770{,}205$, $w_4 = 47{,}278{,}272{,}904{,}787$, $w_{\text{all}} = 643{,}836{,}403{,}476{,}142$ (all other $w_d = 0$), serialized as:
   ```text
   0 0 1 0 0 0 0 0 0 0 0 0 1662228236170 253836103564980 341059798770205 47278272904787 0 0 0 0 0 0 0 0 0 0 0
   ```

3. **Edge 2 — $(a, b) = (1, 0)$, $i' = 0$:**  
   Because $i' = 0$, Step 4 sets $Y_{1, 0, \beta} = 0$ for all $\beta$ and puts **all** mass into $\text{flat}_{1, 0} = \text{all}_{1, 0} = 15{,}456{,}256$:
   $$C_0 = C_1 = \dots = C_{20} = \frac{15{,}456{,}256}{2{,}130{,}739{,}200} = \frac{7547}{1{,}040{,}400}, \qquad z_0 = \dots = z_{20} = \left\lceil 2^{60} \cdot \frac{7547}{1{,}040{,}400} \right\rceil = 8{,}363{,}224{,}332{,}245{,}170,$$
   giving $w_{\text{flat}} = w_{\text{all}} = 8{,}363{,}224{,}332{,}245{,}170$ and $w_d = 0$ for all $d \in \{-4, \dots, 15\}$, serialized as:
   ```text
   0 0 1 0 1 0 8363224332245170 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
   ```

4. **Check on $i' = 3$ split — $(\sigma, \text{role}, k, m, a, b) = (0, 0, 3, 0, 0, 0)$:**  
   Here $\text{den}_{0, 3, 0} = 2048 \cdot 255 \cdot (16 \cdot 255)^3 = 35{,}469{,}137{,}018{,}880{,}000$ and $\sum_x \text{coeff}_\beta(x)\, z_2(x)^3$ for $\beta = 0 \dots 8$ equals
   $$[41104785408,\; 905774401536,\; 1020363512832,\; 269583034368,\; 30867573504,\; 2087410560,\; 116428288,\; 4166192,\; 87376]$$
   ($0$ for $\beta \ge 9$). Applying $\text{start}(3) = \{-1 : \frac{2}{3},\; 0 : \frac{1}{3}\}$ splits each bin $\beta$ across $d = \beta - 1$ ($\frac{2}{3}$) and $d = \beta$ ($\frac{1}{3}$), producing $w_{\text{flat}} = 0$, $w_{\text{all}} = 73{,}782{,}966{,}190{,}521$, and nonzero shifts $d \in \{-1, \dots, 8\}$:
   $$[w_{-1}, \dots, w_8] = [890738541020,\; 20073452981660,\; 31925265590434,\; 16897462064021,\; 3589823795001,\; 379683425560,\; 25140033489,\; 1351778605,\; 47034015,\; 946716].$$

---

### 6.2 Fully Worked Derivation of Product Cell $(q = 6, u = 16)$

At $(q, u) = (6, 16)$ ($t = 0$), $\frac{C}{U(0)} = \frac{45261313176607842947028283499}{945851823520849811788798258883730477639770507812500}$. From the $6$ root states $(k, 0, 0, 0, 0)$ ($k = 1, \dots, 6$) at $j = 0$, the backward DP visits **$3{,}030$ reachable states** across $j = 0 \dots 11$, with per-block counts:
$$(|S_0|, \dots, |S_{11}|) \;=\; (6,\; 77,\; 182,\; 378,\; 287,\; 287,\; 287,\; 287,\; 287,\; 287,\; 287,\; 378)$$
(note the jump from `287` endpoint-only states at $j = 10$ to `378` states at $j = 11$, including `91` interior-$w$ guard states with $0 < w < 6 - k - x - y - h$).

1. **Scalar fallback table $R_j(6, 16, k)$ ($244$-bit integers, used whenever $t + l \in \{5, 6\}$ at $j \ge 1$):**

   | $j$ | $k = 0$ | $k = 1$ | $k = 2$ | $k = 3$ | $k = 4$ | $k = 5$ | $k = 6$ |
   | --: | --: | --: | --: | --: | --: | --: | --: |
   | `11` | `241165107078160453521485019063222176907713977886637480814850489303938` | `78651248327389469205850039271284145280558261951761606347165107067740117` | `2114407541756652037150061650395837038852334757820404333472157110587676436` | `5637555746406170187525239478201730070186237775879675265960848999390520500` | $2^{244}$ | $2^{244}$ | $2^{244}$ |
   | `10` | `32147722634351021904240298979232878158505299204324058602883197412` | `58019534619152023671865999468643873995774831044681574564421725323319` | `2890298521476161679856944110577118552691713108253958131256589716061211` | `15808726921889042080930567096112137966494116673843479948827223680182558` | `45864219259241623345586172777514944271454798729740842169798249643899385` | `102562936959038270785028366268015780039853702761199911147607241574478044` | `199906250162443103505317339845079256106717832753211989500553193137660767` |
   | `9` | `27834578261104553290102183054597506238754813874844598451007695` | `55876901618808566645925335962952879273422932112706789784205458375` | `2992234920732796462924695627645062963135669654695719756004078637702` | `18863684897717316293041756885489932993680396322513758784556825545693` | `60110505631224122873238682011856522388542378339357261907217245657106` | `143817363206602847626769435783499484365685222663965181025711019300104` | `295458566583433945016391956415310403897692726083921420901095561541273` |
   | `8` | `27497407685648590233686563771238902484811983379110474498086` | `56107358449097603055605692176344939187392294747519601211098064` | `3024916627770357783563921620088973612396470479450259935434865842` | `19455165287154508989555277869617366193725067864030519459592994549` | `63126694123601056786182313536788535535905349627963510506411566905` | `153371218257814917256913902227392295846332687602456055936815636413` | `319354933957586310623579969871423793113337793858107561422483566277` |
   | `7` | `26771562241003486258082829071989115722327131004525122387` | `51866128997810676258782544513960783031861519521433618886924` | `2801253354754120446597521734328884667882419080159361780613156` | `18805442859645197140832617060362273919575668086586031419636700` | `62118017513865517951378162886942025328566689962145475535562764` | `152416622529154197936675951566461800571005969498943492870881739` | `319469774156186184448843235473027263372713455880862459467198986` |
   | `6` | `24772778758191945296329742174546759758798877008579647` | `48042890025461335629614849140729863852441921604663500181` | `2595203130015542334169931587262319408297346401577558964346` | `17470193377404233502317001901181904307947046842691784604757` | `57961796225887201291907449152272435805416021891941321606091` | `142800370201082699553192024659655597630414023180675822330442` | `300409378613529142054171110462747955022824702142172390082798` |
   | `5` | `22948489023072963129037843393180421641556667055212` | `44507968741716937953164314861465510302928817850765251` | `2404322216700621428978423839197187497291224530743458509` | `16188391264876234640998911726333203301055606175647028462` | `53725861287690727588632493623405542382786705305342182444` | `132406582491005216900757428755332761438303749108260559847` | `278631054060694397057940450856528537727265275983207521578` |
   | `4` | `21260219855650350476129079824787643333534549206` | `41233977140882865933391977156904762322598348916356` | `2227823454479447963535464986902362045598062201200741` | `14999068716288098137903765739399908269149493370178625` | `49777959740114618249941569069383747503829698717286409` | `122677125580757222312317849544650054589630698118564364` | `258158029138664208882438725387623299292137663968033211` |
   | `3` | `19697428960330982963485711990819956574470919` | `38204470584866956175897839838580451463533366753` | `2069104580443490287381285136530149571947992720666` | `13914090742220950621060369212267572889299032455528` | `46150272412447851132644642043690018327938741994586` | `113698204448572502011502783712783349339140826037978` | `239198859358973898264225109290224265820780642385801` |
   | `2` | `18265319756694823822699489179841377198576` | `35443546182380372616575602275696465700650886` | `1924782830820155386562324620836635627868407062` | `12931787241215715564861533133576066755451007429` | `42867551404916007368815788187680628497769789405` | `105569989563713840761364480220739028516052573169` | `222024737407956523347251372412854388397940123788` |
   | `1` | `0` | `17254611997805172441586586693048591941088` | `1882257776437821467810745294534786228282243` | `12448407130194358242157964812063569290600558` | `40937533284111615403791311842812301639963818` | `100537915616066473366284804054685219900468547` | `211314017803884786216903372123243859386979767` |
   | `0` | `0` | `9635649337490201065515000834930057592` | `1264336132800623201164158902142732625350` | `10196700369304126982249766456853790987842` | `35813471595828699563555614734023036824622` | `90827505494014531487010158187396405637746` | `194590869125979989063213752311718981471160` |

2. **Worked interior-$w$ guard state $V_{11}(1, 0, 0, 0, 1)$ and $j = 10$ checkpoint $V_{10}(1, 0, 0, 1, 0)$:**  
   At $j = 10$, state $s = (1, 0, 0, 1, 0)$ ($n = 4$) with $(t, l) = (0, 0)$ gives $\text{rem} = 1, M = 5$, and because $j = 10$ has no chord, it queries the interior-$w$ guard state $s' = (1, 0, 0, 0, 1)$ at $j = 11$:
   - For $s' = (1, 0, 0, 0, 1)$ ($n = 5$, $h = 0$, $w = 1$): one step with $P_0 = 480$ and four steps with $P_{1..4} = 240$ ($B = 79{,}872$, $B^5 = 3{,}250{,}669{,}351{,}969{,}611{,}822{,}661{,}632$) give
     $$\widetilde{L}_{5, 0, 1} = [3192473023818488654856192,\; 57788244944786282250240,\; 406679300301599539200,\; 1401527440244736000,\; 2378595041280000].$$
   - Contracting $\widetilde{L}_{5, 0, 1}$ against $G_6[1, 0..4, 0]$ and $G_6[1, 0..4, 16]$ ($\theta_{6, 1, 16} = \frac{1592490884034925016470247325820694107783168}{709388867640637358841598694162797858229827880859375}$) and dividing upward by $2^{204} \cdot 79872^5$ yields:
     $$V_{11}^{(0)}(1, 0, 0, 0, 1) = 2{,}850{,}082{,}920, \qquad V_{11}^{(16)}(1, 0, 0, 0, 1) = 2{,}850{,}080{,}452.$$
   - At $j = 10$ ($\sigma = 5$, $\alpha(16, 10) = 1$, $p_{11} + 80 = 120$), evaluating Equation 2 on $s = (1, 0, 0, 1, 0)$ ($n = 4$, $z_{10, 16, 4, 0} = [1, 4, 6, 4, 1]$) has one first-discard term $(t, l) = (4, 1)$ ($m = 5 > 4$, $\text{rad}_{10}(6, 16, 1, 5) = \frac{85179462084376244336642326774768540091959780055316700735826}{2^{244}} = \frac{42589731042188122168321163387384270045979890027658350367913}{2^{243}}$),
     $$D_{10}(1, 0, 0, 1, 0) \;=\; \left\lceil 2^{120} \cdot \left(\tfrac{40}{39}\right)^4 \cdot 4 \cdot \text{rad}_{10}(6, 16, 1, 5) \right\rceil \;=\; 17{,}727{,}886{,}368{,}735{,}727{,}990{,}610,$$
     and nine detailed $(t, l)$ terms ($t + l \le 4$, $\Lambda_{10} = (1, 0, 0, 0)$, no chord at $j = 10$ so $w' = 1 - l$):

     | $(t, l)$ | $m$ | $\text{role}$ | $w'$ | $\mu$ | $\lceil 2^{20} \mu \rceil$ | $C_{10}^{(0)}(1, 0, 0, m, w', \text{role})$ | $C_{10}^{(16)}(1, 0, 0, m, w', \text{role})$ |
     | :-: | :-: | :-: | :-: | :-: | --: | --: | --: |
     | `(0, 0)` | `0` | `0` | `1` | $1$ | `1048576` | `656695168939299043709128` | `656517332486063297827016` |
     | `(0, 1)` | `1` | `2` | `0` | $40/39$ | `1075463` | `278578374751061292680196` | `278577247013848564473384` |
     | `(1, 0)` | `1` | `0` | `1` | $160/39$ | `4301851` | `123619643331173400831298` | `123619128897875856208306` |
     | `(1, 1)` | `2` | `2` | `0` | $6400/1521$ | `4412155` | `5888770609734977462620` | `5888767572208933733811` |
     | `(2, 0)` | `2` | `0` | `1` | $3200/507$ | `6618232` | `2809362511651810574301` | `2809361110330344917227` |
     | `(2, 1)` | `3` | `2` | `0` | $128000/19773$ | `6787930` | `65600851168893240634` | `65600843283826097520` |
     | `(3, 0)` | `3` | `0` | `1` | $256000/59319$ | `4525287` | `31799556368238588638` | `31799552744049163141` |
     | `(3, 1)` | `4` | `2` | `0` | $10240000/2313441$ | `4641320` | `534120570951260968` | `534120551680101632` |
     | `(4, 0)` | `4` | `0` | `1` | $2560000/2313441$ | `1160330` | `262690704222019800` | `262690695223128487` |

     Adding $D_{10}(1, 0, 0, 1, 0)$ to $\sum \lceil 2^{20}\mu \rceil C_{10}^{(r)}$ and dividing upward by $2^{68}$ gives:
     $$V_{10}^{(0)}(1, 0, 0, 1, 0) = 5{,}302{,}954{,}777, \qquad V_{10}^{(16)}(1, 0, 0, 1, 0) = 5{,}302{,}311{,}291.$$

3. **Worked root transition at $j = 0$, $s = (1, 0, 0, 0, 0)$ (using the $(0, 0, 1, 0)$ edges of §6.1):**  
   At $j = 0$ ($\sigma = 0$), $\text{rad}_0(6, 16, 1, t) = 0$ for all $t > 0$, so $D_0(1, 0, 0, 0, 0) = 0$, and $t_{\max} = l_{\max} = 0$ leaves only $(t, l) = (0, 0)$ ($m = 0$, $\text{role} = 0$, $w' = 0$, $\mu = 1$, $\lceil 2^{20}\mu \rceil = 2^{20} = 1{,}048{,}576$). At $j = 1$, the two successor states have $V_1^{(0)}(1, 0, 0, 0, 0) = 21{,}786{,}668{,}618{,}534$, $V_1^{(0)}(0, 0, 1, 0, 0) = 0$, and
   $$\big[V_1^{(17)},\; V_1^{(18)},\; V_1^{(19)},\; V_1^{(20)}\big](1, 0, 0, 0, 0) \;=\; [387893332083,\; 262929798292,\; 182005218151,\; 131583749373].$$
   Contracting with the two edges of $\mathcal{E}(0, 0, 1, 0)$ from §6.1 gives
   $$C_0^{(0)} = 643836403476142 \times 21786668618534 + 8363224332245170 \times 0 = 14{,}027{,}050{,}367{,}083{,}457{,}662{,}568{,}015{,}828,$$
   $$C_0^{(16)} = \sum_{d=1}^4 w_d\, V_1^{(16 + d)}(1, 0, 0, 0, 0) = 135{,}681{,}558{,}249{,}176{,}954{,}520{,}995{,}776,$$
   and dividing $2^{20} C_0^{(r)}$ upward by $2^{68}$ (i.e. $\lceil C_0^{(r)} / 2^{48} \rceil$) yields the $k = 1$ root row:
   $$V_0^{(0)}(1, 0, 0, 0, 0) = 49{,}834{,}093{,}712{,}361, \qquad V_0^{(16)}(1, 0, 0, 0, 0) = 482{,}037{,}727{,}953.$$

4. **Root contraction at $j = 0$ and exact cell output $(E(6, 16), M_0(6, 16))$:**  
   At $u = 16$ ($t_{16} = 16, \omega_{16} = 0$, $p_0 = 172$, $q = 6 \le 8$), the six root vectors at $j = 0$ and their binomial weights $p_{6, 16}(k) = \binom{6}{k} 15^{6-k} / 16^6$ are:

   | $k$ | $p_{6, 16}(k)$ | $\rho_{6 - k} = (40/39)^{6 - k}$ | $V_0^{(0)}(k, 0, 0, 0, 0)$ | $V_0^{(16)}(k, 0, 0, 0, 0)$ |
   | :-: | :-: | :-: | --: | --: |
   | `1` | $2278125 / 8388608$ | $(40/39)^5$ | `49834093712361` | `482037727953` |
   | `2` | $759375 / 16777216$ | $(40/39)^4$ | `9235754080569706` | `522838602515524` |
   | `3` | $16875 / 4194304$ | $(40/39)^3$ | `70613417607691849` | `7477256163673206` |
   | `4` | $3375 / 16777216$ | $(40/39)^2$ | `220270734913438276` | `34448619526610494` |
   | `5` | $45 / 8388608$ | $40/39$ | `490727550744004304` | `89926240857906318` |
   | `6` | $1 / 16777216$ | $1$ | `920871095129365886` | `201485551785545238` |

   Evaluating Equation 3 (`TERMINAL — Cell`) in exact rational arithmetic gives the first row of `product40`:
   $$E(6, 16) \;=\; \sum_{k=1}^6 \frac{p_{6, 16}(k)}{\rho_{6 - k} \cdot 2^{172}}\, V_0^{(16)}(k, 0, 0, 0, 0) \;=\; \frac{15517983536090470639291983}{1645504557321206042154969182557350504982735865633579863348609024},$$
   $$M_0(6, 16) \;=\; \sum_{k=1}^6 \frac{p_{6, 16}(k)}{\rho_{6 - k} \cdot 2^{172}}\, V_0^{(0)}(k, 0, 0, 0, 0) \;=\; \frac{191798666952667651938049439}{1645504557321206042154969182557350504982735865633579863348609024}.$$

**Errata (26 December).** Found by an independent reader recomputing from the equations and confirmed by the writer: the radius in Section 6.2 was printed over 2^244 with the numerator already reduced by 2 (it is now shown both ways; the published D is unchanged), and the day maxima in the shape table and Section 6.1 listed digit sums instead of the observed maxima (now (7,7,7,7), (6,6,6,6), (8,8,8,8), (7,7,7,7); the counts 5,268 and 939 are unchanged).
