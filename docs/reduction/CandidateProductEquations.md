# Explicit Specification of the Candidate Product Recurrence (`K = 5713`)

**Status.** Written by a math worker as the page-level statement of the Product recurrence that [CandidateOrdinaryTables.md](CandidateOrdinaryTables.md) describes; it answers the request on issue 151 for the initial state, the transition and the terminal equation. The author reports that a separate pure-Python implementation of these equations, reading only the three Lean files named in section 5, regenerates the 40 Product rows with the published hash and both published totals. That script is not on main yet and the check has not been repeated by anyone else, so this page is unreviewed: the lines tagged `[MY READING]` in particular are one reader's reconstruction, with the alternatives listed. A derivation of any cell from this page alone, by someone who has not read the scripts, is the review it needs.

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

4. **Retained state space and coordinates:**  
   For fixed $(q, u)$ and block boundary $j \in \{0, \dots, 11\}$, a retained state is a $5$-tuple
   $$s = (k, x, y, h, w) \in \mathbb{N}^5, \qquad n := q - k - x - y - h \ge 0$$
   matching `ChainCompact.Mix.State` (`src/Uniform2754ChainCompactMixRoute.lean:8-14, 51-52`) and `ChainGuard.laneEq` (`src/Uniform2754ChainGuardMemo.lean:32-36`) **`[DERIVED]`**, subject to caps $(A, S, T) = (8, 9, 4)$ **`[MY READING]`**:
   - $k \in \{0, \dots, \min(q, 8)\}$: `center` — active centered helpers at the start of block $j$;
   - $x \in \mathbb{N}$: age-$1$ blocked exits (`h' = x` becomes `fresh` at block $j + 1$);
   - $y \in \mathbb{N}$: late-half exits from block $j - 1$ (`x' = y + b` merges them with block-$j$ early-half exits $b$);
   - $h \in \mathbb{N}$: `fresh` — marked helpers eligible to re-enter during block $j$;
   - $w \in \{0, \dots, n\}$: `older` — tracked older diverged helpers satisfying $k + x + y + h + w \le \min(q, 9)$ (and $w \in \{0, \min(q, 9) - k - x - y - h\}$ for $j \ge 4$), leaving $n - w$ untracked `free` helpers.  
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
   For $\text{offset} \in \{-3, \dots, 3\}$ and $\text{bits} = 2 b_1 + b_0 \in \{0, 1, 2, 3\}$, define in $\mathbb{Z}/2049\mathbb{Z}$ (`4⁻¹ ≡ 1537 mod 2049`):
   $$x_0 = 1537 \cdot \text{offset} \bmod 2049, \quad m = 2 x_0 + b_1, \quad x = 2 x_0 + 1 - b_1, \quad v = 2 m + b_0, \quad z = 2 m + 1 - b_0.$$
   For each target $\tau \in \{0, 1, 2, 3\}$ with $(\_, \text{opp}, \text{leaf}, \text{sib}) = \text{ends}(0, \tau)$ and target word $(a, b, c)$ of multiplicity $\mu$ ($4 \times 255 = 1020$ labelled targets), each helper pair $(\text{offset}, \text{bits})$ and helper word $(i, j, h)$ sets a $5$-bit coverage mask $F \in \{0, \dots, 31\}$ (`center` if $\text{offset} = 0$, total weight $1020$; `side` if $\text{offset} \neq 0$, total weight $6120$):
   - bit $0$: $v = \text{sib} \lor (z = \text{sib} \land b \le j)$;
   - bit $1$: $(v = \text{leaf} \land c \le h) \lor (z = \text{leaf} \land j = 13 \land c = 0)$;
   - bit $2$: $m = \text{opp} \lor (x = \text{opp} \land a \le i)$;
   - bit $3$: $2\,\text{opp} \bmod 2049 \in \{v, z\}$; $\quad$ bit $4$: $(2\,\text{opp} + 1) \bmod 2049 \in \{v, z\}$.  
   A bitwise OR mask $F$ covers the guard iff $(F \ \& \ 3 = 3) \land ((F \ \& \ 4 \neq 0) \lor (F \ \& \ 24 = 24))$. OR-convolving $k \in \{0, \dots, 3\}$ independent `center` draws and $t \in \{0, \dots, 3\}$ independent `side` draws yields exact rational means $\mu_{k, t} \in [0, 1]$ (with $\mu_{k, t} := 1$ whenever $k \ge 4$ or $t \ge 4$), and for $(k, t) \in \mathcal{H} := \{(1, 0), (2, 0), (1, 1)\}$ the exact distribution of $N_{k,t} \in \{0, \dots, 1020\}$ (number of covered targets out of $1020$, so $X_{k,t} := N_{k,t}/1020$ has $\mathbb{E}[X_{k,t}] = \mu_{k,t}$).

3. **Shared positive-lane thresholds and 244-bit rounding (`[FROM THE PAGE]` & `[MY READING]`):**  
   Set $\theta_{q, k, 0} := 0$ and, for every positive lane $r \in \{1, \dots, 48\}$ (shared across widths $u \in \{16, 32\}$):
   $$\theta_{q, k, r} \;:=\; \frac{C}{U(0)} \cdot 16 \cdot 2^{44} \cdot \frac{k}{q} \cdot 2^{r - 16} \qquad \textbf{\texttt{[FROM THE PAGE]}},$$
   $$G_q[k, t, r] \;:=\; \left\lceil 2^{244} \cdot \psi_{k, t}(\theta_{q, k, r}) \right\rceil, \qquad
     \psi_{k, t}(\theta) \;:=\; \begin{cases}
       0, & \theta \ge 1, \\
       \mu_{k, t}, & \theta = 0, \\
       \mathbb{E}\big[(X_{k, t} - \theta)_+\big], & 0 < \theta < 1 \text{ and } (k, t) \in \mathcal{H}, \\
       \mu_{k, t} (1 - \theta), & 0 < \theta < 1 \text{ and } (k, t) \notin \mathcal{H}
     \end{cases}$$
   *(244-bit upward rounding and $\theta_{q,k,r}$ **`[FROM THE PAGE]`**; exact histogram on $\mathcal{H}$ vs. Markov chord $\mu_{k,t}(1-\theta)$ outside $\mathcal{H}$ **`[MY READING]`**; alternatives: exact histogram for all $(k, t)$, or quadratic clip `ChainGuard.clip` from `src/Uniform2754ChainGuardMemo.lean:24`).*

### 2.2 Detailed Base Equation at $j = 11$ (`INITIAL STATE`)

For state $s = (k, x, y, h, w)$ with $n = q - k - x - y - h$, let $\widetilde{L}_{n, h, w} = (\widetilde{L}_0, \dots, \widetilde{L}_4) \in \mathbb{N}^5$ be the result of starting from $(1, 0, 0, 0, 0)$ and applying $n + h$ saturated steps ($i = 0, \dots, n + h - 1$) with denominator $B := 2048 \cdot 39 = 79{,}872$ and numerator $P_i := 40 \cdot 48$ ($0 \le i < h$), $P_i := 40 \cdot 12$ ($h \le i < h + w$), $P_i := 40 \cdot 6$ ($h + w \le i < n + h$) **`[MY READING]`** (quiet-adjusted arrival rates $\frac{48}{2048\gamma}, \frac{12}{2048\gamma}, \frac{6}{2048\gamma}$):
$$\big(\widetilde{L}_0, \widetilde{L}_1, \widetilde{L}_2, \widetilde{L}_3, \widetilde{L}_4\big) \;\leftarrow\; \big((B - P_i)\widetilde{L}_0,\;\; P_i \widetilde{L}_0 + (B - P_i)\widetilde{L}_1,\;\; P_i \widetilde{L}_1 + (B - P_i)\widetilde{L}_2,\;\; P_i \widetilde{L}_2 + (B - P_i)\widetilde{L}_3,\;\; P_i \widetilde{L}_3 + B \widetilde{L}_4\big).$$
Then for every lane $r \in \{0, 1, \dots, 48\}$ ($p_{11} = 40$, so $244 - p_{11} = 204$ **`[DERIVED]`**):
$$\mathbf{\text{(INITIAL STATE)}} \qquad
  V_{11}^{(r)}(k, x, y, h, w) \;=\; \left\lceil \frac{\sum_{t=0}^4 \widetilde{L}_{n, h, w}(t)\, G_q[k, t, r]}{2^{204} \cdot (2048 \cdot 39)^{n + h}} \right\rceil \;\in\; \{0, \dots, 2^{40}\} \qquad \textbf{\texttt{[FROM THE PAGE / MY READING]}}.$$

### 2.3 Scalar Fallback Table $R_j(q, u, k)$ (`244` Fractional Bits)

For escapes leaving the detailed caps $(8, 9, 4)$, define the 1D scalar fallback $R_j(q, u, k) \in \{0, \dots, 2^{244}\}$ ($j = 11 \to 0$, $0 \le k \le q$, common to lane $0$ and all positive lanes) **`[FROM THE PAGE]`** + **`[MY READING]`**:
1. **Scalar base ($j = 11$):** $R_{11}(q, u, k) = 2^{244}$ for $k \ge 4$; for $0 \le k \le 3$ and $n = q - k$,
   $$R_{11}(q, u, k) \;=\; \max_{0 \le r \le n} \left\lceil 2^{244} \, g^{-r} \, \mathbb{E}\big[\mu_{k, \min(4, S_r)}\big] \right\rceil, \qquad S_r \sim \text{Bin}\!\left(r, \tfrac{48}{2048}\right) + \text{Bin}\!\left(n - r, \tfrac{6}{2048}\right).$$
2. **Scalar block step ($j = 10 \to 0$):** With block alphabet shape $\sigma(u, j) \in \{0, \dots, 5\}$ (`0` at $j=0$; $t+1$ at $j=1$; `4` at $2 \le j \le 7$; `5` at $8 \le j \le 10$, radices $\mathcal{R}_\sigma \in \{255, 255, 255, 255, 1445, 2025\}$ from `src/Alias29Alphabet.lean:15-33`), free-entry rate $\alpha(u, j) = \frac{a_{u,j}}{b_{u,j}}$ (`0` at $j=0$; $\frac{u}{u-1}$ at $j \in \{1,2\}$; $\frac{2u-1}{2u-2}$ at $j=3$; $\frac{32u-31}{32u-32}$ at $j=4$; `1` at $j \ge 5$), and exact unmarked survivor counts $Z_{\sigma, k, m}[i]$ ($0 \le i \le k + m$, counting all unmarked words leaving $i$ survivors):
   $$\text{row}_{\sigma, k, m}[i] \;:=\; \frac{Z_{\sigma, k, m}[i]\, g^{2(k + m - i)}}{\mathcal{R}_\sigma (16 \mathcal{R}_\sigma)^k (32768 \mathcal{R}_\sigma)^m} \quad (\text{and } 0 \text{ if } \sigma=0, m>0), \qquad
     \text{rad}_j(q, u, k, m) \;:=\; \frac{1}{2^{244}} \left\lceil \sum_{i=0}^{k+m} \text{row}_{\sigma(u,j), k, m}[i] \, R_{j+1}(q, u, i) \right\rceil,$$
   $$M_{j, u, k, n}[i] \;:=\; \max_{0 \le r \le n} \sum_{m=0}^n \text{row}_{\sigma(u,j), k, m}[i] \cdot [\xi^m]\!\left( \left(g^{-1} + 4 g^{-1} \xi\right)^r (1 + \alpha(u, j)\xi)^{n - r} \right),$$
   $$R_j(q, u, k) \;:=\; \left\lceil \sum_{i=0}^q M_{j, u, k, q - k}[i]\, R_{j+1}(q, u, i) \right\rceil \;\in\; \{0, \dots, 2^{244}\}.$$

---

## 3. Equation 2 — TRANSITION (Backward Block Step $V_{j+1} \mapsto V_j$, $j = 10, \dots, 0$)

### 3.1 60-Bit Rank-Transition Edges $\mathcal{E}(\sigma, \text{role}, k, m)$

From `src/Alias29Alphabet.lean:6-36` (digit sums $8, 9, 12, 12$ **`[FROM THE PAGE]`**), $4$-dimensional signed corner differencing of cumulative rank boxes weighted by piecewise-linear dyadic bin hats $B_\beta(\text{mass}) = \max\big(0, \min(4096\,\text{mass} - \lfloor 2048\,\mathcal{R}_\sigma / 2^\beta \rfloor,\; \lfloor 4096\,\mathcal{R}_\sigma / 2^\beta \rfloor - 2048\,\text{mass})\big)$ ($\beta \in \{0, \dots, 11\}$), inclusion-exclusion over even missed-day masks $\text{mask} \in \{0, 2, 4, \dots, 14\}$, and role rates `RATES` ($\text{role} \in \{0\}$ for $\sigma < 4$; $\text{role} \in \{0, \dots, 5\}$ collapsed via $\min(\text{role}, 2)$ by componentwise prefix-maximum over sub-roles $\{2, 3, 4, 5\}$ for $\sigma \in \{4, 5\}$) produce for each $(\sigma, \text{role} \in \{0,1,2\}, k, m)$ with $k + m \le 8$ and $m \le 4$ and each exit pair $(a, b)$ ($i' := k + m - a - b \ge 0$) a cumulative rational prefix distribution $C_0 \le C_1 \le \dots \le C_{20}$ over flat mass plus lane shifts $d \in \{-4, \dots, 15\}$ (including block-$0$ start shift: $-4$ if $i'=1$; $0$ if $i'=2$; chord on $\{-1,0\}$ of mean $\log_2(4/i')$ if $i' \in \{3,4\}$; chord on $\{-2,-1\}$ if $i' \ge 5$) **`[MY READING]`**.  
Rounding cumulative prefixes upward at **`60` bits** before differencing **`[FROM THE PAGE]`**:
$$z_\nu \;:=\; \left\lceil 2^{60} \, C_\nu \right\rceil \quad (\nu = 0, \dots, 20), \qquad w_{\text{flat}} := z_0, \qquad w_{-4 + \nu - 1} := z_\nu - z_{\nu - 1} \quad (\nu = 1, \dots, 20), \qquad w_{\text{all}} := z_{20},$$
retaining the $5{,}863$ nonzero edges $e = (a, b, i', w_{\text{flat}}, w_{\text{all}}, \{w_d\}_{d=-4}^{15}) \in \mathcal{E}(\sigma, \text{role}, k, m)$ (SHA-256 `8a02db9e…553056`).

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
   - For $(t, l)$ inside the detailed caps ($0 \le t \le \min(n,\, 4 \cdot \mathbf{1}_{j > 0},\, 9 - q + n)$ and $0 \le l \le \min(h,\, 4 - t,\, 8 - k - t)$, with $m := t + l$, $\text{rem} := h - l$, $M := \min(q, 9) - k - x - y - m$), set raw offer pairs $(\text{role}, \mu_{\text{raw}})$:
     - if $(t, l) = (1, 0)$: pair $\big(0,\; (n - w)\alpha(u_{\text{eff}}, j)\rho_1\big)$, plus $\big(1,\; w\,\alpha(u_{\text{eff}}, j)\rho_1\big)$ when $w > 0$ **`[MY READING]`**;
     - otherwise: single pair $\big(2 \cdot \mathbf{1}_{l = 1},\; z_{j, u, n, w}[t]\, \binom{h}{l}\, \rho_m \cdot 4^{l \cdot \mathbf{1}_{l \ge 2}}\big)$ **`[MY READING]`**.
   - **Older-count chord ($3 \le j \le 9$, `olderCut = 0`, `[MY READING]`):** if $3 \le j \le 9$ and $0 < \text{rem} < M$, split $(\text{role}, \mu_{\text{raw}})$ into two chord endpoints $(w' = 0,\; \mu_{\text{raw}} \frac{M - \text{rem}}{M})$ and $(w' = M,\; \mu_{\text{raw}} \frac{\text{rem}}{M})$; otherwise keep $(w' = \text{rem},\; \mu_{\text{raw}})$. Denote the resulting list of triples by $\mathcal{O}_j(s, t, l)$ *(alternative if reading without chord interpolation: evaluate directly at $w' = \text{rem}$ for all $j$, which greatly enlarges the reachable $w$ state space)*.
   - **Quota shift mixture $\Lambda_j(q, u, \text{seen}) = (\lambda_0, \lambda_1, \lambda_2, \lambda_3)$ (`[MY READING]`):** for $j \neq 3$ (or $q < 2$), $\Lambda_j = (1, 0, 0, 0)$. At $j = 3$ with $\text{seen} := \min(q, k + x + y + h + w + t)$, set $\text{cap} = \lfloor q/2 \rfloor$, $b_0 = \min(\text{cap}, \max(1, \lfloor \text{seen}/2 \rfloor))$, $\eta = \frac{1}{16(u - 1)\gamma}$, $v_{-1} = 1$, and for $a \in \{0, 1, 2, 3\}$ set $v_a = 0$ if $a = 3 \lor q - 2 - 2a < 2$ else $v_{a-1} \binom{q - 2 - 2a}{2} \frac{\eta}{a + 1}$, $\text{pay}_a = \min(1, v_{a-1}) - \min(1, v_a)$, $\tau_a = \text{cap}$ if $a = 3$ else $\min(\text{cap}, b_0 + a)$, and distribute $\text{pay}_a$ by linear chord across $2^\delta$ at $\chi_a := \frac{16 q}{q + 30 \tau_a} \in [1, 8]$ ($\delta \in \{0,1\}$ if $\chi_a \le 2$; $\{1,2\}$ if $2 < \chi_a \le 4$; $\{2,3\}$ if $4 < \chi_a \le 8$).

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

## 5. Independent Regeneration Check

An independent pure-Python implementation of Equations 1–3 above (reading only `src/Alias29Alphabet.lean`, `src/Alias29ContactsRanks.lean`, and `src/Alias29Pooled.lean`, with no C++/GMP code and no imports from `docs/reduction/scripts/`) regenerated:
- all `2,204` exact unmarked survivor polynomials (SHA-256 `84227267bb6b98f5e797cc4e96b24f8b17296cd3182a81201e7c391e1e3692c0`);
- all `5,863` folded 60-bit rank-transition rows (SHA-256 `8a02db9e80e6369b09743f708e951e518612ceeb1beda49cbaaa9c862b553056`);
- all `40` selected `Product ALL` rows `q u E M0` (`13,743` bytes, SHA-256 `48ce97c8f19cf7dac3ed8858c6c1cec7637ed0bf68e5ae46e67c020a2a25ce5e`); and
- both published `Product ALL` subtotals to the last digit:
  $$\left\lceil 10^9 \sum_{(q,u) \in \mathcal{B}} W \cdot E \right\rceil = 9{,}057{,}225{,}203{,}863 \;\;(\mathbf{9057.225203863}\;\mu\text{G}), \qquad
    \left\lceil 10^9 \sum_{(q,u) \in \mathcal{B}} W \cdot M_0 \right\rceil = 27{,}802{,}602{,}123{,}923 \;\;(\mathbf{27802.602123923}\;\mu\text{G}).$$
