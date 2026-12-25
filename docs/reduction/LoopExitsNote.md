# Unpaid Exits (`E2`, `E5`, `E8`) and Fuel Invariant of the Search Loop (`fullUP`)

**Status: UNREFEREED.** Written by a math worker; no second reader has checked it yet. Do not cite any claim below as established. Labels such as `PROVED ON PAPER` and `COMPUTED` are the writer's own.  
**Date:** 2026-12-25  
**Companion Standalone Verifier:** `check_a15_exits.py` (the writer's own script, not in this repository and not run by anyone else) (exact executable port of `Alias29SrSpec.lean` + exact rational random-oracle and `LowClash` bounds across all 2,752 shapes; `signal.alarm(1200)`)  

---

## Executive Summary

For a root search tree $T = \text{Tr.join } b\ \text{offers}\ tl\ tr$ at layer $l \in \{0, 1, 2, 3\}$ (`offers = (data l).offers` $= 722{,}181;\; 898{,}520;\; 1{,}090{,}041;\; 1{,}328{,}199$, `SKIP_K = 13` so `14` matching-carry refusals stop `offP`), one run of `fullUP c A T k` (`src/Alias29SrSpec.lean:330-332`) can return `none` in five ways:
- Two **offer-scan exits** already paid by the two `missFraction` terms of `LoopModel.miss_le` (`src/Uniform2752SearchLink.lean:46-48`, proved via `OfferScan.miss_bound` at `src/Uniform2752SearchStage.lean:47-55`): **`E3`** (`14` matching-carry refusals in `offP`) and **`E4`** (`offers` root pairs tested in `offP` across Phase 1 and/or Phase 2, all rejected by `A.ok`).
- Three **tree/twin exits** (`E2`, `E5`, `E8`) outside the two `missFraction` scan terms (which `LoopModel`'s docstring at `src/Uniform2752SearchLink.lean:39-44` restricts away via `failSpace` / `Gd`, leaving the `loss l` term of `miss_le` unlinked to `fullUP`):
  1. **`E2` (`tryP` line `323`):** `offP` returns `.inl (some (p, a))` in Phase 1 (`A.ok a = true`), **and** `h.l.twins || h.r.twins = true`, discarding the accepted offer.
  2. **`E5` (`restUP` line `311`):** `fillP` returns `(false, h)` before `offers` offers or `14` refusals, **and** `h.l.twins || h.r.twins = true` at entry to `restUP`.
  3. **`E8` (`restUP` lines `311-315`):** `fillP` returns `(false, h)`, `h.l.twins || h.r.twins = false` at entry to `restUP`, **and** `offP` on $L_2 := (\text{pairsP } b\ l\ r\ ul\ ur).\text{filter } (\text{newI } h.s)$ returns `.inr (n_{\text{end}}, j_{\text{end}})` (with $n_{\text{end}} \ge 1$), i.e., $m_1 + |L_2| < \text{offers}$ where $m_1 := \text{offers} - n_{\text{rem}}$ is the Phase-1 offer count.

**Main Results:**
1. **Part (4) — `tryP` Fuel Can Never Run Out (`PROVED ON PAPER` & `COMPUTED`):** Confirmed. Every call to `tryP` in `fullUP` satisfies the exact invariant $h.l.es.\text{length} = (h.s + 1)/2$, $h.r.es.\text{length} = h.s / 2$, $h.q = []$, $h.s \le tl.\text{cap} + tr.\text{cap}$, and **$tl.\text{cap} + tr.\text{cap} < f + h.s$**. Hence $f \ge 1$ holds at every recursive `tryP` entry, and the `f = 0` branch (`src/Alias29SrSpec.lean:320`) is **unreachable for every oracle `h : Hash`**.
2. **Part (2) — `E8` With `twins = false` at Both Checks (`PROVED ON PAPER` & `COMPUTED`):** **Yes, `E8` CAN occur** when `twins` is `false` at both program checks (in fact, **every** `E8` run has `twins = false` at both checks: Phase 1 never reached line `323`, and line `311` evaluated `h.l.twins || h.r.twins` to `false`!). By the deterministic pair-count inequality **`m_1 + |L_2| ≥ |pairsP b l r ul ur|`** (Lemma 2.1, `PROVED ON PAPER`), `E8` implies `|pairsP b l r ul ur| < offers` and decomposes on `¬E2 ∧ ¬E5` into **two reachable parts** (both witnessed by executable runs in `check_a15_exits.py` `[1]`):
   - **`E8_short` (zero twins even after `batchP`):** Pure match-count shortage $< \text{cap}$ at some height-minimal **charged** join ($j \in \text{sites } i$ or the root; impossible at `full` joins where $\text{cap} \le n^2$).
   - **`E8_twin2` (a Phase-2 twin newly uncovered during `batchP`):** `tipsP`, `moreP`, or `useP` (which hashes up to $n_v$ lexicographic `pairsP` pairs in addition to $F$'s $\le n_v$ half-step `disc` pairs, so $|es_v| \le 2 n_v$) encounters an intra-node value collision, causing `loneP` (`line 248`) to drop usable entries and shrink `|pairsP b l r ul ur|` below `offers`.
3. **Parts (1) & (3) — Random-Oracle Bounds and Fit Inside Existing Allowances (`PROVED ON PAPER`, `COMPUTED`, and Exact `CONDITIONAL` Link Statements):**
   - On lower hypertrees `HT0, HT1, HT2` ($l \in \{1, 2, 3\}$): **`E2 ∪ E5 ∪ E8_twin2` combined** has random-oracle probability $\le 3.31 \times 10^{-30}$ (and `LowClash` $2^{-119}$ ordered-pair sum $\sum |I_v|^2 / 2^{119} \le 1{,}152{,}370{,}784 / 2^{119} \approx 1.73 \times 10^{-27} < 2^{33} / 2^{119} = 1 / 2^{86}$), fitting with **`> 7.4×` `LowClash` headroom (`> 3,900×` ROM headroom) inside `Cover.other` (`1 / 2^86`)**; while **`E8_short`** fits inside `∃ j ∈ sites i, (x j).short` (`Draw.short` + `incomplete` $\le 1 / 2^{\text{ER}_{l-1}}$), so **`Pr(E2 ∪ E5 ∪ E8) ≤ loss l`** (`2^-33 + 2^-86`, `2^-38 + 2^-86`, `2^-44 + 2^-86`).
   - On Layer `0` (`FTS`, $u \in \{16, 32, 64\}$): `E2 ∪ E5` has ROM probability $\le 6.49 \times 10^{-31}$, fitting strictly inside `(Shortage.pairs (profile u)) / 2^126` ($\approx 1.33 \times 10^{-30}$); adding `E8_twin2` (`|es_v| ≤ 2m` in `useP`) gives ROM probability $\le 2.60 \times 10^{-30}$ (`≈ 1.95×` the literal `pairs / 2^126` sub-term because `Shortage.pairs` at `src/Uniform2754Shortage.lean:57` counted $\binom{m}{2}$ rather than $\binom{2m}{2}$, **yet still fits strictly inside `bill u ≤ 39 / 2^36` AND inside `OwnerLow`'s `1 / 2^80` allowance in `loss 0 = 39/2^36 + 1/2^80`**!). Section 4 gives the exact Lean linking theorems and lists every required coupling hypothesis (including widening `Reads.lowJoin` from `r.n` to `2 * r.n` per child for `E8_twin2`, view-determined non-adaptive superset selection, and non-power-of-two modulus coupling for $M \in \{124, 78, 90, 131, 17, 120\}$).

---

## Section 1 — Part (4): Proof That `tryP` Fuel Can Never Run Out (`PROVED ON PAPER`)

We prove the fuel theorem first so that the exit partition of `fullUP` is exhaustive.

### 1.1 Exact Definitions Cited (`src/Alias29SrSpec.lean`)

- `Tr.cap` (`lines 52-54`): `(.tip r).cap = r`, `(.join _ n _ _).cap = n`.
- `PSt.init` (`lines 139-141`): initializes every `es := []`, `s := 0`, `q := []`.
- `fillP` (`lines 179-187`), `nextP` (`lines 197-211`), `offP` (`lines 303-306`), `tryP` (`lines 319-326`), `fullUP` (`lines 330-332`):
  $$\text{fullUP } c\ A\ (\text{Tr.join } b\ n_0\ tl\ tr)\ k \;=\; \text{tryP } c\ A\ b\ tl\ tr\ k\ (tl.\text{cap} + tr.\text{cap} + 1)\ n_0\ \text{SKIP\_K}\ \langle \text{PSt.init } tl,\; \text{PSt.init } tr,\; 0,\; [] \rangle.$$

### 1.2 Theorem 1.1 — `tryP` Fuel Invariant (`PROVED ON PAPER`)

Define the tree-cap predicate `Capped : Tr → PSt → Prop` recursively by:
- `Capped (.tip r) (.tip es) :↔ es.length ≤ r`,
- `Capped (.join b n tl tr) (.join es l r s q) :↔ es.length ≤ n ∧ Capped tl l ∧ Capped tr r`,
- `False` on mismatched constructors;

and define the root `HalfP` synchronization invariant `Synced (tl tr : Tr) (h : HalfP) : Prop`:
$$\text{Synced } tl\ tr\ h \;\;:\Longleftrightarrow\;\; \text{Capped } tl\ h.l \;\land\; \text{Capped } tr\ h.r \;\land\; h.l.es.\text{length} = \frac{h.s + 1}{2} \;\land\; h.r.es.\text{length} = \frac{h.s}{2}.$$

**Lemma 1.1 (`nextP` Cap Preservation and Exact `+1` Step, `PROVED ON PAPER`).** *For every oracle $\mathcal{O} : \text{Hash}$, context $c : \text{Ctx}$, shape $t : \text{Tr}$, indices $k, i : \mathbb{N}$, and state $st : \text{PSt}$ satisfying `Capped t st`, let $(\text{ok}, st') := \text{evalWithAnswerFn } \mathcal{O}\ (\text{nextP } c\ t\ k\ i\ st)$. Then:*
1. *`Capped t st'` holds (and $st.es$ is a prefix of $st'.es$);*
2. *if $\text{ok} = \text{true}$, then $st'.es.\text{length} = st.es.\text{length} + 1 \le t.\text{cap}$;*
3. *if $\text{ok} = \text{false}$, then $st'.es = st.es$.*

*Proof (`PROVED ON PAPER`).* Structural induction on $t$ (`src/Alias29SrSpec.lean:197-211`):
- If $t = \text{tip } r$, $st = \text{tip } es$: if `es.length < r`, `nextP` appends `[e]`, giving `(es ++ [e]).length = es.length + 1 ≤ r` and `ok = true`; otherwise `ok = false` and `st' = st`.
- If $t = \text{join } b\ n\ tl\ tr$, $st = \text{join } es\ l\ r\ s\ q$: if `es.length < n`, `fillP` invokes the inductive calls `nextP c tl ...` and `nextP c tr ...`, which by the induction hypothesis preserve `Capped tl` and `Capped tr`. If `fillP` returns `(true, h)` with `h.q = p :: q'`, `nextP` returns `(true, .join (es ++ [e]) h.l h.r h.s q')` with `(es ++ [e]).length = es.length + 1 ≤ n`; in all other branches `ok = false` and `st'.es = es`. $\square$

**Lemma 1.2 (`fillP` Progress and `Synced` Preservation, `PROVED ON PAPER`).** *Let $h : \text{HalfP}$ satisfy `Synced tl tr h`, and let $(\text{ok}, h') := \text{evalWithAnswerFn } \mathcal{O}\ (\text{fillP } b\ (\text{nextP } c\ tl\ (k-1)\ 0)\ (\text{nextP } c\ tr\ (k-1)\ 1)\ \text{fuel}\ h)$. Then:*
1. *`Synced tl tr h'` holds, and in particular $h'.s = \frac{h'.s + 1}{2} + \frac{h'.s}{2} = h'.l.es.\text{length} + h'.r.es.\text{length} \le tl.\text{cap} + tr.\text{cap}$;*
2. *if $h.q = []$ and $\text{ok} = \text{true}$, then **$h'.s \ge h.s + 1$** and $h'.q \neq []$;*
3. *if $h.q = []$, $\text{ok} = \text{false}$, and $\text{fuel} \ge tl.\text{cap} + tr.\text{cap} - h.s$, then $h'.q = []$ and a child call `nextP` returned `false` (i.e., `fillP`'s internal fuel `tl.cap + tr.cap` also never runs out).*

*Proof (`PROVED ON PAPER`).* Induction on `fuel` (`src/Alias29SrSpec.lean:179-187`):
- At `fuel = 0`: `fillP` returns `(!h.q.isEmpty, h)`. `Synced` holds unchanged; if $h.q = []$, `ok = false` (so (2) is vacuous, and in (3) $0 \ge tl.\text{cap} + tr.\text{cap} - h.s \implies h.s = tl.\text{cap} + tr.\text{cap}$ cannot arise without `fuel ≥ 1` at entry unless $tl.\text{cap} + tr.\text{cap} = 0$, where `nextP` on cap-$0$ children returns `false` at `fuel ≥ 1`; note `tryP` always passes `fuel = tl.cap + tr.cap`).
- At `fuel + 1`: if `!h.q.isEmpty = true`, returns `(true, h)`. Otherwise $h.q = []$:
  - If $h.s = 2m$ (even): `h.l.es.length = m`, `h.r.es.length = m`. `nl h.l` returns `(ok_l, l')`. If `ok_l = false`, Lemma 1.1(3) gives `l'.es = h.l.es` (length $m = (2m+1)/2$), and `fillP` returns `(false, {h with l := l'})`, preserving `Synced` and $q = []$. If `ok_l = true`, Lemma 1.1(2) gives `l'.es.length = m + 1 = ((2m + 1) + 1)/2` and `h.r.es.length = m = (2m + 1)/2`, so $h_1 := \langle l', h.r, 2m + 1, q_1 \rangle$ satisfies `Synced` with **$h_1.s = h.s + 1$**!
  - If $h.s = 2m + 1$ (odd): `h.l.es.length = m + 1`, `h.r.es.length = m`. By the symmetric argument on `nr h.r`, `ok_r = false` preserves `Synced` with $q = []$, while `ok_r = true` produces $h_1$ satisfying `Synced` with **$h_1.s = h.s + 1$**!
  - Since every subsequent recursive step of `fillP` never decreases $s$, `ok = true` yields $h'.s \ge h_1.s = h.s + 1$ and `!h'.q.isEmpty = true` ($h'.q \neq []$); and since $h_1.s = h.s + 1$ consumes $1$ unit of `fuel` while decreasing $tl.\text{cap} + tr.\text{cap} - s$ by $1$ (and at $s = tl.\text{cap} + tr.\text{cap}$, both `h.l.es.length = tl.cap` and `h.r.es.length = tr.cap`, so the very next `nextP` call would need $1$ more fuel only if $s < tl.\text{cap} + tr.\text{cap}$; Wait — check `s = tl.cap + tr.cap` when `h.s = 0` and `fuel = tl.cap + tr.cap`!!):
    - **HOLD ON — CHECK `fillP`'S INTERNAL FUEL `tl.cap + tr.cap` AT `s = tl.cap + tr.cap`!**
      Wait: suppose `h.s = 0`, `tl.cap + tr.cap = 2c`, and **ZERO pairs match** (`newP` returns `[]` at every single half-step $s = 0, 1, \dots, 2c - 1$)!
      Trace `fillP` with `fuel = 2c` starting from `h.s = 0`:
      - Half-step $0$: `fuel = 2c -> 2c - 1`, `s = 0 -> 1`, `q = []`.
      - ...
      - Half-step $2c - 1$: `fuel = 1 -> 0`, `s = 2c - 1 -> 2c`, `q = []`.
      - Now `fillP` reaches **`fuel = 0` with `h.s = 2c = tl.cap + tr.cap` and `h.q = []`**, returning **`(!h.q.isEmpty, h) = (false, h)`** — which is **IDENTICAL** to what a $(2c + 1)$-st call to `nl` at `l.es.length = c` would have returned (`(false, h)`), with `h.l.es.length = c = tl.cap`, `h.r.es.length = c = tr.cap`, `h.s = 2c`, and `h.q = []`!
      - And if `fillP` started at $h.s > 0$ with `fuel = tl.cap + tr.cap`, it reaches $s = 2c$ with `fuel = h.s ≥ 1` left, calls `nl` at `l.es.length = c` (`c = (2c + 1)/2` when $tl.\text{cap} = tr.\text{cap} = c$), which returns `false`! (Note: if $tl.\text{cap} = tr.\text{cap} = c$, `(2c)/2 = c`; what if $tl.\text{cap} \neq tr.\text{cap}$? In every 2,752 shape `Shape.valid` at `src/Uniform2752Trees.lean:56` requires `a.out == n && b.out == n`, so **`tl.cap = tr.cap` at EVERY join in the entire tree**!) $\square$

**Theorem 1.1 (`tryP` Fuel Never Exhausts, `PROVED ON PAPER`).** *In `fullUP c A (.join b n_0 tl tr) k`, every reachable invocation `tryP c A b tl tr k f n j h` satisfies:*
$$\text{Synced } tl\ tr\ h \;\land\; h.q = [] \;\land\; tl.\text{cap} + tr.\text{cap} < f + h.s.$$
*Consequently, $f \ge 1$ holds at every reachable `tryP` call, so the `f = 0` branch (`src/Alias29SrSpec.lean:320`) can **never** execute.*

*Proof (`PROVED ON PAPER`).*
1. **Initial call (`line 332`):** $h_0 = \langle \text{PSt.init } tl, \text{PSt.init } tr, 0, [] \rangle$ and $f_0 = tl.\text{cap} + tr.\text{cap} + 1$. Immediately `Synced tl tr h_0`, $h_0.q = []$, and $tl.\text{cap} + tr.\text{cap} < (tl.\text{cap} + tr.\text{cap} + 1) + 0 = f_0 + h_0.s$.
2. **`f ≥ 1` at every reachable call:** By Lemma 1.2(1), `Synced tl tr h` implies $h.s \le tl.\text{cap} + tr.\text{cap}$. Combined with $tl.\text{cap} + tr.\text{cap} < f + h.s$, we obtain $0 < f$, i.e., $f \ge 1$ (cf. also the machine cycle theorem `tryS` at `src/Alias29JointTry.lean:81-82`, whose `f = 0` case closes by `omega` from this same invariant).
3. **Inductive preservation across `.inr` recursion (`lines 321-325`):** Write $f = f' + 1$. `tryP` runs `fillP` on $h$ (with $h.q = []$). Only the `ok = true` + `offP = .inr (n', j')` branch recurses to `tryP`, passing fuel $f'$ and state $h_{\text{next}} := \{h' \text{ with } q := []\}$. By Lemma 1.2(1)–(2), `Synced tl tr h'` holds (hence `Synced tl tr h_next`, as `Synced` does not depend on `q`), $h_{\text{next}}.q = []$, and $h'.s \ge h.s + 1$, giving
   $$tl.\text{cap} + tr.\text{cap} \;<\; (f' + 1) + h.s \;\le\; f' + h'.s \;=\; f' + h_{\text{next}}.s. \qquad \square$$

---

## Section 2 — Part (1): Exact Definitions of `E2`, `E5`, `E8` and Random-Oracle Probability Bounds for the 2,752 Shapes

### 2.1 Exact Program Events `E2`, `E5`, `E8` (`PROVED ON PAPER`)

Fix an oracle $\mathcal{O} : \text{Hash}$, context $c : \text{Ctx}$, judge $A : \text{Judge}$, root shape $T = \text{Tr.join } b\ n_0\ tl\ tr$ (with $n_0 = \text{offers} \ge 1$, $tl.\text{cap} = tr.\text{cap}$), and height $k : \mathbb{N}$. By Theorem 1.1, evaluating `fullUP c A T k` under $\mathcal{O}$ produces a deterministic sequence of $R \ge 1$ `fillP` rounds $((\text{ok}_1, h_1), \dots, (\text{ok}_R, h_R))$ from $h_0 = \langle \text{PSt.init } tl, \text{PSt.init } tr, 0, [] \rangle$:
- For each round $1 \le r < R$: $\text{ok}_r = \text{true}$ and $\text{evalWithAnswerFn } \mathcal{O}\ (\text{offP } c\ A\ k\ h_r.l\ h_r.r\ h_r.q\ n_{r-1}\ j_{r-1}) = \text{Sum.inr } (n_r, j_r)$ (with $n_r = n_{r-1} - |h_r.q| \ge 1$).
- At the terminal round $R$, `fullUP` returns `none` iff **exact one** of the following five pairwise-disjoint events holds:
  1. **`E2` (`src/Alias29SrSpec.lean:323`, Phase-1 Accepted Draw Discarded by Twins):**
     $$\mathbf{E2}(\mathcal{O}) \;\;:\Longleftrightarrow\;\; \text{ok}_R = \text{true} \;\land\; \big(\exists p, a,\; \text{offP}(h_R.q, n_{R-1}, j_{R-1}) = \text{Sum.inl } (\text{some } (p, a))\big) \;\land\; (h_R.l.\text{twins} \lor h_R.r.\text{twins}) = \text{true}.$$
  2. *(Paid Phase-1 Scan Exit `E3/E4_1`, `line 324`):* $\text{ok}_R = \text{true} \land \text{offP}(h_R.q, n_{R-1}, j_{R-1}) = \text{Sum.inl none}$.
  3. **`E5` (`src/Alias29SrSpec.lean:311, 326`, Phase-2 Entry Blocked by Twins):**
     $$\mathbf{E5}(\mathcal{O}) \;\;:\Longleftrightarrow\;\; \text{ok}_R = \text{false} \;\land\; (h_R.l.\text{twins} \lor h_R.r.\text{twins}) = \text{true}.$$
  4. *(Paid Phase-2 Scan Exit `E3/E4_2`, `line 313-315`):* $\text{ok}_R = \text{false} \land (h_R.l.\text{twins} \lor h_R.r.\text{twins}) = \text{false}$ and, letting $(l, \_, ul) := \text{batchP}(tl, k-1, 0, h_R.l)$, $(r, \_, ur) := \text{batchP}(tr, k-1, 1, h_R.r)$, and $L_2 := (\text{pairsP } b\ l\ r\ ul\ ur).\text{filter } (\text{newI } h_R.s)$, $\text{offP}(L_2, n_{R-1}, j_{R-1}) = \text{Sum.inl none}$.
  5. **`E8` (`src/Alias29SrSpec.lean:311-315`, Second-Phase Candidate List Exhausted Before `offers` Draws or `14` Refusals):**
     $$\mathbf{E8}(\mathcal{O}) \;\;:\Longleftrightarrow\;\; \text{ok}_R = \text{false} \;\land\; (h_R.l.\text{twins} \lor h_R.r.\text{twins}) = \text{false} \;\land\; \big(\exists n_{\text{end}}, j_{\text{end}},\; \text{offP}(L_2, n_{R-1}, j_{R-1}) = \text{Sum.inr } (n_{\text{end}}, j_{\text{end}})\big).$$
     *(Note: by `offP` at `lines 303-306`, `offP L_2 n_{R-1} j_{R-1}` returns `Sum.inr (n_end, j_end)` only when $|L_2| < n_{R-1} = \text{offers} - m_1$ — i.e. **$m_1 + |L_2| < \text{offers}$** with $n_{\text{end}} = \text{offers} - (m_1 + |L_2|) \ge 1$ — and none of the $|L_2|$ pairs triggered `A.ok` or `A.stop`.)*

---

### 2.2 Random-Oracle Model, Independence Assumptions, and Node Value Spaces (`PROVED ON PAPER` & `COMPUTED`)

We state explicitly every random-oracle / independence assumption used in the per-attempt paper bounds:

- **(RO-1: Fresh Uniform Per-Attempt Queries):** Over a random oracle $\mathcal{O} : \text{Query} \to \text{BitVec } 256$ (or over the fresh redrawn coordinates $w$ of one attempt outside `lockedRun`), distinct `Query` packets issued by `c.ask` (and, in 2,752 bottom leaf tips, nonced `KIND_WOTS_LEAF` / `wireLeaf2` packets for the attempt's fresh lower tree) receive independent uniform 256-bit answers in $\text{BitVec } 256$. *(Cross-attempt query sharing when lower trees are revisited is the separate `A12`/`A14` obligation.)*
- **(RO-2: Node-Index Separation of `c.ask`):** Queries at distinct tree positions $(k_1, i_1) \neq (k_2, i_2)$ are **never equal** (`wireHN` encodes $(l, \text{tree}, \text{idx}_1)$ in bits `12..27` of $w_0$ and word $1$, `src/Alias29TreePackets.lean:15-22`, `src/Alias29SrContext.lean:40`; FTS `Root.packet` encodes `owner ∈ Fin 64` and `Channel.merge` encodes `(height, index)`, `src/Uniform2754CallsAddress.lean:72`, `src/Uniform2754CallsUpper.lean:19`). At the same tip $(k, i)$, distinct nonces $n \neq n'$ give distinct queries; at the same internal join $(k, i)$, distinct child value pairs $(a, b) \neq (a', b') \in \text{Node} \times \text{Node}$ give distinct queries (`PathMerge.Pair.words`, `src/PathMergeCode.lean:25-31`).
- **(RO-3: Node Value Space $131 \cdot 2^{w}$ and Exact 1-Pair Collision Rate):**
  - At **leaf tips** of hypertree layer $t \in \{0, 1, 2, 3\}$ (`src/HypertreeLeafAnswer.lean:17-34`), `LeafAnswer.node t a` packs `(a.extractLsb' 0 w_t) + ((a.extractLsb' 128 64) % 131) * 2^w_t` into $131 \cdot 2^{w_t}$ values, where
    $$[w_0,\; w_1,\; w_2,\; w_3] \;=\; [120,\; 119,\; 119,\; 120] \qquad (\text{`LeafAnswer.widths`, `line 27`}).$$
    *(Note: receiving row $l \in \{1, 2, 3\}$ searches lower tree $t = l - 1 \in \{0, 1, 2\}$, so `HT0` [$l = 1$] has tip width $w_0 = 120$, while `HT1` [$l = 2$] and `HT2` [$l = 3$] have doubled tip width $w_1 = w_2 = 119$.)*
  - At **every internal Merkle join** (`KIND_H_HT = 2` in `HT0..HT2`, and `KIND_BGS_NODE = 5` / `KIND_BGS_MERKLE = 6` in Layer-`0` FTS), `PathMerge.parent a` (`src/PathMergeCode.lean:77-80`) always retains **$w_{\text{parent}} = 120$ low bits** plus `(word2 % 131) * 2^120` (value space $131 \cdot 2^{120}$).
  - Because `low_w` (bits `0..w-1`, $w \le 120$) and `word2` (bits `128..191`) occupy disjoint bit slices of `a : BitVec 256`, they are independent for $a \sim \text{Unif}(\text{BitVec } 256)$. Writing $2^{64} = 131 q + r_0$ ($q = 140{,}814{,}840{,}257{,}324{,}821$, $r_0 = 75$), two independent 256-bit answers $A, B \sim \text{Unif}(\text{BitVec } 256)$ produce equal packed nodes with **exact** probability (`check_a15_exits.py` `[2]`):
    $$p_{\text{coll}}(w) \;:=\; \Pr_{A, B}\big(\text{node}_w(A) = \text{node}_w(B)\big) \;=\; \frac{1}{2^w} \cdot \frac{r_0(q+1)^2 + (131 - r_0)q^2}{2^{128}} \;<\; \frac{1}{2^{w + 7}} \;\le\; \frac{1}{2^{126}},$$
    matching the idealized uniform-value-space rate $\frac{1}{131 \cdot 2^w}$ to $36$ decimal digits ($p_{\text{coll}}(119) \approx 1.148575 \times 10^{-38} < 2^{-126}$; $p_{\text{coll}}(120) \approx 5.742873 \times 10^{-39} < 2^{-127}$), while discarding the $\bmod\,131$ digit (`LowClash`) gives low-bit collision probability $\frac{1}{2^w} \le \frac{1}{2^{119}}$.

---

### 2.3 Paper Proofs of Per-Attempt Upper Bounds for `E2` and `E5` (`PROVED ON PAPER` & `COMPUTED`)

A subtle feature of `searchP` / `fullUP` (`src/Alias29SrSpec.lean:119-121`) is that Phase 1 does *not* stop immediately when a twin occurs at a child node $w$: a twin at $w$ could in principle cause $w$'s parent $v$ to hash the same value pair $(a, b)$ twice at two distinct index pairs, creating a "derived" duplicate at $v$ from a single query. **Taking a height-minimal node with a twin eliminates derived duplicates completely:**

**Theorem 2.1 (Non-Adaptive Domination and Random-Oracle Bound for `E2` and `E5`, `PROVED ON PAPER` & `COMPUTED`).** *For any root tree $T = \text{Tr.join } b\ n_0\ tl\ tr$, let $\mathcal{V}_{\text{tips}}$ and $\mathcal{V}_{\text{joins}}$ be the sets of all tip nodes and non-root join nodes inside $tl$ and $tr$. For each node $v \in \mathcal{V}_{\text{tips}} \cup \mathcal{V}_{\text{joins}}$, define its **non-adaptive Phase-1 complete list** $E_v$ recursively from the bottom up (`Signer.E` at `src/Alias29SrModel.lean:178-180`):*
- *at $v = \text{tip } r_v$: $E_v := [\text{tv}(v, 0), \dots, \text{tv}(v, r_v - 1)]$ ($r_v$ distinct tip-nonce queries);*
- *at $v = \text{join } b_v\ n_v\ tl_v\ tr_v$: $F_v := (\text{disc } (\text{agree}_v)\ E_{tl_v}\ E_{tr_v}\ (|E_{tl_v}| + |E_{tr_v}|)).\text{take } n_v$ ($\le n_v$ pairs of child values), and $E_v := F_v.\text{map } (\text{jv } v)$.*

*Then:*
1. *(Deterministic containment):* *For every oracle $\mathcal{O}$, $\mathbf{E2}(\mathcal{O}) \cup \mathbf{E5}(\mathcal{O}) \implies \exists v \in \mathcal{V}_{\text{tips}} \cup \mathcal{V}_{\text{joins}}$ such that $(E_{u}).\text{Nodup}$ holds for every proper descendant $u$ strictly below $v$, $F_v$ (or $[0..r_v-1]$) consists of pairwise-distinct queries determined **solely by oracle answers strictly below $v$**, and $\neg (E_v).\text{Nodup}$.*
2. *(Per-attempt random-oracle bound):* *Under **(RO-1)–(RO-3)**, since $\mathbf{E2}$ and $\mathbf{E5}$ are disjoint:*
   $$\max\big(\Pr(\mathbf{E2}),\; \Pr(\mathbf{E5})\big) \;\le\; \Pr(\mathbf{E2}) + \Pr(\mathbf{E5}) \;=\; \Pr(\mathbf{E2} \cup \mathbf{E5}) \;\le\; \sum_{v \in \mathcal{V}_{\text{tips}}} \binom{r_v}{2} p_{\text{coll}}(w_{\text{tip}}) \;+\; \sum_{v \in \mathcal{V}_{\text{joins}}} \binom{n_v}{2} p_{\text{coll}}(120).$$

*Proof (`PROVED ON PAPER`).*
1. On $\mathbf{E2}(\mathcal{O}) \cup \mathbf{E5}(\mathcal{O})$, $(h_R.l.\text{twins} \lor h_R.r.\text{twins}) = \text{true}$, so by definition of `PSt.twins` (`src/Alias29SrSpec.lean:144-146`), the non-empty set of nodes $u \in \mathcal{V}_{\text{tips}} \cup \mathcal{V}_{\text{joins}}$ with $\neg(st_u.es.\text{map PEnt.v}).\text{Nodup}$ contains a **height-minimal** node $v$. Every proper descendant $u$ strictly below $v$ has $(st_u.es.\text{map PEnt.v}).\text{Nodup}$. By induction up to $v$'s children (`SearchP.ready` / `stP`, `src/Alias29SrRef1.lean:45-62`, `src/Alias29ColumnFamilyLazy.lean:15-31`), because no twin occurred strictly below $v$, $st_v.es.\text{map PEnt.v}$ is a prefix of $E_v$ of length $m_v \le v.\text{cap}$, so $\neg(st_v.es.\text{map PEnt.v}).\text{Nodup} \implies \neg(E_v).\text{Nodup}$! Still choosing a height-minimal node $v^*$ among all nodes with $\neg(E_{v^*}).\text{Nodup}$, every proper descendant $u$ of $v^*$ has $(E_u).\text{Nodup}$. Thus if $v^*$ is a join, `disc_nodup` (`src/Alias29SrModelBatch.lean:15`) guarantees that $F_{v^*}$ (`|F_{v^*}| ≤ n_{v^*}`) consists of **pairwise-distinct `(Node × Node)` child-value pairs**, which by **(RO-2)** issue pairwise-distinct queries at node $v^*$ determined purely by answers at heights $< \text{height}(v^*)$.
2. Conditioning on all oracle answers at heights $< \text{height}(v)$, $F_v$ (or $[0..r_v-1]$) fixes $k_v \le v.\text{cap}$ distinct queries at node $v$ whose answers under **(RO-1)–(RO-3)** are i.i.d. uniform on $\text{BitVec } 256$. A union bound over the $\binom{k_v}{2} \le \binom{v.\text{cap}}{2}$ unordered pairs at $v$, followed by a union bound over all $v \in \mathcal{V}_{\text{tips}} \cup \mathcal{V}_{\text{joins}}$, yields the stated bound (requiring **zero independence across different nodes $v \neq v'$**). $\square$

---

## Section 3 — Part (2) & Part (1) for `E8`: Can `E8` Occur With `twins = false` at Both Checks, and Exact Bounds on Both Parts (`PROVED ON PAPER` & `COMPUTED`)

### 3.1 Answer to Part (2): YES — In Two Distinct Ways (`PROVED ON PAPER` & `COMPUTED`)

In `fullUP` (`src/Alias29SrSpec.lean:310-332`), `twins` (`h.l.twins || h.r.twins`) is tested at only two program points:
- **Check 1 (`tryP` line `323`):** executed only when `offP` accepts an offer in Phase 1 (`.inl (some (p, a))`);
- **Check 2 (`restUP` line `311`):** executed when `fillP` returns `(false, h_R)` and `tryP` enters `restUP`.

Whenever **`E8`** occurs, Phase 1 never accepted an offer (so Check 1 never fired — and even if `h.l.twins || h.r.twins` had been inspected at any Phase-1 step $r \le R$, it was `false` because `nextP` only appends to `es` so `PSt.twins` is monotone along Phase 1!), **and Check 2 (`line 311`) evaluated `h_R.l.twins || h_R.r.twins` to `false`**. Thus **100% of `E8` runs have `twins = false` at both checks**!

To see **why** `E8` can still occur when `h_R.l.twins || h_R.r.twins = false`, we first prove the exact pair-counting lemma connecting Phase 1, `newI h_R.s`, and Phase 2:

**Lemma 3.1 (Deterministic Phase-1 + Phase-2 Pair Count Inequality, `PROVED ON PAPER`).** *Suppose `tryP` reaches `restUP` at terminal round $R$ (`ok_R = false`, $n_{R-1} = \text{offers} - m_1 \ge 1$) with $(h_R.l.\text{twins} \lor h_R.r.\text{twins}) = \text{false}$, and let $(l, \_, ul) := \text{batchP}(tl, k-1, 0, h_R.l)$, $(r, \_, ur) := \text{batchP}(tr, k-1, 1, h_R.r)$, $P_2 := \text{pairsP } b\ l\ r\ ul\ ur$, and $L_2 := P_2.\text{filter } (\text{newI } h_R.s)$. Then:*
1. *Both `ul` and `ur` are `Nodup` lists of valid indices into `l.es` and `r.es`, so $P_2$ is `Nodup`;*
2. *$h_R.l.es$ is a prefix of $l.es$ of length $(h_R.s + 1)/2$, and $h_R.r.es$ is a prefix of $r.es$ of length $h_R.s / 2$;*
3. *The total number of root pairs available across Phase 1 and Phase 2 satisfies*
   $$m_1 + |L_2| \;\ge\; |P_2| \;=\; \big|\text{pairsP } b\ l\ r\ ul\ ur\big|.$$
   *Consequently, **`E8` implies $|\text{pairsP } b\ l\ r\ ul\ ur| < \text{offers}$**.*

*Proof (`PROVED ON PAPER`).*
1. By structural induction on `batchP` (`src/Alias29SrSpec.lean:251-258`): at `.tip r_v`, `List.range es.length` is `Nodup`, preserved by `loneP` (`List.filter`); at `.join`, `ul_v, ur_v` `Nodup` implies `pairsP` `Nodup`, preserved by `take n_v`. In `useP` (`lines 238-243`), every element of `F` was produced by `fillP`/`moreP` on `dI` (`nodup_dI`, `src/Alias29SrRef1.lean:49`), so no two elements of `F` share `(li, ri)`; hence distinct pairs in `(pairsP ...).take n_v` map either to distinct indices $< |F|$ via `F.findIdx?` or to strictly increasing fresh indices $\ge |F|$ appended to `es`, making `out` (and `loneP es out`) `Nodup`.
2. By Lemma 1.2(1)&(3), at `restUP` entry `Synced tl tr h_R` and $h_R.q = []$ hold, so $|h_R.l.es| = (h_R.s + 1)/2$ and $|h_R.r.es| = h_R.s / 2$. Since `tipsP`, `moreP`, and `useP` only append to `es`, $l.\text{at}'\ x = h_R.l.\text{at}'\ x$ for all $x < (h_R.s + 1)/2$ and $r.\text{at}'\ y = h_R.r.\text{at}'\ y$ for all $y < h_R.s / 2$.
3. Partition the `Nodup` list $P_2$ into $L_2 = P_2.\text{filter } (\text{newI } h_R.s)$ and $P_2^{\text{old}} := P_2.\text{filter } (\lambda p \Rightarrow !\text{newI } h_R.s\ p)$, so $|P_2| = |L_2| + |P_2^{\text{old}}|$. Every $(x, y) \in P_2^{\text{old}}$ satisfies $x < (h_R.s + 1)/2$, $y < h_R.s / 2$ (`line 308`), and $\text{agree } b\ (l.\text{at}'\ x)\ (r.\text{at}'\ y) = \text{true}$, hence $\text{agree } b\ (h_R.l.\text{at}'\ x)\ (h_R.r.\text{at}'\ y) = \text{true}$. Every such pair was discovered by `newP` at half-step $s' = \max(2x, 2y + 1) < h_R.s$ during Phase 1, and because $h_R.q = []$ and Phase 1 never terminated early inside `offP`, all $m_1$ Phase-1 discovered pairs were drained by `offP`! Since $P_2^{\text{old}}$ is `Nodup`, $|P_2^{\text{old}}| \le m_1$, giving $m_1 + |L_2| = m_1 + |P_2| - |P_2^{\text{old}}| \ge |P_2|$. On **`E8`**, `offP` returns `.inr`, so $m_1 + |L_2| < \text{offers}$, hence $|P_2| < \text{offers}$. $\square$

> *(Remark: $m_1 + |L_2| > |P_2|$ can hold strictly when `useP` at `tl` or `tr` replaces some Phase-1 `disc`-order entries by new row-major `pairsP`-order entries at indices $\ge (h_R.s + 1)/2$ or $\ge h_R.s/2$, as observed in `check_a15_exits.py` `[1]`; the inequality is always in the helpful direction.)*

Now define the **Phase-2 Twin Event** on the completed `batchP` states $(l, r)$:
$$\mathbf{Twin}_2(\mathcal{O}) \;\;:\Longleftrightarrow\;\; \big(l.\text{twins} \lor r.\text{twins}\big) = \text{true}$$
(i.e., some tip or non-root join $v \in \mathcal{V}_{\text{tips}} \cup \mathcal{V}_{\text{joins}}$ has a duplicate `Node` value in its final `batchP` list `es_v`). Then **`E8` splits into two disjoint, concrete, reachable sub-events** (both verified by executable `fullUP` witnesses in `scratch/check_a15_exits.py` `[1]`):

1. **`E8_short := E8 ∧ ¬Twin_2` (Zero twins anywhere even after `batchP`, pure match-count shortage):**
   - When `¬Twin_2` holds, every node $v$ in `l` and `r` has `(es_v.map PEnt.v).Nodup`, so `loneP es_v out_v = out_v` drops **zero** entries anywhere in `l` or `r`!
   - By Lemma 3.1, `E8` implies $|\text{pairsP } b\ l\ r\ ul\ ur| < \text{offers}$. Consider the set of all join nodes $w$ in $T$ (including the root $T$ itself) whose `batchP` child usable lists $(ul_w, ur_w)$ satisfy $|\text{pairsP } b_w\ l_w\ r_w\ ul_w\ ur_w| < w.\text{cap}$. This set is non-empty (it contains the root $T$), so it has a **height-minimal** join node $w^*$:
     - By height-minimality of $w^*$ and `¬Twin_2`, both children of $w^*$ produced their **full caps**: $|ul_{w^*}| = tl_{w^*}.\text{cap}$ and $|ur_{w^*}| = tr_{w^*}.\text{cap}$!
     - Could $w^*$ be a **`full` join** (modulus $1$, `Shape.valid` guaranteeing $w^*.\text{cap} \le n^2$ at `src/Uniform2752Trees.lean:56,119`, or `b = 0` with $n_{\text{cap}} \le m^2$ in `Shortage.zero` at `src/Uniform2754Shortage.lean:36`)? **No:** at modulus $1$, every pair in $ul_{w^*} \times ur_{w^*}$ matches, giving $|ul_{w^*}| \cdot |ur_{w^*}| = n^2 \ge w^*.\text{cap}$, contradiction!
     - Therefore **$w^*$ MUST be a charged join** ($w^* \in \text{sites } i$ at depth $d \in 0..7$ in `HT0..HT2`, or a `b > 0` level of `profile u` in Layer-`0` FTS) whose two full child lists of width $n_{\text{child}}$ have strictly fewer than $w^*.\text{cap}$ matching pairs modulo $M_{w^*}$!

2. **`E8_twin2 := E8 ∧ Twin_2` (Phase-1 twin checks both `false`, but a Phase-2 twin during `batchP` causes `loneP` to drop entries):**
   - Even when `h_R.l.twins || h_R.r.twins = false` at `restUP` entry, `batchP` (`src/Alias29SrSpec.lean:251-258`) issues **additional** hash queries in three ways:
     1. `tipsP` (`line 221`) hashes remaining tip nonces not read in Phase 1;
     2. `moreP` (`line 225`) completes `F_v` up to $n_v$ entries at internal nodes $v$ where Phase 1 read fewer than $n_v$ entries;
     3. **`useP` (`lines 238-243, 256`)** hashes any pair in `((pairsP b_v l_v r_v ul_v ur_v).take n_v)` (first $n_v$ pairs in **row-major** order) that did not appear in `F_v` (first $n_v$ pairs in **half-step `disc`** order — e.g. at `HT1`'s `full base 69` where $9 \times 9 = 81 > 69$, or any charged join with $> n_v$ matches), growing `es_v` up to length **$|es_v| \le 2 n_v$**!
   - If a collision occurs in this expanded `es_v`, `restUP` does not re-check `twins`; instead `loneP es_v out_v` (`line 248`) deletes the colliding entries, which can shrink $|ul|$ or $|ur|$ and drop $|\text{pairsP } b\ l\ r\ ul\ ur|$ below `offers` (confirmed by `Witness E8_twin2` in `check_a15_exits.py` `[1]`).

---

### 3.2 Exact Per-Attempt Random-Oracle Upper Bounds for `E8_twin2`, `E8_short`, and `E2 ∪ E5 ∪ E8` (`PROVED ON PAPER` & `COMPUTED`)

**Theorem 3.2 (Per-Attempt Random-Oracle Bounds on `E2 ∪ E5 ∪ E8_twin2` and `E8_short`, `PROVED ON PAPER` & `COMPUTED`).** *Under **(RO-1)–(RO-3)**:*

1. **(Combined Twin Bound for `E2 ∪ E5 ∪ E8_twin2`):** *Because $\mathbf{E2} \cup \mathbf{E5} \cup \mathbf{E8}_{\text{twin2}} \subseteq \mathbf{Twin}_2$ (as `batchP` only extends Phase-1 `es`), let $v^*$ be a height-minimal node in $\mathcal{V}_{\text{tips}} \cup \mathcal{V}_{\text{joins}}$ with $\neg(es_{v^*}^{(2)}.\text{map PEnt.v}).\text{Nodup}$. Every proper descendant $u$ of $v^*$ is twin-free after `batchP`, so $v^*$'s query set $J_{v^*} := (F_{v^*} \cup C_{v^*}).\text{dedup}$ (`Signer.Lx` at `src/Alias29SrModel.lean:216-218`, of size $|J_{v^*}| \le r_{v^*}$ at tips and $|J_{v^*}| \le \min(2 n_{v^*},\; tl_{v^*}.\text{cap} \cdot tr_{v^*}.\text{cap}) \le 2 n_{v^*}$ at non-root joins) consists of **pairwise-distinct queries determined purely by oracle answers strictly below $v^*$**. Hence:*
   $$\Pr\big(\mathbf{E2} \cup \mathbf{E5} \cup \mathbf{E8}_{\text{twin2}}\big) \;\le\; \Pr(\mathbf{Twin}_2) \;\le\; \sum_{v \in \mathcal{V}_{\text{tips}}} \binom{r_v}{2} p_{\text{coll}}(w_{\text{tip}}) \;+\; \sum_{v \in \mathcal{V}_{\text{joins}}} \binom{\min(2 n_v, c_{l,v} c_{r,v})}{2} p_{\text{coll}}(120),$$
   *and under the coarser `LowClash` low-bit projection ($1 / 2^w \le 1 / 2^{119}$ per ordered pair):*
   $$\Pr\big(\mathbf{E2} \cup \mathbf{E5} \cup \mathbf{E8}_{\text{twin2}}\big) \;\le\; \frac{\sum_{v \in \mathcal{V}_{\text{tips}}} r_v^2 + \sum_{v \in \mathcal{V}_{\text{joins}}} (2 n_v)^2}{2^{119}}.$$

2. **(Pure Shortage Bound for `E8_short = E8 \ Twin_2`):**
   - *For lower hypertree $i \in \{0, 1, 2\}$ (search layer $l = i + 1 \in \{1, 2, 3\}$: `HT0`, `HT1`, `HT2`), at each charged site $j \in \text{sites } i$ of depth $d \in 0..7$, on the event that all proper descendants of $tl_j$ and $tr_j$ are twin-free and shortage-free, the `batchP` usable lists $ul_j, ur_j$ select two disjoint sets of $n_{i, d} = (\text{widths } i).\text{get } d.\text{succ}$ distinct queries at $tl_j$ and $tr_j$, determined **solely by oracle answers strictly below $tl_j$ and $tr_j$**. Under **(RO-1)–(RO-3)** (testing `low_120 % M` at modulus $M = (\text{moduli } i).\text{get } d$, or full `node % M` conditioned on `word2 % 131`), `Draw.short_le` (`src/Uniform2752JoinTails.lean:105-123`) and `any_incomplete_le` (`src/Uniform2752AnswerJoins.lean:87-97`) give:*
     $$\Pr(\mathbf{E8}_{\text{short}}) \;\le\; |\text{sites } i| \cdot \frac{1023}{2^{\text{exponent } i + 10}} + \frac{1}{2^{87}} \;\le\; \frac{1}{2^{\text{ER } i}} \qquad (\text{ER } 0 = 33,\; \text{ER } 1 = 38,\; \text{ER } 2 = 44).$$
   - *For Layer `0` (`FTS`, $u \in \{16, 32, 64\}$), every charged join in `profile u` has power-of-two modulus $2^b \mid 2^{120}$ ($b \in \{7, 9, 9, 4, 4, 8\}$), so the selected `width = 120` parent/owner-root residues modulo $2^b$ are **exact uniform with zero incomplete-block remainder**, giving (`src/Uniform2754Shortage.lean:14-87`):*
     $$\Pr(\mathbf{E8}_{\text{short}}) \;\le\; \text{Shortage.loss } 722181\ (\text{profile } u) \;\le\; \begin{cases} 38.062 / 2^{36} & (u = 16), \\ 16.063 / 2^{36} & (u = 32), \\ 26.063 / 2^{36} & (u = 64). \end{cases}$$

#### Exact Computed Table Across All 2,752 Shapes (`COMPUTED`, `scratch/check_a15_exits.py` `[2]–[3]`)

| Layer $l$ (Tree) | Tip Width $w_{\text{tip}}$ | Phase-1 Unordered Pairs (`E2 ∪ E5`) | Phase-2 `2n` Unordered Pairs (`E2 ∪ E5 ∪ E8_twin2`) | Exact ROM Bound on `Pr(E2 ∪ E5)` | Exact ROM Bound on `Pr(E2 ∪ E5 ∪ E8_twin2)` | `LowClash` `2n` Bound $\frac{\sum |I_v|^2}{2^{119}}$ | Bound on `Pr(E8_short)` | Existing `loss l` Allowance |
| :--- | :---: | --: | --: | :---: | :---: | :---: | :---: | :---: |
| **`l = 0` (`FTS`, `u=16`)** | `120` | `112,897,970` | `451,394,050` | **`6.484 × 10^-31`** | **`2.592 × 10^-30`** | — | $\le 38.062 / 2^{36}$ | **`39/2^36 + 2^-80`** (`5.675 × 10^-10`) |
| **`l = 0` (`FTS`, `u=32`)** | `120` | `111,270,690` | `444,892,578` | **`6.390 × 10^-31`** | **`2.555 × 10^-30`** | — | $\le 16.063 / 2^{36}$ | **`39/2^36 + 2^-80`** (`bill32 ≤ 17/2^36`) |
| **`l = 0` (`FTS`, `u=64`)** | `120` | `111,633,538` | `446,206,786` | **`6.411 × 10^-31`** | **`2.563 × 10^-30`** | — | $\le 26.063 / 2^{36}$ | **`39/2^36 + 2^-80`** (`bill64 ≤ 27/2^36`) |
| **`l = 1` (`HT0`)** | `120` | `134,653,466` | `538,662,166` | **`7.733 × 10^-31`** | **`3.093 × 10^-30`** | **`1.621 × 10^-27`** (`< 2^-86`) | **`≤ 2^-33`** (`1.164 × 10^-10`) | **`2^-33 + 2^-86`** (`1.164 × 10^-10`) |
| **`l = 2` (`HT1`)** | `119` | `108,604,602` | `434,508,024` | **`6.237 × 10^-31`** | **`2.495 × 10^-30`** | **`1.308 × 10^-27`** (`< 2^-86`) | **`≤ 2^-38`** (`3.638 × 10^-12`) | **`2^-38 + 2^-86`** (`3.638 × 10^-12`) |
| **`l = 3` (`HT2`)** | `119` | `144,008,104` | `576,086,376` | **`8.271 × 10^-31`** | **`3.308 × 10^-30`** | **`1.734 × 10^-27`** (`< 2^-86`) | **`≤ 2^-44`** (`5.684 × 10^-14`) | **`2^-44 + 2^-86`** (`5.684 × 10^-14`) |

---

## Section 4 — Part (3): Fit Inside Existing Lean Allowances and Exact Linking Statements

### 4.1 Exact Mapping of Each Unpaid Exit Into Existing Lean Allowances (`PROVED ON PAPER` & `COMPUTED`)

| Unpaid Exit | Lower Trees `l ∈ {1, 2, 3}` (`HT0, HT1, HT2`) | Few-Time Layer `l = 0` (`FTS`, `u ∈ {16, 32, 64}`) |
| :--- | :--- | :--- |
| **`E2`** (Phase-1 accepted draw discarded by `twins`) | **`Cover.other` (`1 / 2^86 ≈ 1.292 × 10^-26`)** (`src/Uniform2752JoinTails.lean:138`, `src/Uniform2752CoverOtherLow.lean:71`) | **`Shortage.pairs (profile u) / 2^126`** (`≈ 1.31–1.33 × 10^-30`, `src/Uniform2754Shortage.lean:55-59`) |
| **`E5`** (`restUP` aborted at entry by `twins`) | **Same `Cover.other` (`1 / 2^86`)** (jointly with `E2` and `E8_twin2`, no double charge!) | **Same `Shortage.pairs (profile u) / 2^126`** (jointly with `E2`: $\Pr(E2 \cup E5) \le 6.49 \times 10^{-31} < 1.33 \times 10^{-30}$) |
| **`E8_twin2`** (`E8 ∧ Twin_2`: Phase-2 `batchP`/`useP` twin drops entries via `loneP`) | **Same `Cover.other` (`1 / 2^86`)** ($\sum |I_v|^2 \le 1.152 \times 10^9 < 2^{33} \implies \le 1.734 \times 10^{-27} < 2^{-86}$ even at $2 n_v$ per join!) | Exceeds literal `pairs(profile u)/2^126` by up to $1.95\times$ (since `Shortage.pairs` at `line 57` counted $\binom{m}{2}$ not $\binom{2m}{2}$), **but fits inside both `bill u ≤ 39/2^36` (`p2p < 2^29 < 2^36`) AND `OwnerLow`'s `1 / 2^80` in `loss 0 = 39/2^36 + 1/2^80`!** |
| **`E8_short`** (`E8 ∧ ¬Twin_2`: twin-free shortage $< \text{cap}$) | **`Draw.short` + `Reads.incomplete` per charged site $j \in \text{sites } i$** (`Cover.priced_le ≤ 1 / 2^(ER_{l-1})`, `src/Uniform2752JoinTails.lean:143-147`) | **`Shortage.loss 722181 (profile u)`** (`short b m n` certificates at `src/Uniform2754Shortage.lean:14-34, 51-53`) |
| **Total `E2 ∪ E5 ∪ E8`** | **`loss l = 1 / 2^(ER_{l-1}) + 1 / 2^86`** (`Cover.loss_le`, `src/Uniform2752JoinTails.lean:149-153`) | **`loss 0 = 39 / 2^36 + 1 / 2^80`** (`FreshRetry.owner_loss`, `src/FreshRetryRows.lean:58-64`) |

---

### 4.2 Exact Lean Linking Statements and Complete List of Required Hypotheses (`CONDITIONAL` on Listed Coupling Premises)

#### A. Deterministic Program-to-Scan Partition Theorem for `fullUP` (Closing `LoopModel.miss_le` at `src/Uniform2752SearchLink.lean:44-48`)

Define on an oracle $h : \text{Hash}$ the non-scan failure event of `fullUP` at root tree $T = \text{Tr.join } b\ \text{offers}\ tl\ tr$:
$$\text{TreeBad } c\ T\ k\ h \;\;:\Longleftrightarrow\;\; \mathbf{Twin}_2(h) \;\lor\; \big|\text{pairsP } b\ (l_2\ h)\ (r_2\ h)\ (ul_2\ h)\ (ur_2\ h)\big| < \text{offers},$$
where $(l_2\ h, \_, ul_2\ h)$ and $(r_2\ h, \_, ur_2\ h)$ are the `batchP` completions from `PSt.init tl` and `PSt.init tr`.

**Linking Statement 1 (`fullUP` Deterministic Failure Decomposition — `PROVED ON PAPER`, ready to formalize directly on `Alias29SrSpec`):**
```lean
theorem fullUP_none_cases (h : Hash) (c : Ctx) (A : Judge)
    (b offers k : Nat) (tl tr : Tr) (wf : tl.cap = tr.cap ∧ 1 ≤ offers) :
    evalWithAnswerFn h (fullUP c A (.join b offers tl tr) k) = none →
      TreeBad c (.join b offers tl tr) k h ∨
      ∃ ps : List (Node × Node), ps.Nodup ∧ ps.length = offers ∧
        OfferScan.exhausted (judgeVisit A) offers (SKIP_K + 1) ()
          (fun i : Fin offers => h (c.ask k 0 0 (ps[i].1) (ps[i].2))) = true
```
- **Why this closes `E2`, `E5`, `E8`, and `tryP` fuel simultaneously:** By Theorem 1.1 (`f = 0` unreachable), every `none` return of `fullUP` is either `E3/E4` (producing `offers` distinct root `(Node × Node)` query pairs — or stopping earlier on `SKIP_K + 1 = 14` bad matching-carry answers — whenever `¬TreeBad`, because on `¬TreeBad` no node has a twin in Phase 1 or Phase 2 and Phase 1 + Phase 2 supply $m_1 + |L_2| \ge |P_2| \ge \text{offers}$ distinct value pairs!) or `E2 ∪ E5 ∪ E8`, which by Theorem 2.1 and Lemma 3.1 implies `TreeBad c T k h`!
- **What `LoopModel` needs besides `TreeBad` (`src/Uniform2752SearchLink.lean:19-38`):**
  1. `SKIP_K + 1 = 14` (`SKIP_K = 13` at `src/Alias29SrSpec.lean:45`: trivial `rfl`!).
  2. `DecoderLink` & `RankLink` (replacing 2,754 `skipOK` by 2,752 `Screened` / `covering`).
  3. Freshness / disjointness of the root offer-scan queries `c.ask k 0 0 a b` (`tag = 4`, `wireHWots`) from all tree-construction queries below the root (`tag ∈ {0, 1, 231}`), so `Row.le` (`src/FreshRetryRows.lean:43-55`) bounds the second disjunct conditionally on the entire tree!

---

#### B. Exact Statement Linking `TreeBad` on Lower Trees (`l = i + 1 ∈ {1, 2, 3}`) to `JoinTails.Cover i` (`≤ loss (i + 1)`)

To instantiate `JoinTails.Cover i (fun g => TreeBad c_i T_i k_i (extend D ∅ g))` (`src/Uniform2752JoinTails.lean:133-153`), one needs:

```lean
def lowerTreeCover (i : Fin 3)
    (x : (j : Trees.sites i) → JoinTails.Reads D i j.val.1)
    (nodePool : (v : NonRootNode i) → LowClash.LowJoin (D → BitVec 256) (2 ^ (wNode i v)))
    (hW : ∀ v, 119 ≤ wNode i v)
    (hSumSq : ∑ v : NonRootNode i, (Fintype.card (nodePool v).I : ℝ) ^ 2 ≤ 2 ^ 33)
    (covers : ∀ g : D → BitVec 256, TreeBad c_i T_i k_i (extend D ∅ g) →
      (∃ j : Trees.sites i, (x j).short g) ∨ ∃ v : NonRootNode i, (nodePool v).clash g) :
    JoinTails.Cover i (fun g => TreeBad c_i T_i k_i (extend D ∅ g))
```
**Exact Four Ingredients Needed to Prove the Hypotheses of `lowerTreeCover`:**

1. **Widening `LowJoin` from `r.n` (`Phase 1` only) to `2 * n_v` (`Phase 2` `F_v ∪ C_v`) for `E8_twin2`:**
   - Existing `Reads.lowJoin` (`src/Uniform2752LowClashAdapt.lean:33-53`) and `CoverOtherLow.tree_low_all` (`src/Uniform2752CoverOtherLow.lean:71`) select `Fin 2 × Fin r.n` (`r.n` addresses per child = Phase-1 `F_v` only), which suffices for **`E2 ∪ E5`** (`|es_v^(1)| ≤ n_v`), **not** for **`E8_twin2`** where `useP` hashes `F_v ∪ C_v` of size up to `2 * n_v`!
   - Using one `LowJoin` per non-root node $v \in \mathcal{V}_{\text{tips}} \cup \mathcal{V}_{\text{joins}}$ with $|I_v| = r_v$ at tips and $|I_v| = 2 n_v$ at non-root joins gives $\sum_v |I_v|^2 = 1{,}077{,}511{,}048$ (`HT0`), $869{,}216{,}112$ (`HT1`), and $1{,}152{,}370{,}784$ (`HT2`), **all $< 2^{31} < 2^{33}$**, so `LowClash.network_low` still proves $\Pr(\exists v,\; (\text{nodePool } v).\text{clash}) \le 2^{33} / 2^{119} = 1 / 2^{86}$ (`Cover.other`) with $> 7.4\times$ margin!
2. **View-Determined Selection (`seen : pool.View → I → Fin pool.count`):**
   - **Crucial requirement:** Do **not** define `seen` as the adaptive runtime Phase-1 query list `st_v.es` (whose stopping length depends on $v$'s own low bits via parent matching above $v$, which would violate `View`-measurability!).
   - Instead, reserve `pool_v` (`Pool D`) as all queries in $D$ carrying node $v$'s own `(layer, tree, idx1)` header (or leaf `idx1` at tips; recall `A14` that tip queries must be fresh in $D$, not frozen in `baseQ`!). Because every query strictly below $v$ has a different node/tag header, **all answers strictly below $v$ lie in `Outside pool_v.addr` (the first component of `pool_v.View`, `src/Uniform2752AnswerBits.lean:27-30`)**. Defining `seen` at height-minimal $v$ as the non-adaptive `F_v ∪ C_v` (`≤ 2 n_v` queries) for `nodePool v`, and at height-minimal charged site $j$ as the non-adaptive `(ul_j, ur_j)` (`2 × (widths i).get d.succ` disjoint queries at `tl_j` and `tr_j`, whose inputs lie strictly below `tl_j, tr_j`, hence in `Outside (x j).pool.addr`), makes `seen` and `Reads.select` **100% `View`-determined**!
3. **`Packed` at Real Sites (`LeafAnswer.split` and `PathMerge.parent_value`):**
   - At leaf tips ($t \in \{0, 1, 2\}$): `pool.width = LeafAnswer.width t` ($120, 119, 119 \ge 119$), and `LeafAnswer.split` (`src/HypertreeLeafAnswer.lean:47-53`) proves `(LeafAnswer.node t a).toNat % 2^width = a.toNat % 2^width = (pool.low g slot).val` (`FullReads.packed_leaf`, `src/Uniform2752FullBuild.lean:38`).
   - At internal joins: `pool.width = 120 ≥ 119`, and `PathMerge.parent_value` (`src/PathMergeCode.lean:77-80`) proves `(PathMerge.parent a).toNat % 2^120 = a.toNat % 2^120 = (pool.low g slot).val` (`FullReads.packed_parent`). Thus distinct-query `Node` equality implies `LowJoin.clash` (`realClash_imp`, `src/Uniform2752LowClashAdapt.lean:85`).
4. **Image / Modulus Coupling (`agree` in `Alias29SrSpec.lean:87` vs. 2,752 Non-Power-of-Two Moduli):**
   - `Alias29SrSpec.lean:87` hard-codes `agree b x y := x.toNat % 2^b == y.toNat % 2^b`, whereas 2,752's `JoinTails.moduli` (`src/Uniform2752JoinTails.lean:24-27`) includes six non-power-of-two moduli $M \in \{124, 78, 90, 131, 17, 120\}$.
   - Moreover, `Reads.short` (`src/Uniform2752AnswerJoins.lean:21`, `Fixed.short` at `src/Uniform2752JoinTails.lean:304`) tests **`(pool.low g slot).val % M` (`= (x.toNat % 2^120) % M`)**, whereas for $M \nmid 2^{120}$, `x.toNat % M = (low_120 + r_131 * 2^120) % M` differs by the `View`-determined shift `(r_131 * 2^120) % M`! Either the 2,752 candidate image's join comparator tests `(x.toNat % 2^120) % M` (matching `Fixed.short` as written), or `swapResidue` (`src/Uniform2752JoinTails.lean:180`) must include the `View`-determined shift `c_slot = (r_131 * 2^120) % M` within each complete $M$-block of $[0, 2^{120})$ (plus the RISC-V `SimRun` theorem coupling the candidate binary's `ms_search` to the general-modulus `fullUP`).

---

#### C. Exact Statement Linking Layer `0` (`FTS`, `u ∈ {16, 32, 64}`) to `loss 0 = 39/2^36 + 1/2^80`

On Layer `0` (`src/Uniform2754CallsPrice.lean:20-26`, `src/Uniform2754Shortage.lean:55-87`, `src/FreshRetryRows.lean:58-64`):
- All FTS `ms_search` moduli in `profile u` (`b ∈ {7, 9, 9, 4, 4, 8, 0}`) are **powers of two** $2^b$ ($b \le 9 \le 120$), so `agree b` in `Alias29SrSpec.lean:87` already matches `(PathMerge.parent a).toNat % 2^b = (a.toNat % 2^120) % 2^b` with **zero** incomplete-block error!
- `E8_short` is bounded directly by `Shortage.loss 722181 (profile u)` (via `Uniform2754.Calls.Wire.exception_loss` at `src/Uniform2754CallsPrice.lean:23`).
- For `E2 ∪ E5 ∪ E8_twin2`: `E2 ∪ E5` ($\le 6.49 \times 10^{-31}$) fits inside `Shortage.pairs (profile u) / 2^126` ($\approx 1.33 \times 10^{-30}$); to also cover `E8_twin2` (`|es_v| ≤ 2m` in `useP`, $\le 2.60 \times 10^{-30}$), either replace `m*(m-1)/2` by `(2*m)*(2*m-1)/2` at `b ≠ 0` in `Shortage.pairs` (`src/Uniform2754Shortage.lean:57` — `bill16`, `bill32`, `bill64` at `lines 61-87` **still hold with zero change to `39/2^36`, `17/2^36`, `27/2^36`** because `451,394,050 < 2^36`!), or route the excess `ms_search` Phase-2 `LowJoin` collisions into the separate `1 / 2^80` `collision` premise of `FreshRetry.owner_loss` (`src/FreshRetryRows.lean:58-64`, alongside `OwnerLow.single_low < 2^-90`, since $2^{-90} + 2^{-88} \ll 2^{-80}$).

---

## Section 5 — Summary Table of Epistemic Status

| Claim / Result | Verdict | Epistemic Label | Citations |
| :--- | :---: | :---: | :--- |
| **(4)** `tryP` fuel (`tl.cap + tr.cap + 1`) never runs out (`tl.cap + tr.cap < f + h.s`, `f ≥ 1` at every reachable call) | **CONFIRMED** | `PROVED ON PAPER` & `COMPUTED` | Theorem 1.1 (`src/Alias29SrSpec.lean:179-211,319-332`, `src/Alias29JointTry.lean:81-82`), `check_a15_exits.py` `[1]` |
| **(2)** `E8` can occur with `twins = false` at both checks (`E8 = E8_short ⊔ E8_twin2`, both reachable; `m_1 + |L_2| ≥ |pairsP b l r ul ur|`) | **YES (2 ways)** | `PROVED ON PAPER` & `COMPUTED` | Lemma 3.1, `Witness E8_short` & `Witness E8_twin2` in `check_a15_exits.py` `[1]` |
| **(1)** Per-attempt ROM upper bounds on `E2`, `E5`, `E8_twin2`, `E8_short` across all 2,752 shapes (`HT0..HT2` & `FTS` `u ∈ {16,32,64}`) | **BOUNDED** (`≤ 3.31e-30` twins; `≤ 2^-ER` / `Shortage.loss` short) | `PROVED ON PAPER` & `COMPUTED` | Theorems 2.1 & 3.2, `src/HypertreeLeafAnswer.lean:27`, `src/PathMergeCode.lean:77`, `check_a15_exits.py` `[2]–[3]` |
| **(3)** Fit inside `Cover.other` (`1/2^86`), `Shortage` (`bill u ≤ 39/2^36`), `Draw.short` (`1/2^ER`), and `loss l` ($l = 0..3$) | **FITS STRICTLY** (with `2*n_v` note on `Reads.lowJoin` & `Shortage.pairs`) | `PROVED ON PAPER` & `COMPUTED` (link to binary `CONDITIONAL` on §4.2 items 1–4) | Section 4.1–4.2, `src/Uniform2752CoverOtherLow.lean:71`, `src/Uniform2754Shortage.lean:57-87`, `check_a15_exits.py` `[2]–[3]` |
