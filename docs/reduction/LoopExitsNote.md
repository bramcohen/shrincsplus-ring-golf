# Unpaid Exits (`E2`, `E5`, `E8`), Fuel Invariant of `fullUP`, and Bottom-Join Leaf-Twin Bad Set (`Part 5`)

**Status: UNREFEREED.** Written by a math worker; no second reader has checked it yet. Do not cite any claim below as established. Labels such as `PROVED ON PAPER` and `COMPUTED` are the writer's own.  
**Date:** 2026-12-25 (v1.1 — adds Part `(5)`: exact measure of lower-tree bottom-join leaf-twin bad set $B_{\text{leaf}}$ and proof of the conditional lower-row shortage cover outside $B_{\text{leaf}}$)  
**Companion Standalone Verifier:** `check_a15_exits.py` (the writer's own script, not in this repository and not run by anyone else) (exact executable port of `Alias29SrSpec.lean` + exact rational random-oracle, `LowClash`, and `Part (5)` birthday/product measures across all 2,752 shapes; `signal.alarm(1200)`)  

---

**Revision status.** The writer has since produced a revision answering both second reads below (certified layer-0 figures, the 2^-80 route dropped, rows for the searched layer-0 tree, the clash bound as its own instantiation, the three leaf-width variants, no once-per-key home for the bad set). It has not been second-read and is not yet published; the text below the two reads is the earlier revision.

## Second read: sections 1 to 4

A second reader checked sections 1 to 4 against the sources by hand (no Lean run, no script; the writer's script is not in the repository, so nothing labelled `COMPUTED` and neither executable witness has been second-read).

**Agreed.** The fuel theorem (Theorem 1.1) and its invariant; the five-way exit partition; Lemma 3.1 including its step 3 (the discovery half-step `max(2x, 2y+1)` is right, the partner ranges are not truncated, and `useP` only appends above the first-phase prefix, so a pair the index test counts as old really was offered); the split of the running-out exit into shortage and second-phase repeat; the bound of twice the cap on a completed list; every cell of the pair-count table for the three lower trees, reproduced to the digit, including the irregular second tree. Excluding the root's own list is correct for these three exits.

**Disagreements, most serious first.**

1. The layer-0 shortage figures (38.062, 16.063, 26.063 in units of 2^-36) cannot be reproduced from main. The certified values are 38.962, 16.983 and 26.974, so the headroom under the 16-owner bill is 0.038 units, not about 0.94: the note overstates it about 25 times.
2. The alternative of routing the extra repeat mass into the 2^-80 term of the layer-0 loss is not available: `TopTree.bill_le_loss` matches that term exactly and `FreshRetry.owner_loss` consumes it for a separate event. Only the route through the bill's pair term works (and it does: the re-counted pair total stays under 2^36).
3. The "more than 7.4 times margin" for the low-bit clash bound is from the note's exact per-node sums. The theorem on main (`CoverOtherLow.tree_low_all`) carries a cruder per-site bound with 1.274 times margin, so widening the selection is a new instantiation with the exact sum, not a reuse. The prose also asks for twice the width per child while the table uses twice the cap per node.
4. The factor 1.95 is 4 (from the re-count) times 64/131 (the 2^-126 stand-in against the true per-pair rate), not the ratio of the two binomials.
5. Lemma 1.2(3) is mis-stated: the inner fuel can run out; what holds is that the return value is the same either way. The equal-caps detour is unnecessary, and is cited from `Shape`, not from the trees the loop runs on (the fact is true there, by `shape` in `Alias29SrContext` and the deep counts being multiples of 4).
6. The layer-0 rows use the priced owner tree throughout (the cells equal `Shortage.pairs (profile u)` exactly, with its weight of 8 at zero-bit levels), by a different method from the lower-tree rows. They say nothing about the tree the program searches at layer 0.
7. 2^64 mod 131 is 65 (corrected in the revision). The tip-width prose (119 bits at two layers) does not match the program, whose value function keeps 120 bits at every node; the table uses 120 throughout.

**Missing from the link list.** The coupling of the run to the oracle (still a hypothesis); the identification of the program's node values with the packed ones the `Packed` lemmas are about; the judge being hard-wired on the machine side; the gating of the shortage charge on both children being full, which is why the two halves of the split cannot be loosened independently (the full-join exclusion has zero slack: 64 = 8 x 8 and 9 = 3 x 3); the cross-attempt query sharing. Also: the completion step can return a short list for a fuel reason, which the note does not mention (it only lowers counts).

## Second read: section 5 (the row-cover repair)

Same reader, same method (hand arithmetic against the sources; the writer's script was not run).

**Agreed.** Every count and measure in Theorem 5.1: the tree counts against the digest layout, the bottom joins per tree (256, 496, 256, including the irregular second tree), the slots and pairs, the three layer measures, both totals, and the exact rational 392,548,965/(131 x 2^106). The three per-node sums. The pullback step of Theorem 5.2 (painting the locked rows is a function of a pool's view when the pool's addresses lie outside the locked set), checked against `Refresh.paint` and `Pool.View`. The case analysis of Lemma 5.1 against `Digest.used` and `excludes`.

**Disagreements, most serious first.**

1. **The bad set has no home if charged once per key.** `JoinTails.Cover` has no exceptional-set field, so a conditional cover must pay for its condition inside `other` (2^-86). The once-per-key slot is `eK` in `eK + 2^256 * eT <= FAILURE`, with `eK <= 717/2^142`, and `top_search_room` is an equality: at most about 2^-128.2 is unallocated. Against that, 2^-95.47 is too large by about 2^32.7 and 2^-84.49 by about 2^43.7. The shared-layers figure would fit inside `other` (about 7/8 of it is free once the clash term is instantiated exactly), but only if the bad set is an event on the attempt's own redrawn rows; the theorem states it on the frozen table, which is once per retry chain. So the viable routes are: show the shared leaf rows are redrawn per attempt, or do not freeze them. Whether the two shared layers' leaf rows need to be in the base at all is the question to settle.
2. **The leaf width at layer 0 is not settled.** 120/119/119 is right for the object the note names (`FullJoinBuild` uses `LeafAnswer.node`). But main has three leaf value functions that disagree at layer 0: `LeafAnswer.node` (120), `Alias29TreeDouble.leafNodeOf` with `DBL` constantly true (119 at every layer), and `merkleNodeOf` (120 at every node, what the search loop uses). Under the second the dominant layer doubles and the total is 2^-83.49. `DBL` constantly true also contradicts the verification plan (layer 0 single; the block budget cannot afford doubling it). The shared-layers figure 2^-95.47 is unaffected.
3. **Bottom-up stopping is an assumption about an object main never defines.** `visit` is a bound variable everywhere and `foot` a supplied parameter; no theorem relates a stage value to the queries a run issues. Lemma 5.1 also words the disjointness premise of `RowsCoverOff` as something that premise guarantees; it is a hypothesis to be supplied, which the lemma argues for.
4. **The clash bound is not a reuse.** `tree_low_all` has hypotheses (at most 1023 full joins, at most 18 addresses each) that the note's per-node family violates, and the note's sums are exactly twice the per-site sums main prices. With exact per-site sums the bound holds with about 15 times margin (2^-89.9); it needs its own instantiation.
5. Not checked by either reader: that distinct places give distinct `tree` fields in the query encodings, on which every case of Lemma 5.1 rests.
6. Nits: the independence shift is below 2^-214.5, not 2^-226; the `.third` case needs the remark that the third component is part of the second.

## Third read: the leaf value function, and what the base is for

Same reader, sources only.

**The leaf value function.** Item 7 of the first read above is corrected: the search loop applies `merkleNodeOf` (120 bits) to joins and nonce tips at every layer, but it does not compute leaf nodes; they are supplied to it (`tipsAt` in `Uniform2754ImagesLeaves.lean`, through `Family.Ht.nd` and `htLeafM`), and the supplier is `leafFinM`, the 119-bit function with a second hash call. In the 2,754 signer that holds at every layer: `DBL` is constantly true, the image's mask word is 15, and the layer-0 count in `Alias29PreWork.lean` (line 167) forces the second call at layer 0 by arithmetic (21 x 53 + 1 + 1 = 1115). The 2,752 counting objects use a different plan: `VerifyPlan.candidate` has mask 6 (layers 1 and 2 doubled, layers 0 and 3 single, 2,257 blocks against 2,259), and `LeafAnswer.width` (120, 119, 119, 120) is defined from it. These are two descriptions of two images, the 2,754 one and the 2,752 candidate, and main has no lemma relating `LeafAnswer.node` to either other function. So the note's width 120 at layer 0 is right for the candidate provided the 2,752 signer's leaf routine is single at layers 0 and 3; that routine does not exist, and the 2,754 statements that fix the doubled form at layers 0 and 3 (`Pre.work` and its counts, the sparse-leaf and retained-node statements at layer 3, `lastCalls`) do not carry over.

**The base.** In `RowsCoverOff` the base is an explicit argument with no instance anywhere. By hypothesis only the key event's footprint is forced into it. Nothing on main puts leaf rows there; the note's Theorem 5.2 does, when it instantiates. Rows are kept across attempts by the locked set, whose third component is the footprints of the failed entries: what a failed run read stays for the rest of the retry chain, base or no base. What base membership buys is satisfiability of the disjointness premise: a row shared between a newly selected place and an old failed entry falsifies it unless the row is in the base, and the selection rule excludes a shared tree only after a failure at that tree's own stage, not after an earlier-stage failure. Under the note's account of which stage issues which queries, the weakest base is therefore the key rows plus the shared leaf rows (the note's Case B). `Pre.Work`, which the note cites for the next layer's leaf queries, is a layer-0 machine statement with no consumer outside its own file and forces nothing here. The recorded defect of the off-base condition (false where fixed base rows alone decide a failure) gets worse as the base grows, so of the two routes the one that takes the shared leaf rows out of the base does not aggravate it; it needs the link from a run to its footprint, which main does not have.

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
4. **Part (5) — Bottom-Join Leaf-Twin Bad Set $B_{\text{leaf}}$ (`≈ 2^-84.4851`) and Conditional Lower-Row Cover Outside $B_{\text{leaf}}$ (`PROVED ON PAPER` & `COMPUTED`, Link to 2,752 Binary `CONDITIONAL` on Bottom-Up Lazy Stopping & §4.2 Items 1–4):**
   - **Exact Measure of $B_{\text{leaf}}$:** Across all reachable lower hypertrees in `S0 (Fin 512)` (`209,256,448` `HT0` trees $\times$ `256` bottom joins of $16$ slots at width $120$; `210,944` `HT1` trees $\times$ `496` bottom joins of $6$ slots at width $119$; `412` `HT2` trees $\times$ `256` bottom joins of $16$ slots at width $119$), the exact measure on `BitVec 256` of *"two equal leaf nodes in some bottom join of any lower tree"* is
     $$\Pr(B_{\text{leaf}}) \;=\; 3.693541649254190 \times 10^{-26} \;\approx\; \mathbf{2^{-84.485126}}$$
     (matching the referee's hand count `≈ 2^-84.5` and agreeing with the idealized rational $\frac{392{,}548{,}965}{131 \cdot 2^{106}}$ to $25$ significant digits; if restricted to only the **shared** lower layers `HT1 + HT2`, $\Pr(B_{\text{leaf}}^{(1,2)}) = 1.817136955162308 \times 10^{-29} \approx \mathbf{2^{-95.474248}}$).
   - **Conditional Cover Outside $B_{\text{leaf}}$ — HOLDS:** Outside $B_{\text{leaf}}$, with the shared leaf rows frozen in `base` (either all $\mathcal{Q}_{\text{leaf}}$ or $\mathcal{Q}_{\text{leaf}}^{(1,2)}$) and assuming all `KIND_H_HT = 2` queries of the current visit's lower trees lie outside `lockedRun` (which holds via `RowsCoverOff`'s explicit `Disjoint (foot p st \ base) lockedRun` premise and is discharged by bottom-up lazy stopping, whereas non-lazy pre-querying of unreached stages' `KIND_H_HT = 2` joins would violate it), **every lower row $i \in \{1, 2, 3\}$ satisfies $\Pr_w((\text{row } i).\text{short } w) \le \text{loss } i$** (`Theorem 5.2`).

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
  - Because `low_w` (bits `0..w-1`, $w \le 120$) and `word2` (bits `128..191`) occupy disjoint bit slices of `a : BitVec 256`, they are independent for $a \sim \text{Unif}(\text{BitVec } 256)$. Writing $2^{64} = 131 q + r_0$ ($q = 140{,}814{,}840{,}257{,}324{,}821$, $r_0 = 65$), two independent 256-bit answers $A, B \sim \text{Unif}(\text{BitVec } 256)$ produce equal packed nodes with **exact** probability (`check_a15_exits.py` `[2]`):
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

## Section 5 — Part (5): Exact Measure of the Bottom-Join Leaf-Twin Bad Set $B_{\text{leaf}}$ (`≈ 2^-84.4851`) and Proof of the Conditional Cover Outside $B_{\text{leaf}}$

### 5.1 Exact Definition and Exact Measure of $B_{\text{leaf}}$ on the 2,752 Shapes (`PROVED ON PAPER` & `COMPUTED`)

In the 2,752 candidate (`src/Alias29Masks.lean:7-10`, `src/Uniform2752DigestLayout.lean:15`, `src/Uniform2752Trees.lean:69-105`, `src/HypertreeLeafAnswer.lean:27-34`, `src/Uniform2752FullBuild.lean:27-49`), a digest place $s \in S_0 (\text{Fin } 512) = \text{Fin } 512 \times \text{Fin } 992 \times \text{Fin } 512 \times \text{Fin } 412$ indexes three lower hypertree layers:
- **`HT0` ($l = 0$, Row $i = 1$, shape `ht0`):** indexed by $s.2 \in S_1(\text{Fin } 512)$, giving $N_{\text{trees}}(0) = 992 \times 512 \times 412 = \mathbf{209{,}256{,}448}$ reachable `HT0` trees. Each `ht0` tree has $256$ bottom `full` joins `a = full (.leaf 8) 64` ($53{,}569{,}650{,}688$ bottom joins total), each taking $m_0 = 2 \times 8 = 16$ packed leaf nodes (`LeafAnswer.node 0`, width $w_0 = 120$, $\binom{16}{2} = 120$ unordered pairs per bottom join).
- **`HT1` ($l = 1$, Row $i = 2$, shape `ht1`):** indexed by $s.2.2 \in S_2(\text{Fin } 512)$, giving $N_{\text{trees}}(1) = 512 \times 412 = \mathbf{210{,}944}$ reachable `HT1` trees. Each `ht1` tree has $496$ bottom `full` joins `base = full (.leaf 3) 9` ($240 \times 2$ long-branch $+ 8 \times 2$ short-branch $= 496$; $104{,}628{,}224$ bottom joins total), each taking $m_1 = 2 \times 3 = 6$ packed leaf nodes (`LeafAnswer.node 1`, width $w_1 = 119$, $\binom{6}{2} = 15$ unordered pairs per bottom join).
- **`HT2` ($l = 2$, Row $i = 3$, shape `ht2`):** indexed by $s.2.2.2 \in S_3 = \text{Fin } 412$, giving $N_{\text{trees}}(2) = \mathbf{412}$ reachable `HT2` trees. Each `ht2` tree has $256$ bottom `full` joins `a = full (.leaf 8) 64` ($105{,}472$ bottom joins total), each taking $m_2 = 2 \times 8 = 16$ packed leaf nodes (`LeafAnswer.node 2`, width $w_2 = 119$, $\binom{16}{2} = 120$ unordered pairs per bottom join).

Define the lower-tree bottom-join leaf-twin bad set on $g : D \to \text{BitVec } 256$:
$$B_{\text{leaf}} \;:=\; \Big\{ g : D \to \text{BitVec } 256 \;\Big|\; \exists l \in \{0, 1, 2\},\; \exists \text{tree} \in \mathcal{T}_l,\; \exists u \in \text{BotJoins}(l),\; \exists 0 \le \alpha < \beta < 2 r_l,\; \text{leafNode}_{l, \text{tree}, u, \alpha}(g) = \text{leafNode}_{l, \text{tree}, u, \beta}(g) \Big\}$$
(note that in `FullJoinBuild` at `src/Uniform2752FullBuild.lean:77-131`, $g \in B_{\text{leaf}}$ is **identical** to the union over all lower trees and all `flag = true` bottom `full` joins $f$ of `(b.rf f).realClash (b.fval f) g`!).

**Theorem 5.1 (Exact Measure of $B_{\text{leaf}}$ on `Unif(D → BitVec 256)`, `PROVED ON PAPER` & `COMPUTED`).**
1. *(Mutual independence across all $53{,}674{,}384{,}384$ bottom joins):*
   - On single-call `HT0` ($l = 0$, `VerifyPlan.candidate.leaf 0 = 1`, `src/VerificationStages.lean:19`), each slot $(0, \text{tree}, \text{lf}, \text{nonce})$ reads the final query `wireFoldLeaf` (`packHdr0 0 1 0 lf 0 nonce hiMask`, `word1 = tree`, `src/Alias29TreePackets.lean:15-52`, `src/Uniform2754PackHdrNonce33.lean:18`), which encodes `(tree, lf, nonce)` injectively regardless of the WOTS chain payload `es`.
   - On doubled-call `HT1` and `HT2` ($l \in \{1, 2\}$, `candidate.leaf l = 2`, `src/Alias29TreeDouble.lean:97-115`), `wireLeaf2` (`wireRep KIND_WOTS_LEAF l tree lf 0 j x`) encodes `(l, tree, lf)` in `(w_0, w_1)`; if `j = nonce` is placed in `step` (bits `33..39`), all slots across all trees and nonces have unconditionally distinct `wireLeaf2` queries and are strictly mutually independent (`BitVec 256` draws). *(Even if `j = 0` in `wireLeaf2` and `nonce` appears only in `wireFoldLeaf`, distinct trees/leaves remain unconditionally independent while each intra-leaf pair gains only $(1 - p_{\text{coll}}(119)) \cdot 2^{-256} < 2^{-256}$, shifting $\Pr(B_{\text{leaf}})$ by $< 2^{-226} \approx 9 \times 10^{-69}$, i.e. $42$ orders of magnitude below $\Pr(B_{\text{leaf}})$!)*
2. *(Exact closed-form 1-join birthday rational $p_{\text{bot}, l}$ on `BitVec 256`):* Writing $2^{64} = 131 q + 65$ ($q = 140{,}814{,}840{,}257{,}324{,}821$), the $131 \cdot 2^{w_l}$ packed values split into $N_+ = 65 \cdot 2^{w_l}$ values of probability $p_+ = (q+1)/2^{64+w_l}$ and $N_- = 66 \cdot 2^{w_l}$ values of probability $p_- = q/2^{64+w_l}$, giving for $m = 2 r_l \in \{16, 6\}$:
   $$p_{\text{bot}, l} \;=\; 1 - \sum_{k=0}^{m} \binom{m}{k} \left(\prod_{j=0}^{k-1} (N_+ - j)\right) p_+^k \left(\prod_{j=0}^{m-k-1} (N_- - j)\right) p_-^{m-k},$$
   and global measure
   $$\Pr(B_{\text{leaf}}) \;=\; 1 - (1 - p_{\text{bot}, 0})^{53569650688} (1 - p_{\text{bot}, 1})^{104628224} (1 - p_{\text{bot}, 2})^{105472} \;\in\; \Big[S_1 - \tfrac{1}{2} S_1^2,\; S_1\Big], \qquad S_1 := \sum_{l=0}^2 N_{\text{bot}}(l)\, p_{\text{bot}, l},$$
   with $\frac{1}{2} S_1^2 \approx 6.82 \times 10^{-52}$ (bracketing $\Pr(B_{\text{leaf}})$ to $26$ significant digits, `check_a15_exits.py` `[4]`):

| Layer | Trees $N_{\text{trees}}$ | Bot. Joins / Tree | Slots $2 r_l$ ($\binom{2 r_l}{2}$ Pairs) | Width $w_l$ | Exact 1-Join $p_{\text{bot}, l}$ | Exact Layer Measure | $\log_2$ |
| :--- | --: | :-: | :-: | :-: | :---: | :---: | :---: |
| **`HT0` ($l = 0$)** | `209,256,448` | `256` | `16` (`120`) | `120` | `6.891447797187 × 10^-37` | **`3.691724512299 × 10^-26`** | **`-84.485836`** |
| **`HT1` ($l = 1$)** | `210,944` | `496` | `6` (`15`) | `119` | `1.722861949297 × 10^-37` | **`1.802599859521 × 10^-29`** | **`-95.485836`** |
| **`HT2` ($l = 2$)** | `412` | `256` | `16` (`120`) | `119` | `1.378289559437 × 10^-36` | **`1.453709564130 × 10^-31`** | **`-102.440032`** |
| **All Lower Trees $B_{\text{leaf}}$** | **`209,467,804`** | — | (`6,429,940,162,560` pairs) | — | — | **`3.693541649254190 × 10^-26`** | **`-84.485126`** |
| *Shared Layers Only $B_{\text{leaf}}^{(1,2)}$ (`HT1+HT2`)* | *`211,356`* | — | *(`1,582,080,000` pairs)* | — | — | *`1.817136955162308 × 10^-29`* | *`-95.474248`* |

*(Note: the idealized uniform-`131·2^w` pairwise union bound equals the irreducible rational $\frac{392{,}548{,}965}{131 \cdot 2^{106}} \approx 3.693541649254190 \times 10^{-26} \approx 2^{-84.485126}$, matching the exact `BitVec 256` product measure to $25$ digits and confirming the referee's hand count `≈ 2^-84.5`. Because `¬Digest.used fs p` prevents `HT0` trees from ever being revisited across retries, only `HT1` and `HT2` leaf rows actually need to be frozen in `baseQ`; restricting the bad set to $B_{\text{leaf}}^{(1,2)}$ cuts its measure to $\approx 2^{-95.474}$. Note, however, that both $2^{-84.49}$ and $2^{-95.47}$ still exceed the contest's all-message completeness failure budget `FAILURE = 2^-128` at `src/ShrincsGolf/Parameters.lean:43` if charged directly as a once-per-key failure.)*

---

### 5.2 Proof of the Conditional Cover Outside $B_{\text{leaf}}$ With Shared Leaf Rows Frozen (`PROVED ON PAPER`, Link to Binary `CONDITIONAL` on Bottom-Up Lazy Stopping & §4.2 Items 1–4)

We now **PROVE** that outside $B_{\text{leaf}}$, with the shared leaf rows frozen, each lower row $i \in \{1, 2, 3\}$ (`HT0`, `HT1`, `HT2`) satisfies `JoinTails.Cover (i - 1) ((row i).short)` and hence $\Pr_w((\text{row } i).\text{short } w) \le \text{loss } i$ — **provided** all `KIND_H_HT = 2` Merkle-join queries of the current visit's lower trees lie outside `lockedRun` (which is guaranteed by `RowsCoverOff`'s explicit premise `∀ st, Disjoint (foot p st \ base) (lockedRun s base foot fs)` at `src/Uniform2752FreshFromQuotes2.lean:64`, and is discharged in practice by **bottom-up lazy stopping**).

**Lemma 5.1 (Why Bottom-Up Lazy Stopping Keeps All `KIND_H_HT = 2` and `wireHWots` Queries of $p$ Outside `lockedRun`, `PROVED ON PAPER`).** *Let $\text{base}$ be either $\text{base}_{\text{key}} \cup \mathcal{Q}_{\text{leaf}}$ (all WOTS-leaf rows frozen) or $\text{base}_{\text{key}} \cup \mathcal{Q}_{\text{leaf}}^{(1,2)}$ (`HT1` and `HT2` WOTS-leaf rows frozen, `HT0` leaf rows unfrozen), where $\text{base}_{\text{key}}$ contains only `HT3` (`layer = 3`) and `Pk` queries. Assume `Digest.select mark fs a = some p` (so `¬Digest.blocked fs p`) and `¬Digest.used fs p`, and assume `visit` stops bottom-up lazily by stage (a failed run returning `Sum.inl .owner` issues no `l ∈ {0,1,2}` `KIND_H_HT = 2` or `l ∈ {1,2,3}` `wireHWots` queries; `Sum.inl .first` issues no `l ∈ {1,2}` `KIND_H_HT = 2` or `l ∈ {2,3}` `wireHWots` queries; `Sum.inl .second` issues no `l = 2` `KIND_H_HT = 2` or `l = 3` `wireHWots` queries — `Pre.Work` at the next layer issues only $\mathcal{Q}_{\text{leaf}}^{(1,2)} \subseteq \text{base}$ queries). Then for every $l \in \{0, 1, 2\}$, every `KIND_H_HT = 2` query (`w_0 % 4096 = 512`) of $p$'s lower tree at layer $l$ and every `wireHWots` offer-scan query (`w_0 % 4096 = 4 + 256(l+1)`) of Row $i = l + 1$ misses `lockedRun s base foot fs`.*

*Proof (`PROVED ON PAPER`).* Neither `KIND_H_HT = 2` at $l \in \{0,1,2\}$ (`w_0 % 4096 = 512`, `layer = l ≠ 3`, bit $31 = 0$) nor `wireHWots` (`w_0 % 256 = 4`) belongs to `base` or `{seed s}` (`tag = 2`). Against any failed entry $f = (p_f, st_f) \in fs$:
- For $l = 0$ (`HT0` tree $p.2$, Row-`1` scan at $p.2$): `¬Digest.used fs p` gives $p.2 \neq p_f.2$, separating `tree` (and `(tree_1, lf_1) = p.2`) from $p_f$ at all stages $st_f$.
- For $l = 1$ (`HT1` tree $p.2.2$, Row-`2` scan at $p.2.2$): if $st_f \in \{.\text{owner}, .\text{first}\}$, lazy stopping means $f$ issued zero `l = 1` `KIND_H_HT = 2` and zero Row-`2` `wireHWots` queries; if $st_f \in \{.\text{second}, .\text{third}\}$, `¬excludes f p` (`src/Uniform2752DigestRates.lean:15-17`) gives $p.2.2 \neq p_f.2.2$, separating `HT1` `tree` (and `(tree_2, lf_2) = p.2.2`).
- For $l = 2$ (`HT2` tree $p.2.2.2$, Row-`3` scan at $p.2.2.2$): if $st_f \in \{.\text{owner}, .\text{first}, .\text{second}\}$, lazy stopping means $f$ issued zero `l = 2` `KIND_H_HT = 2` and zero Row-`3` `wireHWots` queries; if $st_f = .\text{third}$, `¬excludes f p` gives $p.2.2.2 \neq p_f.2.2.2$, separating `HT2` `tree` (and `(0, lf_3) = (0, p.2.2.2)`). $\square$

*(Remark on Necessity of Lazy Stopping: If `visit` were **not** bottom-up lazy and a failed `(p_1, .second)` run pre-built `HT2` `tree = 0`'s `KIND_H_HT = 2` Merkle joins, then `foot p_1 .second` would lock `HT2` `KIND_H_HT = 2` rows of `tree = 0` into `lockedRun`, violating `FootAvoidsFailedOff` on `KIND_H_HT = 2` and refuting the conditional cover on any table $x.1 \notin B_{\text{leaf}}$ whose `HT2` `KIND_H_HT = 2` rows have a shortage.)*

**Theorem 5.2 (Conditional Lower-Row Shortage Cover Outside $B_{\text{leaf}}$ With Shared Leaf Rows Frozen, `PROVED ON PAPER` & `COMPUTED`).** *Let $L := \text{lockedRun } s\ \text{base}\ \text{foot}\ fs$, where either:*
- *(Case A — All WOTS-leaf rows frozen):* $\text{base} = \text{base}_{\text{key}} \cup \mathcal{Q}_{\text{leaf}}$ and $x.1 \notin B_{\text{leaf}}$; or
- *(Case B — Only shared layers `HT1, HT2` leaf rows frozen):* $\text{base} = \text{base}_{\text{key}} \cup \mathcal{Q}_{\text{leaf}}^{(1,2)}$ (with $p$'s `HT0` leaf rows outside $L$) and $x.1 \notin B_{\text{leaf}}^{(1,2)}$.

*Assume every `KIND_H_HT = 2` query of $p$'s lower trees `HT0`, `HT1`, `HT2` lies in $D \setminus L$ (Lemma 5.1 / `RowsCoverOff`'s `Disjoint` premise), and assume the per-tree binary-to-model coupling premises (2)–(4) of Section 4.2B (`View`-determined non-adaptive selection and modulus agreement with `Fixed.short`). Then for each lower row $i \in \{1, 2, 3\}$ ($j = i - 1 \in \text{Fin } 3$, tree $l = i - 1$):*
$$\text{JoinTails.Cover } j\ \big(\lambda w : D \to \text{BitVec } 256 \;\Rightarrow\; \text{TreeBad } c_j\ T_j\ k_j\ (\text{extend } D\ \emptyset\ (\text{Refresh.paint } L\ x.1\ w))\big)$$
*holds, and consequently under $w \sim \text{Unif}(D \to \text{BitVec } 256)$:*
$$\Pr_w\big((\text{row } i).\text{short } w\big) \;\le\; \text{loss } i \;=\; \begin{cases} 2^{-33} + 2^{-86} & (i = 1,\; \text{HT0}), \\ 2^{-38} + 2^{-86} & (i = 2,\; \text{HT1}), \\ 2^{-44} + 2^{-86} & (i = 3,\; \text{HT2}). \end{cases}$$

*Proof (`PROVED ON PAPER`).* Fix $x.1$ outside $B_{\text{leaf}}$ (or $B_{\text{leaf}}^{(1,2)}$ in Case B) and fix $i \in \{1, 2, 3\}$ ($l = i - 1$). Let $g_w := \text{Refresh.paint } L\ x.1\ w$.
 *(If $l = 0$ in Case B, all `HT0` leaf queries and all `HT0` `KIND_H_HT = 2` queries lie in $D \setminus L$, so $g_w = w$ on the entire `HT0` tree and the unconditional `lowerTreeCover` of Section 4.2B applies directly! Hence assume layer $l$'s leaf rows lie in $\text{base} \subseteq L$ and $x.1$ has no bottom-join leaf twin in $p$'s layer-$l$ tree.)*

1. **Deterministic elimination of all tip twins and all bottom-join input collisions (`flag = true`):**
   In $p$'s layer-$l$ tree (`ht0`, `ht1`, or `ht2`, `src/Uniform2752Trees.lean:69-105`), every tip `.leaf r_l` ($r_0 = r_2 = 8$, $r_1 = 3$) belongs to a unique bottom `full` join $u$ (`full (.leaf 8) 64` or `full (.leaf 3) 9`). Because its leaf queries lie in $\text{base} \subseteq L$, $g_w$ evaluates them to the fixed values $x.1(q)$, and because $x.1 \notin B_{\text{leaf}}$, **all $2 r_l$ packed leaf nodes $(L_{u, 0}, \dots, L_{u, r_l-1}, R_{u, 0}, \dots, R_{u, r_l-1})$ in bottom join $u$ are pairwise distinct**! Therefore, for **every** $w : D \to \text{BitVec } 256$:
   - At every tip $v \in \mathcal{V}_{\text{tips}}$: `es_v` has `Nodup` deterministically (`loneP` in `batchP` drops zero entries, returning $|ul| = |ur| = r_l$, and tip twin probability over $w$ is **$0$**; likewise in `FullJoinBuild`, `(rf f).realClash (b.fval f) g_w` is **`False` deterministically** for every `flag = true` bottom `full` join $f$!).
   - At every bottom `full` join $u$: the $r_l \times r_l$ ordered child-value pairs $\{(L_{u, a}, R_{u, b}) : 0 \le a, b < r_l\}$ ($64$ pairs in `HT0`/`HT2`; $9$ pairs in `HT1`) are **pairwise distinct `(Node × Node)` pairs**! Since bottom joins have modulus $1$ and cap $n_u = r_l^2$ ($64 = 8^2$, $9 = 3^2$), both Phase-1/`moreP` (`F_u`) and Phase-2 `useP` (`(pairsP ...).take n_u`) hash the **exact same $r_l^2$ pairwise-distinct `KIND_H_HT = 2` queries**
     $$Q_u(a, b) \;:=\; \text{wireHN } l\ \text{tree}_l(p)\ u\ 0\ 0\ L_{u, a}\ R_{u, b} \;\in\; D \setminus L,$$
     with zero shortage ($r_l^2 \ge n_u$).

2. **Pullback of every non-root `KIND_H_HT = 2` pool and every charged `Reads` site from $g_w$ to raw uniform $w$:**
   Every non-root internal join $v \in \mathcal{V}_{\text{joins}}$ (`510` in `HT0`, `990` in `HT1` [including `496` `base = full (.leaf 3) 9` and `248` `full base 69`/`81` joins], `510` in `HT2`) and every charged site $s_{\text{ch}} \in \text{Trees.sites } (i-1)$ (`255`, `247`, `255` sites at depths $d \in 0..7$, **strictly above** the bottom leaf joins!) reads **exclusively `KIND_H_HT = 2` queries of $\text{tree}_l(p)$**, all of which lie in $D \setminus L$!
   - For any `Pool D` (`src/Uniform2752AnswerBits.lean:18-32`) whose address map `pool.addr : Fin count ↪ D` lands entirely in $D \setminus L$:
     1. **Inside the pool:** for every $a : \text{Fin count}$, `pool.addr a ∉ L`, so `g_w (pool.addr a) = Refresh.paint L x.1 w (pool.addr a) = w (pool.addr a)` (`src/Refresh2752.lean:21-22`). Hence `pool.low g_w = pool.low w` and `pool.high g_w = pool.high w`!
     2. **Outside the pool (`View`-measurability of `Refresh.paint L x.1`):** because `Set.range pool.addr ⊆ D \ L`, every coordinate $d \in L$ lies in `Outside pool.addr = {d : D // d ∉ Set.range pool.addr}` (the first component of `pool.View = Outside pool.addr × (Fin count → High)`, `src/Uniform2752AnswerBits.lean:27-30`). Thus painting `Outside pool.addr` with the fixed constants $x.1|_L$ defines a pure function $\psi_{L, x.1} : \text{pool.View} \to \text{pool.View}$ satisfying `pool.view g_w = ψ_{L, x.1} (pool.view w)` for all $w$!
   - Composing each charged site's selector `(x s_ch).select` with $\psi_{L, x.1}$ yields a valid `JoinTails.Reads D (i-1) d` instance $x^{(L, x.1)}(s_{\text{ch}})$ directly on the uniform table $w$ with $(x^{(L, x.1)}(s_{\text{ch}})).\text{short } w \iff (x(s_{\text{ch}})).\text{short } g_w$.
   - Composing each non-root internal join $v \in \mathcal{V}_{\text{joins}}$'s non-adaptive Phase-2 selector `seen_v` ($|I_v| = 2 n_v$ addresses in `pool_v ⊆ D \ L`, width $120 \ge 119$) with $\psi_{L, x.1}$ yields a valid `LowClash.LowJoin (D → BitVec 256) (2^120)` instance `nodePool^{(L, x.1)}(v)` directly on $w$.

3. **Deterministic covering & exact budget check (`COMPUTED` in `check_a15_exits.py` `[4]`):**
   - If `TreeBad` holds on $g_w$, then either:
     - **`Twin_2(g_w)` holds:** since tips have zero twins on $x.1 \notin B_{\text{leaf}}$, a height-minimal node $v^*$ with a Phase-2 twin **must** be an internal `KIND_H_HT = 2` join $v^* \in \mathcal{V}_{\text{joins}}$! Because all proper descendants of $v^*$ are twin-free (and at bottom joins $u$, Step 1 proved all $r_l^2$ pairs are distinct!), $v^*$'s Phase-2 query set `F_{v^*} ∪ C_{v^*}` ($\le 2 n_{v^*}$ queries) consists of pairwise-distinct `KIND_H_HT = 2` queries determined purely by `pool_{v^*}.view g_w = ψ_{L, x.1}(pool_{v^*}.view w)`, triggering `(nodePool^{(L, x.1)} v^*).clash w`;
     - **or `¬Twin_2(g_w)` and `E8_short(g_w)` holds:** as proved in Section 3.1, a height-minimal underfilled join cannot be a `full` join (modulus $1$, $n_{\text{cap}} \le n_{\text{child}}^2$), so it is a charged site $s_{\text{ch}} \in \text{sites } (i-1)$ with full twin-free children, triggering `(x^{(L, x.1)} s_ch).short w`!
   - Summing $|I_v|^2 = (2 n_v)^2$ over $v \in \mathcal{V}_{\text{joins}}$ alone (`check_a15_exits.py` `[4]`):
     $$\sum_{v \in \mathcal{V}_{\text{joins}}} (2 n_v)^2 \;=\; \begin{cases} 1{,}077{,}478{,}280 & (\text{HT0},\; i = 1), \\ 869{,}207{,}184 & (\text{HT1},\; i = 2), \\ 1{,}152{,}338{,}016 & (\text{HT2},\; i = 3), \end{cases} \quad\text{all } < 2^{31} < 2^{33},$$
     so `LowClash.network_low_le` gives $\Pr_w(\exists v \in \mathcal{V}_{\text{joins}},\; \text{clash}_v(w)) \le 2^{33} / 2^{119} = 1 / 2^{86}$ (`Cover.other`)! *(And in `FullJoinBuild` / `CoverOtherLow` at `src/Uniform2752CoverOtherLow.lean:71`, dropping the `flag = true` leaf joins similarly leaves $\le (21976^2 + 254 \cdot 4964^2 + 248 \cdot 18^2)/2^{119} < 1/2^{86}$.)*
   - Combining with `Cover.priced_le` ($\le 1 / 2^{\text{ER}_{i-1}}$, `src/Uniform2752JoinTails.lean:143-153`) yields `JoinTails.Cover (i - 1) ((row i).short)` and $\Pr_w((\text{row } i).\text{short } w) \le 1 / 2^{\text{ER}_{i-1}} + 1 / 2^{86} = \text{loss } i$. *(Moreover, Row $i$'s offer scan `wireHWots` also lies in $D \setminus L$ by Lemma 5.1 with its frozen `Pre.Work` initial carry absorbed by `Row.init` at `src/FreshRetryRows.lean:27`, so the entire `FreshRetry.Row` cover holds for Row $i$!)* $\square$

---

## Section 6 — Summary Table of Epistemic Status

| Claim / Result | Verdict | Epistemic Label | Citations |
| :--- | :---: | :---: | :--- |
| **(4)** `tryP` fuel (`tl.cap + tr.cap + 1`) never runs out (`tl.cap + tr.cap < f + h.s`, `f ≥ 1` at every reachable call) | **CONFIRMED** | `PROVED ON PAPER` & `COMPUTED` | Theorem 1.1 (`src/Alias29SrSpec.lean:179-211,319-332`, `src/Alias29JointTry.lean:81-82`), `check_a15_exits.py` `[1]` |
| **(2)** `E8` can occur with `twins = false` at both checks (`E8 = E8_short ⊔ E8_twin2`, both reachable; `m_1 + |L_2| ≥ |pairsP b l r ul ur|`) | **YES (2 ways)** | `PROVED ON PAPER` & `COMPUTED` | Lemma 3.1, `Witness E8_short` & `Witness E8_twin2` in `check_a15_exits.py` `[1]` |
| **(1)** Per-attempt ROM upper bounds on `E2`, `E5`, `E8_twin2`, `E8_short` across all 2,752 shapes (`HT0..HT2` & `FTS` `u ∈ {16,32,64}`) | **BOUNDED** (`≤ 3.31e-30` twins; `≤ 2^-ER` / `Shortage.loss` short) | `PROVED ON PAPER` & `COMPUTED` | Theorems 2.1 & 3.2, `src/HypertreeLeafAnswer.lean:27`, `src/PathMergeCode.lean:77`, `check_a15_exits.py` `[2]–[3]` |
| **(3)** Fit inside `Cover.other` (`1/2^86`), `Shortage` (`bill u ≤ 39/2^36`), `Draw.short` (`1/2^ER`), and `loss l` ($l = 0..3$) | **FITS STRICTLY** (with `2*n_v` note on `Reads.lowJoin` & `Shortage.pairs`) | `PROVED ON PAPER` & `COMPUTED` (link to binary `CONDITIONAL` on §4.2 items 1–4) | Section 4.1–4.2, `src/Uniform2752CoverOtherLow.lean:71`, `src/Uniform2754Shortage.lean:57-87`, `check_a15_exits.py` `[2]–[3]` |
| **(5a)** Exact measure of bottom-join leaf-twin bad set $B_{\text{leaf}}$ across all 2,752 lower trees (`HT0+HT1+HT2`, and shared `HT1+HT2` subset) | **`3.69354 × 10^-26` (`≈ 2^-84.4851`)**; `HT1+HT2` only: **`≈ 2^-95.4742`** | `PROVED ON PAPER` & `COMPUTED` | Theorem 5.1, `src/Alias29Masks.lean:7-10`, `src/Uniform2752Trees.lean:69-105`, `check_a15_exits.py` `[4]` |
| **(5b)** Conditional cover outside $B_{\text{leaf}}$ with shared leaf rows frozen: each lower row $i \in \{1,2,3\}$ has shortage prob $\le \text{loss } i$ | **HOLDS** (given `KIND_H_HT = 2` outside `lockedRun`, i.e., bottom-up lazy stopping) | `PROVED ON PAPER` & `COMPUTED` (link to binary `CONDITIONAL` on lazy stopping & §4.2 items 1–4) | Lemma 5.1 & Theorem 5.2, `src/Uniform2752FullBuild.lean:77-131`, `src/Refresh2752.lean:21-22`, `check_a15_exits.py` `[4]` |
