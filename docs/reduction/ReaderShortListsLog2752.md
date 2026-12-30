# Deterministic short-list facts (`sp`, `short`, `pairs`, `carry`, `loss`) for `SignerLog` at 2,752 (`R2`)

## Scope and target declarations

This note supplies the complete mathematical specification and Lean-cost-reduced
proofs for reader leaf **`R2`** ([LeanRemaining2752](LeanRemaining2752.md) row
`R2`, [WrittenCoverage2752](WrittenCoverage2752.md) row `R2`) on the four
`SignerLog` rows `Ut₀, Us₀, Ub₀, Uo₀` defined in
[ReaderRowsLog2752](ReaderRowsLog2752.md) (`R1`), covering both the 80-word
capped failure-log signer `SignLogCode2752.image`
(`eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3`,
[Uniform2754WorkerThreeLogCap2752](Uniform2754WorkerThreeLogCap2752.md) §2) and
the uncapped failure-log signer `SignLogImage2752.image`
(`955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5`,
[SignLogImage2752.lean](../../src/SignLogImage2752.lean)).

For every `(D : Finset Query)` with `hbook : Bank.book ⊆ D`, `L := layoutDeep D`,
and every old table `x : D → Ans`, we construct the five non-`issue` fields of
`UpperFacts` ([Uniform2752MaskFirstFacts.lean](../../src/Uniform2752MaskFirstFacts.lean))
at layers $\ell \in \{3, 2, 1\}$ (`Ut₀ d`, `Us₀ s`, `Ub₀ β`) and `OwnerFacts` at
layer $\ell = 0$ (`Uo₀ p`):

1. `sp : DrawSplit (R.J a)` (`R.J a ≃ sp.N ⊕ Fin (2^256)`),
2. `short : (sp.N → Ans) → Prop`,
3. `pairs : ∀ nd, ¬ short nd → (Fin (data ℓ).offers ↪ Fin (2^256))`,
4. `carry : Fin (newCT ℓ)` (depending only on `x` on `Hi`, never on the block `v`),
5. `loss : pr (fun v : R.J a → Ans => short (sp.equiv v).1) ≤ (Uniform2753.CountScreen.Rates.loss ℓ : ℝ)`.

### Key `SignerLog` design insight (zero new certificate tables, full bucket-cap compatibility)

`SignerLog` enlarges the non-root capacities of `Owner` (`12250 / 2640 / 1250`
vs `9667 / 2319 / 1183`) and `HT0` (`11800 / 2540` vs `10611 / 2430`) and their
offer caps (`1,150,000` and `1,100,000` vs `722,181` and `898,520`), while
`SignLogCode2752` adds a 256-entry per-residue bucket cap at the two root
children (`Append` at `0x3c54` exits to `Miss` on a 257th entry in one residue
bucket). Meanwhile, `UpperFacts` and `OwnerFacts` on `main` scan only the first
`(data ℓ).offers` offers (`[722181, 898520, 1090041, 1328199]`) and bound
`pr short` against the **unmodified** `Rates.loss ℓ` constants on `main`:

$$\text{Rates.loss } 0 = \frac{39}{2^{36}} + \frac{1}{2^{80}}, \quad \text{Rates.loss } 1 = \frac{1}{2^{33}} + \frac{1}{2^{86}}, \quad \text{Rates.loss } 2 = \frac{1}{2^{38}} + \frac{1}{2^{86}}, \quad \text{Rates.loss } 3 = \frac{1}{2^{44}} + \frac{1}{2^{86}}.$$

Two structural facts make `R2` fit the unmodified `main` interface with **zero
new `CapsHT` or `Shortage` tables** while keeping `R3` (`issue`) true on the
80-word capped `SignLogCode2752` image:

1. **Old-width prefix invariance (Theorem 2.2):** Define `short` on the
   **old-width prefix** (`9667/2319/1183` at Owner, `10611/2430/...` at HT0,
   `9270/...` at HT1, `10988/...` at HT2), **adjoining the root-child 256-bucket
   overflow event** (`> 256` entries in one residue bucket among those
   $\text{oldCap}_1(\ell) \in \{9667, 10611, 9270, 10988\}$ root-child entries).
   On `¬ short nd`, every demand through the old offer prefix uses
   an index below the old capacity. The actual traversal agrees
   with this prefix until the judge stops or the prefix ends.
2. **Exact slack inside `Rates.loss ℓ` (Theorem 3.4):** At $\ell \in \{2, 3\}$
   (`HT1`, `HT2`), the moment bounds for root-child overflow are
   below $2^{-79}$ and $2^{-74}$ respectively. Charge them to
   the spare numerator of `JoinTails.any_short_le`
   ($2^{-38} - 255 \cdot 1023 / 2^{56} = 1279 / 2^{56} > 2^{-48}$ at `HT1`,
   $2^{-44} - 255 \cdot 1023 / 2^{62} = 1279 / 2^{62} > 2^{-54}$ at `HT2`).
   Applying `JoinTails.any_short_le` and `Uniform2754.Shortage` directly discharges
   `loss` on all four layers by `linarith` / `norm_num` with zero new certificates.

The arithmetic checks, packet examples and finite prefix simulations are in
[ReaderRowsShortLog2752.py](scripts/ReaderRowsShortLog2752.py).

---

## 1. Explicit `DrawSplit` (`sp`) and `carry` at layers `3, 2, 1, 0`

### Definition 1.1 (Judge header coordinates and payload encoding)

For judge layer $\ell \in \{3, 2, 1, 0\}$ and address $a$ in row $\ell$, define
$(\text{leaf}_\ell(a), \text{parent}_\ell(a)) \in \mathbb{N} \times \mathbb{N}$
matching `offer(a, ℓ)` (`SHIFT = [9, 19, 28, 37]` in `generators/sign_image_2752.py`
lines 304–324 and [Uniform2752OfferClass.lean](../../src/Uniform2752OfferClass.lean)):

| Judge layer `ℓ` | Row layout `R` | Address `a` | `leaf_ℓ(a)` (`< 2^10 < 2^52`) | `parent_ℓ(a)` (`< 2^28 < 2^64`) |
|---:|---|---|---|---|
| `3` (`HT2`) | `L.top` | `d : Fin 412` | `d.val` | `0` |
| `2` (`HT1`) | `L.suffix` | `(c, d) : Tail` | `c.val` | `d.val` |
| `1` (`HT0`) | `L.branch` | `(b, c, d) : Branch` | `b.val` | `c.val + 512 * d.val` |
| `0` (`Owner`) | `L.leaf` | `(lf0, b, c, d) : P` | `lf0.val` | `b.val + 1024 * (c.val + 512 * d.val)` |

For `idx : Fin (2^256)` (encoding the ordered pair `(u, w) ∈ Fin (2^128) × Fin (2^128)`
as `idx.val = u.val + 2^128 * w.val`), define its four 64-bit payload words
`payloadWords idx : Fin 4 → BitVec 64` by

$$\text{payloadWords}(\text{idx})(k) := \text{BitVec.ofNat}\;64\;\big((\text{idx.val} / 2^{64 \cdot k.\text{val}}) \bmod 2^{64}\big),$$

and define the canonical judge-draw query

$$q_{\text{draw}}(\ell, a, \text{idx}) := \text{OfferClass.packet}\;\ell\;(\text{leaf}_\ell(a))\;(\text{parent}_\ell(a))\;(\text{payloadWords}\;\text{idx}).$$

### Lemma 1.2 (Explicit computable `DrawSplit (R.J a)`)

Fix $\ell \in \{3, 2, 1, 0\}$ and address $a$, with row address $\text{addr}_\ell(a) \in \text{Addr}$
(`.top d`, `.suffix s`, `.branch β`, `.leaf p`).

1. **Membership in `R.J a`:** Because `(q_draw ℓ a idx).1 = 0`,
   `h_mem : q_draw ℓ a idx ∈ D` holds by `hbook (Bank.included rfl)`. By
   `OfferClass.classify_packet`, `OfferClass.offerOf_packet`, and
   `MaskClasses.judgeAddr2752`
   ([Uniform2752OfferClass.lean](../../src/Uniform2752OfferClass.lean),
   [Uniform2752MaskClasses.lean](../../src/Uniform2752MaskClasses.lean)),
   `row2752 (q_draw ℓ a idx) = some (addr_ℓ a)`, giving
   $\text{drawEmb}_{\ell, a} : \text{Fin }(2^{256}) \to R.J\;a$.
2. **Explicit inverse decoder `drawIdx`:** On any $q : \text{Query}$, define
   `drawIdx ℓ a q : Option (Fin (2^256))` to return
   $$\text{some }\Big\langle w_2 + 2^{64} w_3 + 2^{128} w_4 + 2^{192} w_5,\; \text{by omega}\Big\rangle \quad \big(w_k := (\text{unpackWord}\;q.2\;k).\text{toNat}\big)$$
   if $q.1 = 0$, $w_0 = \text{leaf}_\ell(a) \cdot 4096 + (4 + 256\ell)$ ($\ne 3$,
   so `frame q = none`), $w_1 = \text{parent}_\ell(a)$, $w_6 = 0$, and $w_7 = 0$;
   and `none` otherwise.
3. **Bijection and tag separation:**
   * `drawIdx ℓ a (drawEmb ℓ a idx).1.1 = some idx` by `query_word` on words `0..7`;
   * Conversely, if `j : R.J a` satisfies `drawIdx ℓ a j.1.1 = some idx`, then
     $j.1.1 = 0$ and all eight 64-bit words of $j.1.2 : \text{BitVec } 512$ equal
     those of `(drawEmb ℓ a idx).1.2`, so `j = drawEmb ℓ a idx` by `Subtype.ext`
     and `BitVec` word extensionality.
   * Setting $N_{\ell, a} := \{j : R.J\;a \mid \text{drawIdx}\;\ell\;a\;j.1.1 = \text{none}\}$
     (`Fintype`, `DecidableEq`) yields an explicit computable equivalence
     `cells : R.J a ≃ N_{ℓ, a} ⊕ Fin (2^256)`, hence `sp : DrawSplit (R.J a)`.
   * Every non-draw tree/ring packet has low byte $w_0 \bmod 256 \in \{0, 231\} \ne 4$,
     so `drawIdx ℓ a q = none` on 100% of non-draw packets (any malformed tag-`4`
     query in `R.J a` with $w_6 \ne 0$, $w_7 \ne 0$, or $\text{leaf} \ge 512$ at
     $\ell = 0$ also has `drawIdx = none` and sits harmlessly as an unread
     coordinate in $N_{\ell, a}$). $\square$

### Definition 1.3 (`carry : Fin (newCT ℓ)`)

Using the `R1` rows `Ut₀, Us₀, Ub₀, Uo₀` of [ReaderRowsLog2752](ReaderRowsLog2752.md) §4:

* For $\ell \in \{3, 2, 1\}$ (`U ∈ {Ut₀, Us₀, Ub₀}`), at address $a$ and old
  table `x : D → Ans`:
  $$\text{carry}(U, a, x) := \text{match } U.\text{e}\;a\;x \text{ with } \big|\; \text{none} \Rightarrow \langle 0, \text{by decide}\rangle \;\big|\; \text{some }(\_, \_, c) \Rightarrow c.$$
* For $\ell = 0$ (`Uo₀`), at address $p : P$ and old table `x : D → Ans`:
  $$\text{carry}_{\text{owner}}(p, x) := (\text{Uo}_0.\text{t}\;p\;x).2 : \text{Fin }(\text{newCT } 0).$$

In all four rows, `carry` depends solely on `x` restricted to `Hi`, with zero
dependence on the current block `v`.

---

## 2. Deterministic bottom-up prefix construction (`short`, `pairs`) on `sp.N`

### 2.1 Disabled upper addresses ($\ell \in \{3, 2, 1\}$, `U.e a x = none`)

When `U.e a x = none`, set:

* `short := fun _ => False`;
* `pairs := fun _ _ => Fin.castLEEmb (offers_lt ℓ).le`
  ([Uniform2752MaskRows.lean](../../src/Uniform2752MaskRows.lean)).

Then `pr (fun v => False) = 0 ≤ Rates.loss ℓ` (`loss` holds in 2 lines), and in
`R3`, `(U.e a x, v) = (none, v) ∉ U.zeros a` holds unconditionally.

### 2.2 Enabled upper addresses ($\ell \in \{3, 2, 1\}$, `U.e a x = some (a, tri, c)`) and owners ($\ell = 0$)

Given a non-draw assignment `nd : sp.N → Ans`, extend `nd` to a read helper
`readND : Query → Ans` returning `nd ⟨⟨q, hD⟩, hJ⟩` whenever $q$ is a non-draw
query of `R.J a` ($w_0 \bmod 256 \in \{0, 231\}$ and `row2752 q = some (addr_ℓ a)`).
Define the retained two-word value projections ($< 131 \cdot 2^{121} < 2^{129}$):

* $M_{121}(Z) := (Z.\text{toNat} \bmod 2^{121}) + 2^{121}\big((\lfloor Z.\text{toNat} / 2^{128}\rfloor \bmod 2^{64}) \bmod 131\big)$ (ring quarter/half degrees `7..0`);
* $M_{120}(Z) := (Z.\text{toNat} \bmod 2^{120}) + 2^{120}\big((\lfloor Z.\text{toNat} / 2^{128}\rfloor \bmod 2^{64}) \bmod 131\big)$ (`HT0` tip, all non-root HT/owner joins, and owner root; note $M_{120}(Z) < 131 \cdot 2^{120} < 2^{128}$);
* $M_{119}(Z) := (Z.\text{toNat} \bmod 2^{119}) + 2^{119}\big((\lfloor Z.\text{toNat} / 2^{128}\rfloor \bmod 2^{64}) \bmod 131\big)$ (`HT1` and `HT2` double tips; $M_{119}(Z) < 131 \cdot 2^{119} < 2^{127}$).

Notice that equality of any two values under $M_{121}$, $M_{120}$, or $M_{119}$
implies equality of their low 119 bits: $Z_1.\text{toNat} \bmod 2^{119} = Z_2.\text{toNat} \bmod 2^{119}$.

We run the deterministic **old-width** bottom-up construction of
[Uniform2754WorkerThreeLocalRows](Uniform2754WorkerThreeLocalRows.md) §2 (with
the root-child 256-bucket check adjoined for `SignLogCode2752`):

1. **Tip and menu lists (at old capacities):**
   * **Upper HT ($l = \ell - 1 \in \{0, 1, 2\}$, `tri` fixed from `U.e a x`):**
     for each 1-based heap tip index $k \in [N_l, 2 N_l)$ with leaf index
     $\text{lf}(k) \in \text{Fin } N_l$ ($\text{lf}(k) = k - 2^{\lceil \log_2 N_l\rceil}$
     on deep tips $k \ge 2^{\lceil \log_2 N_l\rceil}$, and $k + N_l - 2^{\lceil \log_2 N_l\rceil}$
     on the $32$ shallow tips $992 \le k < 1024$ of `HT1`, per `_frames` lines
     495–501 of `generators/ht3_image_2752.py`) and tip cap $c_{\text{tip}} \in \{8, 3\}$
     ($c_{\text{tip}} = 8$ on all $512$ tips of `HT0` and `HT2`, with $256$
     modulus-`1` non-root joins and $255$ charged joins including the root $k = 1$;
     $c_{\text{tip}} = 3$ on all $992$ tips of `HT1`, with $8 + 240 + 496 = 744$
     modulus-`1` non-root joins and $247$ charged joins including the root $k = 1$),
     and each nonce $\nu \in \{0, \dots, c_{\text{tip}} - 1\}$,
     form the `.htLeafFirst l (tnum_l a) lf(k)` packet with `tri(lf(k))` and
     nonce $\nu$ (`LeafDispatch.Packet.input`), read $Z^{(1)} = \text{readND}(q_1)$;
     for $l = 0$ (`HT0`) retain $M_{120}(Z^{(1)})$, while for $l \in \{1, 2\}$
     (`HT1`, `HT2`) form the `.htLeafAgain l (tnum_l a) lf(k)` packet with reply
     $Z^{(1)}$ (`Packet.again`) and retain $M_{119}(\text{readND}(q_2))$.
     Check `List.Nodup` on each tip's retained list of length $c_{\text{tip}}$.
   * **Owner ($\ell = 0$, $p \in P$, width $n = 2^{d_p} \in \{16, 32, 64\}$):**
     * For each of the $4n$ quarter sites $i < 4n$ and each nonce $\nu \in \{0, \dots, 4\}$,
       evaluate the normalized zero-base degree-`7` `.ringQuarter` packet
       $R(1, i, 7, 0, 0, \nu)$ at position $\text{pos}(p)$, retain $M_{121}$,
       then descend unary `.ringUnary` degrees $e = 6, 5, \dots, 0$ via
       $L(1, i, e) = M_{121}(\text{readND}(R(1, i, e, L(1, i, e + 1))))$. Check
       `List.Nodup` on the 5-element list $\{L(1, i, e)\}_{\nu = 0}^4$ **at every
       degree $e \in \{0, \dots, 7\}$ separately** (`8` lists of length `5` per
       quarter site).
     * For each of the $2n$ half sites $h < 2n$, let $c_{\text{half}} \in \{25, 17, 15\}$
       (for $n = 16, 32, 64$) and for $idx < c_{\text{half}}$ with square-order
       pair $(\nu_L, \nu_R) = P(idx)$ ([Uniform2754WorkerThreeLowerInputs](Uniform2754WorkerThreeLowerInputs.md) §3.1),
       evaluate the degree-`7` `.ringHalf` packet on the quarter degree-`0`
       endpoints $(L_{2h}(\nu_L, 0), L_{2h+1}(\nu_R, 0))$, then unary `.ringUnary`
       degrees $e = 6 \dots 0$. Check `List.Nodup` on the $c_{\text{half}}$-element
       list **at every degree $e \in \{0, \dots, 7\}$ separately**.
     * For each of the $n$ owners $z < n$, let $c_{\text{ow}} \in \{616, 274, 211\}$
       (for $n = 16, 32, 64$) and for $idx < c_{\text{ow}}$ with
       $(h_L, h_R) = P(idx)$, evaluate the `.bgsOwnerRoot` packet at owner $z$ on
       half degree-`0` endpoints $(H_{2z}(h_L, 0), H_{2z+1}(h_R, 0))$, retain
       $M_{120} < 2^{128}$, and check `List.Nodup` on the $c_{\text{ow}}$-element list.
2. **Internal heap joins (at old capacities `oldWidths`):**
   Proceeding bottom-up over internal heap indices $k = N - 1, \dots, 2$ with
   old child cap $m = \text{oldCap}(\text{child}(k))$, old output cap
   $u = \text{oldCap}(k)$, and parent modulus $\text{mod}(k)$ (`mod(1)` is the
   root modulus $m_0 \in \{128, 124, 78, 90\}$; matching residue is
   $x \bmod 256$ at deepest owner joins and $(x \bmod 2^{120}) \bmod \text{mod}_{\text{parent}}$
   elsewhere):
   * Enumerate matching pairs of the two length-$m$ child lists $L_{\text{ch}}, R_{\text{ch}}$
     in alternating square order `disc agree L_ch R_ch (2 * m)`
     ([Alias29PortDisc.lean](../../src/Alias29PortDisc.lean); cf.
     `src/SignLogCapNondraw2752.lean` on `(a worker branch, 1554cf5e30)` and
     [Uniform2754WorkerThreeLocalRows](Uniform2754WorkerThreeLocalRows.md) §2.2).
   * If fewer than $u$ matches exist, declare **join shortage**.
   * Otherwise take the first $u$ matched pairs, hash each via `.htMerkle` or
     `.bgsMerkle` (`joinPacket`), retain $M_{120} < 2^{128}$, and check
     `List.Nodup` on the length-$u$ list.
3. **Root-child 256-bucket check ($k \in \{2, 3\}$, for `SignLogCode2752`):**
   Let $L_1, R_1$ be the two root-child lists of length
   $c_1 = \text{oldCap}_1(\ell) \in \{9667, 10611, 9270, 10988\}$ and root
   modulus $m_0 \in \{128, 124, 78, 90\}$. Declare **bucket overflow** if there
   exists a residue $r \in \{0, \dots, m_0 - 1\}$ such that either
   $\#\{x \in L_1 \mid (x \bmod 2^{120}) \bmod m_0 = r\} > 256$ or
   $\#\{y \in R_1 \mid (y \bmod 2^{120}) \bmod m_0 = r\} > 256$.
4. **Root pair list (`k = 1`, length $u_0 = (\text{data }\ell).\text{offers}$):**
   Form `rootPairs := Match.disc agree_m0 L_1 R_1 (2 * c_1)`. If
   `rootPairs.length < (data ℓ).offers`, declare **root shortage**.

### Definition 2.1 (`short` and `pairs`)

* **`short nd : Prop`** holds iff **any** `Nodup` check in steps 1–2 fails,
  **any** join shortage in step 2 occurs, **bucket overflow** in step 3 occurs,
  or **root shortage** in step 4 occurs.
* **`pairs nd (h : ¬ short nd) : Fin (data ℓ).offers ↪ Fin (2^256)`:**
  When `¬ short nd`, `L_1.Nodup` and `R_1.Nodup` hold (with all elements
  $< 2^{128}$) and `(data ℓ).offers ≤ rootPairs.length`. By `Match.disc_nodup`
  on index pairs $(i, j) \in \text{Fin } c_1 \times \text{Fin } c_1$ composed
  with `L_1.Nodup` and `R_1.Nodup`, the first `(data ℓ).offers` value pairs
  $(u_t, w_t) = \text{rootPairs}[t]$ are pairwise distinct, so
  $$t \;\longmapsto\; \big\langle u_t + 2^{128} w_t,\; \text{by omega}\big\rangle : \text{Fin }(\text{data }\ell).\text{offers} \hookrightarrow \text{Fin }(2^{256})$$
  is an injection (`Function.Embedding`).

### Theorem 2.2 (Old-width prefix equivalence on `SignerLog`)

Suppose `¬ short nd`. On the 80-word capped image, the first
$u_0 = (\text{data }\ell).\text{offers}$ candidate pairs of the
traversal with continuing callbacks are exactly `pairs nd h`.
A real execution can select or reach the refusal limit earlier.
Its offers agree up to and including that stopping offer. This
statement concerns pair order and supply. It does not assume
that a successful call runs to its offer cap.

Use the old reference lists at every site, with installed addresses
computed at the new widths. The changed widths and the indexed
scan are detailed in [ReaderIssueBuckets §§1,3](ReaderIssueBuckets2752.md).
Prove the following stronger induction on subtree height. After
any $r$ completed requests at a nonroot node, $0 ≤ r ≤ u$ for its
old capacity $u$, the committed prefix is exactly the first $r$
reference entries. Its suspended state points to the next
unconsumed comparison. If $r<u$, one further demand returns entry
$r$ (zero-based) and restores this assertion with $r+1$.

* A demand starts with `END = START + 32r`, hence `END < LIMIT`
  since $r<u≤u_{new}$. A save may end at equality when the two
  capacities coincide. There is no demand from the parent for
  index $u$. The strict inequality is needed only at the demand
  test. It need not hold in every suspended frame.
* Tips use the same nonce and source words. At a double tip use
  the same first answer in the second packet. For owner tips
  retain the menu invariant of ReaderIssueBuckets §3. A cache hit
  reads the result already computed for that exact slot. A cold
  slot is marked live after its operands, links and result have
  been installed. This preserves earlier menu witnesses.
* At a join let the old child capacity be $m$. Just before a new
  half-step $2j+b$ the child lengths are $(j,j)$ for $b=0$ and
  $(j+1,j)$ for $b=1$. Ask the indicated child for entry $j$.
  Scan the frozen opposite prefix of length $j+b$ in order,
  keeping left and right orientation. At each match advance the
  cursor **before** yielding. On resumption continue that suffix
  with the same supplier, without a second child demand. Only
  exhaustion advances the half-step. This is exactly the
  enumeration in `disc`. Since the old square has at least $u$
  matches, the next match for $r<u$ occurs at a half-step
  strictly below $2m$. Thus every new child request has $j<m$
  and the height hypothesis applies, including during a run of
  empty scans. The unchanged packet fields and reply give the
  next reference value. Nodup excludes the deeper twin flag and
  any root-child twin.
* At the root use the same argument with $m=c_1$ and $u=u_0$.
  Maintain one null-terminated chain per tag, initially empty,
  containing exactly the increasing subsequence of committed
  slots with that tag. Appending a reference entry encounters
  at most 255 previous members, since its own occurrence is in
  the tested list of at most 256 for that tag. Thus the 256th
  unequal comparison cannot occur. Splice at the null tail.
  While scanning, save the consumed entry's link address before
  calling the judge. On continuation the preserved opposite
  chain gives exactly the next member, even when that pointer
  is null. This enumerates the same matches as the linear
  comparison, in the same order.

In particular the last required root match occurs before half-step
$2c_1$. Larger physical capacities and extra offer credit cannot
interleave another pair into this prefix. The assertion stops
there, with no restriction on what an extended traversal does next.

---

## 3. Always-fresh slot coupling and `loss` bound inside unmodified `Rates.loss ℓ`

### Lemma 3.1 (Causal always-fresh coupling to `Fin T_slot → Ans`)

Let $T_{\text{slot}}$ be the total number of potential non-draw 256-bit oracle
calls in the old-width tree (`105,160` for `HT2`; `104,496` for `HT1`; `95,406`
for `HT0`; `56,890`, `63,258`, `82,234` for `Owner` $n = 16, 32, 64$). Fix a
topological schedule `0, 1, …, T_slot - 1` visiting children before parents (and
higher degrees `7 → 0` before lower degrees). Before the first `Nodup` failure
or join shortage, every scheduled query $q_t \in \text{sp.N}$ is **strictly fresh**
($q_t \notin \{q_0, \dots, q_{t-1}\}$):

* Distinct packet kinds, layers, tree numbers, heights, site indices, stages
  (`.htLeafFirst` vs `.htLeafAgain`), and ring degrees (`deg1 = e + 1`) have
  disjoint headers in `(w0, w1)`.
* Within one tip (`HT` or `.ringQuarter` degree `7`), distinct indices use
  distinct nonces $\nu$.
* Within one `.ringUnary` site and degree $e < 7$, distinct entries take distinct
  129-bit inputs from degree $e + 1$ because degree $e + 1$ passed `Nodup`.
* Within one `.ringHalf` site (degree `7`), `.bgsOwnerRoot` owner, or internal
  Merkle join, distinct calls use distinct ordered index pairs $(i_L, i_R)$ into
  `Nodup` left and right child lists, hence distinct 256-bit/258-bit operand
  payloads in words `2..5` (plus high bits `40..41`).

By the stopped-prefix bijection (`SignLogCapNondraw2752.TreeModel` /
[Uniform2754WorkerThreeLocalRows](Uniform2754WorkerThreeLocalRows.md) §3.1),
pushing the uniform measure on `R.J a → Ans` through `sp.equiv` (`sp.N` is
independent of the draw factor `Fin (2^256)`) and coupling through the first stop
gives

$$\text{pr}\big(\text{fun } v : R.J\;a \to \text{Ans} \Rightarrow \text{short } (\text{sp.equiv } v).1\big) = \text{pr}_{\omega \in \text{Fin } T_{\text{slot}} \to \text{Ans}}\big(\text{short}_{\text{slot}}(\omega)\big).$$

**Transfer through the stop.** Fix the row input before drawing
the nondraw table. Reserve the entire slot array in advance,
including unused slots. Use the deterministic construction of
§2 for this comparison, not the order of the signer's lazy
requests. Stop both evaluations at the same first failed test or
completion. For a feasible terminal transcript with $r$ replies,
recompute its addresses in order. Before reply $t$, earlier replies
determine the next site, its matching pair, its packet and whether
a stop occurred. The packet separation above applies also to
the call whose reply causes a repeat. No freshness is required
*after* a repeat. In particular a shortage can stop the construction
before some sites have issued a single query.

The tables giving this transcript are exactly those fixing the
$r$ recomputed distinct coordinates to the listed replies. One
inclusion is by reading the table. For the converse, induct on
the replies, including each deterministic test between calls and
the terminal test. The same characterization holds using the
corresponding $r$ reserved coordinates on the slot array. Each
cylinder therefore has probability $2^{-256r}$ on its own space.
Different terminal transcripts are disjoint, even at different
lengths, because the stop decision is deterministic. Summation
gives equality of stopped laws, including the cause of the first
failure. This is [LocalRows §3.1](Uniform2754WorkerThreeLocalRows.md)
applied to the added test.

If overflow is the first failed test, its 257 witnesses belong to
the corresponding side's fixed prospective slots. Every such slot
has the same low 120 bits as its retained join value. Completing
the slot array arbitrarily preserves these witnesses. Hence the
probability of this first failure is bounded by the *unconditional*
probability of `E_ovf` in Lemma 3.2. Earlier shortages and repeats
are covered separately. In Lean the one-sided route is
`pr_coupled_le` in SignLogCapSlotCouple2752 with `ovf_transfer`
in SignLogCapNondraw2752 at the corresponding model and widths.
Its hypothesis includes Good. Use this implication on the good
branch and charge its complement separately.

Only the prospective indicators at fixed distinct slots for one
side and residue are independent Bernoulli variables. Conditional
on any feasible prefix before a fresh request the next reply is
uniform, by the same cylinder ratio. Conditioning on *later*
survival or on Nodup of the completed list need not preserve
independence. The moment calculation below does neither. No
independence between different residues is used.

### Lemma 3.2 (Four unconditioned events on `Fin T_slot → Ans`)

On the i.i.d. uniform array $\omega : \text{Fin } T_{\text{slot}} \to \text{Ans}$,
every first stop in $\text{short}_{\text{slot}}(\omega)$ implies at least one of:

1. **`E_join(ω)` (charged join shortage on complete residue blocks):** at some
   charged join site ($m_{\text{join}} > 1$: `255`, `247`, `255` sites in `HT0`,
   `HT1`, `HT2`; `15`, `31`, `63` sites in `Owner` $16, 32, 64$), the two
   disjoint child slot sets $I_L, I_R \subset \text{Fin } T_{\text{slot}}$ of
   size $\text{oldCap}_{\text{child}}$ have all elements in complete residue
   blocks ($\lfloor (\omega(t).\text{toNat} \bmod 2^{120}) / m_{\text{join}}\rfloor < \lfloor 2^{120} / m_{\text{join}}\rfloor$)
   and fewer than $\text{oldCap}_{\text{parent}}$ residue matches
   (`cntS` $< \text{oldCap}_{\text{parent}}$). (Modulus-`1` joins satisfy
   $u \le m^2$ — $64 = 8^2$, $9 = 3^2$, $69 < 9^2$, $81 = 9^2$, $25 = 5^2$,
   $17 < 5^2$, $15 < 5^2$, $616 < 25^2$, $274 < 17^2$, $211 < 15^2$ — so they
   have zero shortage on full child lists by `disc_mod_one_full`.)
2. **`E_rem(ω)` (incomplete modulo-$m_{\text{join}}$ block at $\ell \in \{1, 2, 3\}$):**
   some non-root slot $t \in \text{Fin } T_{\text{slot}}$ has
   $(\omega(t).\text{toNat} \bmod 2^{120}) \ge m_{\text{join}} \lfloor 2^{120} / m_{\text{join}}\rfloor$.
   Since $m_{\text{join}} \le 512$ and $T_{\text{slot}} \le 105{,}160$,
   $\text{pr}(E_{\text{rem}}) \le 105{,}160 \cdot 512 / 2^{120} < 2^{-93} < 2^{-87}$
   (`E_rem = False` on `Owner` because all owner moduli are powers of two dividing $2^{120}$).
3. **`E_rep(ω)` (low-119-bit repeat within one list):** some list of length $u$
   has two distinct slots $t_1 < t_2$ with equal low 119 bits. Summing
   $\binom{u}{2}$ across all lists gives $P_{\text{rep}} < 2^{28}$ in every tree
   (`144,008,104` `HT2`; `108,604,602` `HT1`; `134,653,466` `HT0`; `112,897,970`,
   `111,270,690`, `111,633,538` `Owner` $16, 32, 64$), so
   $\text{pr}(E_{\text{rep}}) \le P_{\text{rep}} / 2^{119} < 2^{28} / 2^{119} = 2^{-91}$.
4. **`E_ovf(ω)` (root-child 256-bucket overflow):** in every tree (`HT0/1/2`
   with $N_l \in \{512, 992, 512\}$ leaves, and `Owner` with $n \in \{16, 32, 64\}$
   owners), the two root children (heap indices $2 + b$ for $b \in \{0, 1\}$,
   $2 + b < 16 \le \min(N_l, n)$) are internal join nodes that produce each of
   their $c_1 = \text{oldCap}_1(\ell) \in \{9667, 10611, 9270, 10988\}$ entries
   via a dedicated `.htMerkle` or `.bgsMerkle` random-oracle `HASH` call
   (`joinPacket`). In the fixed topological schedule of Lemma 3.1, root child
   $2 + b$ owns a **deterministic, non-random injective slot map**
   $\text{slot}_b : \text{Fin } c_1 \hookrightarrow \text{Fin } T_{\text{slot}}$
   ($t_{b, k} := \text{slot}_b(k)$). Prior to any `Nodup` failure or join
   shortage at deeper levels, root child $2 + b$'s two child lists pass `Nodup`,
   so `disc` feeds $c_1$ pairwise distinct 256-bit operand pairs under root
   child $2 + b$'s unique site header `(kind, layer, tnum, height, side = b)`,
   making its $c_1$ physical queries in `sp.N` pairwise distinct and disjoint
   from all earlier queries; hence the stopped-prefix bijection of Lemma 3.1
   maps root child $2 + b$'s $k$-th hash reply before the first stop directly to
   $\omega(\text{slot}_b(k))$. Event `E_ovf(ω)` holds when for some $b \in \{0, 1\}$
   and residue $r \in \{0, \dots, m_0 - 1\}$ ($m_0 \in \{128, 124, 78, 90\}$),
   $$X_{b, r}(\omega) := \sum_{k=0}^{c_1 - 1} \mathbf{1}\big[(\omega(\text{slot}_b(k)).\text{toNat} \bmod 2^{120}) \bmod m_0 = r\big] \ge 257.$$

### Lemma 3.3 (Exponential-moment bound on `E_ovf`)

Fix side $b \in \{0, 1\}$ and residue $r < m_0$ on the uniform finite product
space $\Omega = (\text{Fin } T_{\text{slot}} \to \text{Ans})$, and set
$P_{b, r}(v) \iff (v.\text{toNat} \bmod 2^{120}) \bmod m_0 = r$. Across
$v \in \text{Ans} = \text{BitVec } 256$, each low 120-bit residue occurs at most
$\lceil 2^{120} / m_0 \rceil$ times with $2^{136}$ free upper bits, so
$\text{pr}_{\text{Ans}}(P_{b, r}) \le \lceil 2^{120} / m_0 \rceil \cdot 2^{136} / 2^{256} \le m_0^{-1} + 2^{-120} =: p_0$
(`CapRowBounds.label120_pr_le`).

For $0 \le m \le c_1$, define
$G_m(\omega) := \prod_{k=0}^{m-1} 2^{\mathbf{1}[P_{b, r}(\omega(\text{slot}_b(k)))]}$.
Because $\text{slot}_b : \text{Fin } c_1 \hookrightarrow \text{Fin } T_{\text{slot}}$
is a fixed injection, coordinate $a := \text{slot}_b(m)$ does not appear in
$\{\text{slot}_b(0), \dots, \text{slot}_b(m - 1)\}$, so
$G_m(\text{Function.update }\omega\;a\;v) = G_m(\omega)$ for every $v \in \text{Ans}$.
Refreshing coordinate $a$ under the uniform product measure on $\Omega$
($\mathbb{E}_\omega[F(\omega)] = \mathbb{E}_\omega[\mathbb{E}_{v \in \text{Ans}}[F(\text{Function.update }\omega\;a\;v)]]$,
`CapRowBounds.ex_update` / `exp2_step_le`) gives

$$\mathbb{E}_\omega[G_{m + 1}(\omega)] = \mathbb{E}_\omega\!\Big[G_m(\omega) \cdot \mathbb{E}_{v \in \text{Ans}}\big[2^{\mathbf{1}[P_{b, r}(v)]}\big]\Big] = \big(1 + \text{pr}_{\text{Ans}}(P_{b, r})\big)\,\mathbb{E}_\omega[G_m(\omega)] \le (1 + p_0)\,\mathbb{E}_\omega[G_m(\omega)].$$

Inducting from $G_0 \equiv 1$ to $m = c_1$ yields
$\mathbb{E}_\omega[2^{X_{b, r}}] = \mathbb{E}_\omega[G_{c_1}] \le (1 + p_0)^{c_1}$.
Applying Markov's inequality at $2^{257}$ and a union bound over the $2 m_0$
active `(side, residue)` pairs gives

$$\text{pr}(E_{\text{ovf}}) \;\le\; \delta_{\text{old}}(\ell) := 2 m_0 \frac{\text{powUp}_{192}(1 + m_0^{-1} + 2^{-120},\; c_1)}{2^{257}}.$$

Verified by [ReaderRowsShortLog2752.py](scripts/ReaderRowsShortLog2752.py) (both
at $c_1 = \text{oldCap}_1(\ell)$ and even at `SignerLog`'s enlarged
$\text{newCap}_1(\ell)$):

| Layer `ℓ` | Tree | `m_0` | `oldCap_1` (`newCap_1`) | `δ_old(ℓ)` | `δ_new(ℓ)` | `deltaCap ℓ` ceiling |
|---:|---|---:|---:|---|---|---|
| `0` | Owner 16/32/64 | `128` | `9667` (`12250`) | `< 2^-140` | `< 2^-111` | `1 / 2^111` |
| `1` | HT0 | `124` | `10611` (`11800`) | `< 2^-126` | `< 2^-112` | `1 / 2^112` |
| `2` | HT1 | `78` | `9270` (`9270`) | `< 2^-79` | `< 2^-79` | `1 / 2^79` |
| `3` | HT2 | `90` | `10988` (`10988`) | `< 2^-74` | `< 2^-74` | `1 / 2^74` |

The displayed strict upper powers use exact rational comparison.
The difference of numerator and denominator bit lengths alone
can underestimate the required exponent by one.

### Theorem 3.4 (`loss` fits unmodified `Rates.loss ℓ` with zero new certificates)

* **Upper rows ($\ell = i + 1 \in \{1, 2, 3\}$, $i \in \text{Fin } 3$,
  $e_i = \text{JoinTails.exponent } i \in \{41, 46, 52\}$):**
  Instantiate `JoinTails.residueDraw i d` on `Fin T_slot → Fin (2^120)` across
  `Trees.sites i` (`Uniform2752TreeSites.lean`) and apply
  **`JoinTails.any_short_le` directly**
  ([Uniform2752JoinTails.lean](../../src/Uniform2752JoinTails.lean) line 125 —
  do *not* route `E_ovf` through `JoinTails.Cover.other_le`, whose $2^{-86}$ cap
  is tighter than $2^{-74}$, whereas `any_short_le` exposes the full
  $1279 / 2^{e_i + 10}$ slack!):
  $$\text{pr}(E_{\text{join}}) + \text{pr}(E_{\text{ovf}}) + \text{pr}(E_{\text{rem}}) \;\le\; \frac{255 \cdot 1023}{2^{e_i + 10}} + \text{deltaCap }(i + 1) + \frac{1}{2^{87}} \;\le\; \frac{1}{2^{e_i - 8}},$$
  since $260{,}865 / 2^{e_i + 10} + 2^{-74} + 2^{-87} < 262{,}144 / 2^{e_i + 10} = 1 / 2^{e_i - 8}$
  for all $e_i \in \{41, 46, 52\}$ (`norm_num`), and
  $\text{pr}(E_{\text{rep}}) \le 2^{-91} \le 1 / 2^{86}$. Summing yields
  $$\text{pr}(\text{short}) \;\le\; \frac{1}{2^{e_i - 8}} + \frac{1}{2^{86}} = \text{Rates.loss }(i + 1).$$
* **Owner row ($\ell = 0$, $n = 2^{d_p} \in \{16, 32, 64\}$):**
  Applying `Uniform2754.Shortage` (`root`, `first`, `second`, `third`, `fourth`,
  `owner16`, `owner32`, `owner64`, `zero` in
  [Uniform2754Shortage.lean](../../src/Uniform2754Shortage.lean), already on `main`)
  gives $\text{pr}(E_{\text{join}}) \le \text{Shortage.loss } 722181\;(\text{profile } n) \le 39 \cdot 1023 / 2^{46} < 39 / 2^{36}$,
  and $\text{pr}(E_{\text{rep}}) + \text{pr}(E_{\text{ovf}}) \le 2^{-91} + 2^{-111} < 1 / 2^{80}$.
  Summing yields
  $$\text{pr}(\text{short}) \;\le\; \frac{39}{2^{36}} + \frac{1}{2^{80}} = \text{Rates.loss } 0. \quad \square$$

---

## 4. Lean transcription blueprint (`M`, ~350 lines across 2 small modules, zero new tables)

1. **`Uniform2752ReaderDrawSplitLog.lean` (~120 lines):** define `drawEmb`,
   `drawIdx`, `sp : DrawSplit (R.J a)`, and `carry` for $\ell \in \{3, 2, 1, 0\}$
   on `Ut₀, Us₀, Ub₀, Uo₀` (Lemma 1.2 + Definition 1.3; pure `BitVec` word
   arithmetic + `OfferClass` / `MaskClasses` lemmas already on `main`).
2. **`Uniform2752ReaderShortListsLog.lean` (~230 lines):** instantiate the
   compositional `TreeModel` combinators (`singleTip`, `doubleTip`, `unaryStep`,
   `joinNode`, `joinNodeFixedSite` from `SignLogCapNondraw2752` on
   `(a worker branch, 1554cf5e30)`) at `oldWidths` with the root-child 256-bucket
   check (`CapRowBounds2752`), define `short` and `pairs`, and discharge `loss`
   in ~15 lines via `JoinTails.any_short_le` + `Uniform2754.Shortage` + `norm_num`.
