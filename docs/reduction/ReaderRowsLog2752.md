# Explicit `W*` row definitions and higher-set congruences for `SignerLog` at 2,752 (`R1`)

## Scope and target declarations

This note supplies the complete mathematical specification and Lean-cost-reduced
proofs for reader leaf **`R1`** ([LeanRemaining2752](LeanRemaining2752.md) row
`R1`, [WrittenCoverage2752](WrittenCoverage2752.md) row `R1`) stated directly
for the failure-log signer submission `SignerLog.sub`
([SignLogImage2752.lean](../../src/SignLogImage2752.lean),
[SignLogAdmission2752.md](../SignLogAdmission2752.md)) under the 80-word
termination and root-child bucket cap of
[Uniform2754WorkerThreeLogCap2752](Uniform2754WorkerThreeLogCap2752.md) §2
(instruction SHA-256 `eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3`,
`SignLogCode2752` on `(a worker branch, 1554cf5e30)`). Every definition below
is parametric in the signer image `im_log` and applies without change both to
the 80-word capped failure-log image and to the uncapped 8,006-word log image
(`955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5`).

At any adversary `a` and query budget `Q` ($380724 \le Q$, $q := Q - 2 \le 2^{127}$),
we inhabit:

1. **Enlarged finite domain `D : Finset Query`** satisfying
   `hDm : logDomain a ⊆ D` (`Uniform2752ReaderLog` on `(a worker branch, c6c04de484)`,
   where `logDomain a := Bank.book ∪ InstallGame.domain (machinePrograms sub_log) a`),
   with `hbook : Bank.book ⊆ D`;
2. **Constant key-record factorization** `K := Unit`, `κ := fun _ => ()`, and
   `fact := fixedFactors Ut₀ Us₀ Ub₀ Uo₀`
   ([Uniform2752ReaderRecord.lean](../../src/Uniform2752ReaderRecord.lean)),
   so `Ut ρ sk := Ut₀`, `Us ρ sk := Us₀`, `Ub ρ sk := Ub₀`, `Uo ρ sk := Uo₀`
   ignore `ρ : RawTable` and `sk : SecretKey` (`RowFactors` fields hold by `rfl`);
3. **Three concrete upper rows** ([Uniform2752MaskUpperWitness.lean](../../src/Uniform2752MaskUpperWitness.lean))
   on `L := layoutDeep D` ([Uniform2752MaskOwnerWitness.lean](../../src/Uniform2752MaskOwnerWitness.lean)):
   * `Ut₀ : UpperRow L.top (upperHiTop L)` (`A = Fin 412`),
   * `Us₀ : UpperRow L.suffix (upperHiSuffix L)` (`A = Tail = Fin 512 × Fin 412`),
   * `Ub₀ : UpperRow L.branch (upperHiBranch L)` (`A = Branch = Fin 992 × Tail`),
   giving explicit types `E`, predicates `enabled`, input maps `e`, zero sets
   `zeros`, and syntactic 2-line proofs of `enabled_hi` and `e_hi`;
4. **One concrete owner row** `Uo₀ : OwnerRow L` (`P = Fin 512 × Branch`),
   giving explicit types `T`, `N`, carry map `t`, normalized-block map `nb`,
   isolated zero-base exit predicate `exitOne`, and syntactic 2-line proofs of
   `t_hi` and `nb_F`.

Companion note [ReaderShortListsLog2752](ReaderShortListsLog2752.md) (`R2`)
constructs `sp`, `short`, `pairs`, `carry`, and `loss` on these exact four rows.
Standalone script [ReaderRowsShortLog2752.py](scripts/ReaderRowsShortLog2752.py)
verifies both notes.

---

## 1. Enlarged finite domain `D` and one-block decoupling

Fix `sub_log` (`SignerLog.sub` with sign image `im_log`), an adversary
`a : Adversary sub_log.sizes`, and `Q : ℕ` with $380724 \le Q$ and
$q = Q - 2 \le 2^{127}$.

### Definition 1.1 (Enlarged domain `D`)

Define the finite query set

$$D(a, Q) := \text{logDomain}(a) \;\cup\; D_{\text{honest}}(\text{sub}_{\text{log}}) \;\cup\; D_{\text{service}}(a, Q),$$

where:

* $\text{logDomain}(a) := \text{Bank.book} \cup \text{InstallGame.domain}(\text{machinePrograms}\;\text{sub}_{\text{log}})\;a$,
  with $\text{Bank.book} = \{\langle 0, b\rangle \mid b \in \text{BitVec } 512\}$
  ([Uniform2754ImagesDomain.lean](../../src/Uniform2754ImagesDomain.lean));
* $D_{\text{honest}}(\text{sub}_{\text{log}})$ is the finite union over all
  `(sk, m) : SecretKey × Message` (`Fintype`) of the `OracleComp.footprint`
  query sets of `KeygenTie.plan.lost sk` and `sub_log.run .sign (sk, m)` (each
  bounded-step RISC-V execution has depth $< 2^{36}$ and finite 256-bit oracle
  branching, so its query tree is finite);
* $D_{\text{service}}(a, Q)$ is the finite union of queries occurring in the
  compiled capped service trees down to horizon $q = Q - 2$ across the finite
  tag/coin support of [ReaderPreparation2752](ReaderPreparation2752.md) §§1–2
  (if compatibility with `runDomain2752 a` on the old image is simultaneously
  desired, include `InstallGame.domain (machinePrograms images2752) a` as well).

Then `hDm : logDomain a ⊆ D(a, Q)` holds by `Finset.subset_union_left`, and
`hbook : Bank.book ⊆ D(a, Q)` holds by `Finset.subset_union_left.trans hDm`.

### Lemma 1.2 (Parametric construction from `hbook : Bank.book ⊆ D`)

Every query $q \in \text{Query}$ with $q.1 = 0$ belongs to `Bank.book` by
`Bank.included` ([Uniform2754ImagesDomain.lean](../../src/Uniform2754ImagesDomain.lean)),
and therefore belongs to any `D : Finset Query` satisfying `hbook : Bank.book ⊆ D`.
Conversely, every query $q$ with $q.1 \ne 0$ satisfies `classifyQuery q ∈ {.framed, .other}`,
`offerOf q = none`, `row2752 q = none`, `q ∉ G2752`, and `deepPlace q = none`
([Uniform2752PacketClassifier.lean](../../src/Uniform2752PacketClassifier.lean),
[Uniform2752MaskClasses.lean](../../src/Uniform2752MaskClasses.lean),
[Uniform2752MaskOwnerWitness.lean](../../src/Uniform2752MaskOwnerWitness.lean)).

**Lean design consequence:** Define `Ut₀ D hbook`, `Us₀ D hbook`, `Ub₀ D hbook`,
and `Uo₀ D hbook` (and `R2`–`R3`) parametrically for **any** `(D : Finset Query)`
and `(hbook : Bank.book ⊆ D)`. Downstream modules (`R4`, `R6`, `R8`) may enlarge
`D` freely without circular dependency on the row definitions.

---

## 2. Canonical source endpoint extraction on `L.fixed`

Throughout §§2–4, fix `D : Finset Query` with `hbook : Bank.book ⊆ D` and write
`L := layoutDeep D`. Recall from
[Uniform2752MaskClasses.lean](../../src/Uniform2752MaskClasses.lean) and
[Uniform2752MaskOwnerWitness.lean](../../src/Uniform2752MaskOwnerWitness.lean)
that:

* `L.fixed = {q : D | q.1 ∈ G2752}`, where `G2752` consists of `.prf`,
  `.wotsChain l _ _ _ _` ($l < 4$), `.htLeafFirst 3 _ _`, `.htLeafAgain 3 _ _`,
  `.htMerkle 3 _ _ _ _`, `.pkMerge`, `.pkRepeat0`, and `.pkRepeat1`;
* `upperHiTop L = L.fixed`;
* `upperHiSuffix L = L.fixed ∪ L.top.cells`;
* `upperHiBranch L = L.fixed ∪ L.top.cells ∪ L.suffix.cells`;
* `upperHiLeaf L = L.fixed ∪ L.top.cells ∪ L.suffix.cells ∪ L.branch.cells`.

### Definition 2.1 (Distinguished chain-endpoint queries and 129-bit triples)

In the normalized source coordinate system of
[ReaderMixture2752](ReaderMixture2752.md) §2 ("Chain steps") and
[ReaderAssembly2752](ReaderAssembly2752.md) §2, each WOTS chain-step class
`(l, n, i, col, step)` stores its prescribed 256-bit reply in the source table
`y : D → Ans` at the canonical zero-operand query (`ChainDigit.Address.query`):

$$q_{\text{chain}}(l, n, i, \text{col}, \text{step}) := \big(\text{ChainDigit.Address.mk}\;l\;n\;i\;\text{col}\big).\text{query}\;\text{step}\;0.$$

For HT layer $l \in \{0, 1, 2, 3\}$, let:

* leaf count $N_l$ be $N_3 = 412$, $N_2 = 512$, $N_1 = 992$, $N_0 = 512$;
* column count $C_l := 21 + (l \bmod 2)$ ($C_3 = C_1 = 22$, $C_2 = C_0 = 21$);
* final step index on the last three columns $c \in \{C_l - 3, C_l - 2, C_l - 1\}$
  be $s_l := 41$ if $l \in \{1, 3\}$ and $s_l := 52$ if $l \in \{0, 2\}$
  ([Uniform2752ScreenCensus.lean](../../src/Uniform2752ScreenCensus.lean),
  [Uniform2754WorkerThreeUpperInputs](Uniform2754WorkerThreeUpperInputs.md) §§1, 3.2).

For $l < 4$, tree number $n < 2^{64}$, leaf $i : \text{Fin } N_l$, and endpoint
slot $j : \text{Fin } 3$, set

$$q_{\text{end}}(l, n, i, j) := q_{\text{chain}}\big(l,\; n,\; i.\text{val},\; C_l - 3 + j.\text{val},\; s_l\big).$$

### Lemma 2.2 (`q_end` lies in `L.fixed`)

For every $l < 4$, $n < 2^{64}$, $i : \text{Fin } N_l$, and $j : \text{Fin } 3$:

1. `(q_end l n i j).1 = 0`, so `h_mem : q_end l n i j ∈ D` holds by
   `hbook (Bank.included rfl)`;
2. By `PacketClassifier.classify_chain`
   ([Uniform2752PacketClassifier.lean](../../src/Uniform2752PacketClassifier.lean))
   with $l < 4$ and $s_l < 128$,
   `classifyQuery (q_end l n i j) = .wotsChain l n i.val (C_l - 3 + j.val) s_l`,
   so `inG (classifyQuery (q_end l n i j)) = True`, i.e.,
   `⟨q_end l n i j, h_mem⟩ ∈ L.fixed`. $\square$

Define the 129-bit WOTS endpoint projection
$\pi_{129} : \text{Ans} \to \text{Fin } (131 \cdot 2^{121})$ by

$$\pi_{129}(Z) := \Big\langle (Z.\text{toNat} \bmod 2^{121}) + 2^{121} \cdot \big((\lfloor Z.\text{toNat} / 2^{128} \rfloor \bmod 2^{64}) \bmod 131\big),\; \text{by omega}\Big\rangle,$$

and for each $l < 4$ and tree number $n < 2^{64}$, define the extracted leaf-triple
table on `y : D → Ans`:

$$\tau_l(y, n) : \text{Fin } N_l \to \text{Fin } 3 \to \text{Fin } (131 \cdot 2^{121}), \qquad \tau_l(y, n)(i, j) := \pi_{129}\!\Big(y\big(\langle q_{\text{end}}(l, n, i, j), h_{\text{mem}}\rangle\big)\Big).$$

**Immediate congruence (`tau_fixed`):** If $\forall d \in L.\text{fixed},\; y(d) = y'(d)$,
then $\tau_l(y, n) = \tau_l(y', n)$ by `funext` and Lemma 2.2 (2 lines in Lean).
Under the triangular chain placement $\Phi_{\rho, sk}$ of
[ReaderMixture2752](ReaderMixture2752.md) §2, $\Phi_{\rho, sk}(y)$ places
$y(\langle q_{\text{end}}(l, n, i, j), h_{\text{mem}}\rangle)$ at the actual
physical final-step chain packet of leaf $i$, column $C_l - 3 + j$, so the
physical leaf builder ([SignLogLeafBuild2752.lean](../../src/SignLogLeafBuild2752.lean))
writes the exact array $\tau_l(y, n)$ into `0x80000 + 72 * i`.

---

## 3. Local tree projections and disjoint success cylinders on `im_log`

To satisfy both the higher-set congruences of `R1` and the cylinder-partition /
`rec_keep` identity of `R4`–`R5` ([ReaderPreparation2752](ReaderPreparation2752.md) §1,
[ReaderMixture2752](ReaderMixture2752.md) §§2–3), we formalize
[Uniform2754WorkerThreeUpperLaw](Uniform2754WorkerThreeUpperLaw.md) §§3.2–3.3
directly on `SignerLog.sub` (`im_log`).

### Definition 3.1 (Tree block subtypes and local call inputs)

* **Top (`HT3`, tree `0`, layer $l = 3$):** let
  $$J_{\text{HT3}} := \big\{q : D \;\big|\; \text{classifyQuery } q.1 \in \{\text{.htLeafFirst } 3\;0\;\_,\; \text{.htLeafAgain } 3\;0\;\_,\; \text{.htMerkle } 3\;0\;\_\;\_\;\_\}\big\}.$$
  Every $q \in J_{\text{HT3}}$ satisfies $q \in L.\text{fixed}$ by definition of `inG`.
  An `HT3` local input is a triple table
  $\text{tri} \in \text{Tri}_3 := \text{Fin } 412 \to \text{Fin } 3 \to \text{Fin } (131 \cdot 2^{121})$.
* **Lower HT rows ($l \in \{2, 1, 0\}$, judge layer $\ell = l + 1 \in \{3, 2, 1\}$):**
  let the row address type $A_l$, tree index $\text{tnum}_l(a)$, and block type
  $J_l(a)$ be:
  * $l = 2$ ($\ell = 3$, `HT2`): $A_2 = \text{Fin } 412$, $\text{tnum}_2(d) = d.\text{val}$,
    $J_2(d) = L.\text{top.J } d$;
  * $l = 1$ ($\ell = 2$, `HT1`): $A_1 = \text{Tail}$, $\text{tnum}_1(c, d) = c.\text{val} + 512 \cdot d.\text{val}$,
    $J_1(s) = L.\text{suffix.J } s$;
  * $l = 0$ ($\ell = 1$, `HT0`): $A_0 = \text{Branch}$, $\text{tnum}_0(b, c, d) = b.\text{val} + 1024(c.\text{val} + 512 \cdot d.\text{val})$,
    $J_0(\beta) = L.\text{branch.J } \beta$.
  Define the active input type and tagged `Option` input type:
  $$\text{Tri}_l := \text{Fin } N_l \to \text{Fin } 3 \to \text{Fin } (131 \cdot 2^{121}), \qquad E_l^{\text{act}} := A_l \times \text{Tri}_l \times \text{Fin } (\text{newCT } (l + 1)), \qquad E_l := \text{Option } E_l^{\text{act}},$$
  where `none : E_l` is the disabled tag and `some (a, tri, c)` is the active tag.

### Definition 3.2 (Completed local projections on `SignerLog.sub`)

Consider any hash oracle $H : \text{Query} \to \text{Ans}$, secret key `sk`, and
message `m` on which `SignerLog.sub.run .sign (sk, m)` halts with `.success`
(under $< 2^{36}$ cycles). During that run:

1. **`HT3` (`tree 3` at `0x5808`):** after `leaves` (`0x5e04..0x621c`) stores
   $\text{tri} \in \text{Tri}_3$ at `0x80000`, the search body from `_frames` to
   its return at `x1` reads oracle queries exclusively in $J_{\text{HT3}}$. If it
   returns `x10 = 1`, let $r : \text{dom}(r) \to \text{Ans}$
   ($\text{dom}(r) \subseteq J_{\text{HT3}}$) be the restriction of $H$ to the
   finite set of one-block queries issued during that search, and let
   $\text{opp} : \text{Fin } 412 \to \text{Fin } (2^{128})$ map each leaf
   $d \in \text{Fin } 412$ to the 128-bit two-word value `w0 + 2^64 * w1` of
   the opposite `HT3` tip along the selected root pair's subtree (`path(a, 3)`
   at `('carry', 3)`). Let $\mathcal{S}_3(\text{tri})$ be the set of all pairs
   $(r, \text{opp})$ arising from such completed return-`1` `HT3` calls across
   all successful signs of `SignerLog.sub`.
2. **Paid HT trees ($l \in \{2, 1, 0\}$):** in any paid visit of a successful
   sign of `SignerLog.sub` (including earlier failed paid visits logged at
   `BLOCK3`, `BLOCK2`, or `0x58200` before a later retry issues), consider any
   completed invocation of `tree l` (`HT2` at `0x4d18`, `HT1` at `0x41ec`, `HT0`
   at `0x3748`) at address $a \in A_l$ whose leaf builder produced
   $\text{tri} \in \text{Tri}_l$ at `0x80000` and whose incoming `TARGET` at
   `x2 + 32` equals $c.\text{val}$ for $c \in \text{Fin } (\text{newCT } (l + 1))$,
   with `PAD = 0` at `x2 + 40`. Between `_frames` (including `init` at `0x3be8`
   on the 80-word capped image) and the tree return via the saved caller link
   (`0x1c88`, `0x1e10`, `0x1f74`):
   * Every oracle query issued by `_tip`, `_pair`, and the judge callback
     `('offer', l + 1)` belongs to $J_l(a)$ (word 1 of `_tip`/`_pair` is
     $\text{tnum}_l(a)$, and `offer` has layer $\ell = l + 1$, leaf
     $S[4328 + 8\ell]$, parent $\lfloor S[4320] / 2^{\text{SHIFT}[\ell]}\rfloor$,
     which `MaskClasses.row2752` maps to $a$).
   * Under `SignerLog`'s local refusal exit ([SignLogRefusal2752.lean](../../src/SignLogRefusal2752.lean)),
     the 14th refusal (`x10 = 4` from `offer`), exhaustion of the offer counter,
     and (on the 80-word capped image) `Full -> Miss`, root-child twin, or a
     257th entry in a root-child residue bucket at `0x3c54` all return `x10 = 0`
     to the caller link; acceptance with `x26 = 0` returns `x10 = 1`.
   * If the call returns `x10 = 1`, record $(r, \text{opp}) \in \mathcal{S}_l(a, \text{tri}, c)$,
     where $r : \text{dom}(r) \to \text{Ans}$ ($\text{dom}(r) \subseteq J_l(a)$)
     is the partial map of examined queries in $J_l(a)$ up to return and
     $\text{opp} : \text{Fin } N_l \to \text{Fin } (2^{128})$ maps each leaf
     $i \in \text{Fin } N_l$ to the 128-bit two-word opposite-tip value along
     the selected root pair's subtree (`path(a, l)` at `('carry', l)`).
   * If the call returns `x10 = 0`, record the pair
     $\big(\text{some }(a, \text{tri}, c),\; H|_{J_l(a)}\big) \in \mathcal{Z}_l(a)$
     (with its examined partial map $r_0 : \text{dom}(r_0) \to \text{Ans}$).

### Lemma 3.3 (Common-request determinism and cylinder disjointness on `im_log`)

Fix $l \in \{3, 2, 1, 0\}$ and an active input (`tri` for $l = 3$;
`(a, tri, c)` for $l \in \{2, 1, 0\}$). Suppose two completed invocations of
tree $l$ on `im_log` with that active input have examined partial maps
$r_1 : \text{dom}(r_1) \to \text{Ans}$ and $r_2 : \text{dom}(r_2) \to \text{Ans}$
satisfying $r_1(q) = r_2(q)$ for all $q \in \text{dom}(r_1) \cap \text{dom}(r_2)$.
Then both invocations issue the exact same sequence of queries ($\text{dom}(r_1) = \text{dom}(r_2)$
and $r_1 = r_2$), exit with the same return value (`0` or `1`), and when returning
`1` select the same root pair and subtree links ($\text{opp}_1 = \text{opp}_2$).

*Proof:* At the start of `_frames` (after leaf triple formation), the live state
governing the tree search consists solely of:

1. `tri` at `[0x80000, 0x80000 + 72 N_l)`,
2. tree index $\text{tnum}_l(a)$ in control word `+8` (and for $l < 3$, the judge
   header fields $(l + 1, \text{leaf}, \text{parent})$ fixed by $a$, `TARGET = c.val`
   at `x2 + 32`, `PAD = 0` at `x2 + 40`, and the immutable count banks of
   [Uniform2754WorkerThreeUpperInputs](Uniform2754WorkerThreeUpperInputs.md) §4),
3. freshly initialized heap frames `[0x92040, 0x92040 + 64(2 N_l - 1))` with
   `END = START`, `STEP = CUR = 0`, `x7 = x26 = 0`, full offer counter in
   control `+16`, and (on the 80-word capped image) both 128-head bucket pointer
   tables `[LIMIT, LIMIT + 512)` of the two root children zeroed by `init` at
   `0x3be8`.

Mark writes during the leaf builder went to `[0x800000, 0x830000)` (or
`TOP_LOW..TOP_HIGH`) and are never read during the tree search. By induction on
the executed instruction step from `_frames` up to return: at equal live search
memory and registers, the next instruction is identical; every memory read lies
within the initialized frames, list/bucket buffers `[0xc0000, 0x7b8880)`, triple
array, control block, count banks, or port reply buffer `[8256, 8288)` /
`[0x4040, 0x4060)`; and when a `HASH` instruction executes, its 64-byte request
$q$ at `8192` or `0x4000` is identical in both runs, hence belongs to
$\text{dom}(r_1) \cap \text{dom}(r_2)$, so $r_1(q) = r_2(q)$ supplies identical
32-byte replies. At return, the exit code in `x10` (`0` or `1`) and, when
`x10 = 1`, the selected pointers in `x17, x18` and all internal child link slots
at `+16, +20` coincide, giving $\text{opp}_1 = \text{opp}_2$. $\square$

**Corollaries for `sel` and `zeros`:**

1. **Pairwise disjointness of return-`1` cylinders:** For any two
   $(r_1, \text{opp}_1), (r_2, \text{opp}_2) \in \mathcal{S}_l(\dots)$, if there
   exists $v$ with $v|_{\text{dom}(r_1)} = r_1$ and $v|_{\text{dom}(r_2)} = r_2$,
   then $r_1$ and $r_2$ agree on $\text{dom}(r_1) \cap \text{dom}(r_2)$, so
   $(r_1, \text{opp}_1) = (r_2, \text{opp}_2)$ by Lemma 3.3. Hence there is a
   **well-defined partial selector** (via `Classical.dec` on existence of a
   unique matching cylinder $[r]$):
   $$\text{sel}_3 : \text{Tri}_3 \to (J_{\text{HT3}} \to \text{Ans}) \to \text{Option } \big(\text{Fin } 412 \to \text{Fin } (2^{128})\big),$$
   $$\text{sel}_l : \forall a : A_l,\; \text{Tri}_l \to \text{Fin } (\text{newCT } (l + 1)) \to (J_l(a) \to \text{Ans}) \to \text{Option } \big(\text{Fin } N_l \to \text{Fin } (2^{128})\big) \quad (l \in \{2, 1, 0\}).$$
2. **Disjointness of return-`1` cylinders from `zeros` (used by `R4`/`R5` `rec_keep`):**
   If $(r, \text{opp}) \in \mathcal{S}_l(a, \text{tri}, c)$ and $v|_{\text{dom}(r)} = r$,
   then $(\text{some }(a, \text{tri}, c), v) \notin \mathcal{Z}_l(a)$: any
   witnessing return-`0` call in $\mathcal{Z}_l(a)$ with full block $v$ has
   examined partial map $r_0 = v|_{\text{dom}(r_0)}$, which agrees with $r$ on
   $\text{dom}(r_0) \cap \text{dom}(r)$, contradicting $0 \ne 1$ by Lemma 3.3.
3. **Outgoing carry formula (`path(a, l)` at `('carry', l)`):** For $l \in \{3, 2, 1, 0\}$
   ($\text{newCT } l > 0$ by `decide`), define
   $$\text{outCarry}_l : \big(\text{Fin } N_l \to \text{Fin } (2^{128})\big) \to \text{Fin } N_l \to \text{Fin } (\text{newCT } l), \qquad \text{outCarry}_l(\text{opp}, i) := \big\langle \text{opp}(i).\text{val} \bmod \text{newCT } l,\; \text{Nat.mod\_lt } \_ \; (\text{by decide})\big\rangle.$$

---

## 4. Explicit row definitions (`Ut₀`, `Us₀`, `Ub₀`, `Uo₀`) and congruence proofs

We now define the four rows top-down on arbitrary `y : D → Ans` so that every
congruence (`enabled_hi`, `e_hi`, `t_hi`, `nb_F`) holds by **syntactic
restriction to `Hi` (1–3 lines in Lean, zero machine induction)**.

### 4.1 Top selection (`HT3`) and `Ut₀ : UpperRow L.top (upperHiTop L)`

Define the `HT3` opposite-tip record on `y : D → Ans`:

$$\text{rec}_3(y) : \text{Option } \big(\text{Fin } 412 \to \text{Fin } (2^{128})\big) := \text{sel}_3\Big(\tau_3(y, 0),\; \text{fun } q : J_{\text{HT3}} \Rightarrow y(q.1)\Big).$$

* **Lemma 4.1 (`rec3_hi`):** If $\forall q \in \text{upperHiTop } L,\; y(q) = y'(q)$,
  then $\text{rec}_3(y) = \text{rec}_3(y')$.
  *Proof:* $\text{upperHiTop } L = L.\text{fixed}$. By Lemma 2.2,
  $\tau_3(y, 0) = \tau_3(y', 0)$, and every $q \in J_{\text{HT3}}$ has
  $q.1 \in L.\text{fixed}$, so $y(q.1) = y'(q.1)$. $\square$

Define **`Ut₀ : UpperRow L.top (upperHiTop L)`** (address $d : \text{Fin } 412$,
judge layer $\ell = 3$, $\text{newCT } 3 = 55304$):

* `Ut₀.E := E_2` $= \text{Option }\big(\text{Fin } 412 \times \text{Tri}_2 \times \text{Fin } (\text{newCT } 3)\big)$;
* `Ut₀.enabled d y := (rec_3 y).isSome`;
* `Ut₀.e d y := (rec_3 y).map (fun opp => (d, τ_2 y d.val, outCarry_3 opp d))`;
* `Ut₀.zeros d := mathcal{Z}_2(d)` (set of pairs `(some (d, tri, c), v)` from
  completed return-`0` `HT2` calls at tree `d` in successful signs of `SignerLog.sub`);
* **`Ut₀.enabled_hi d y y' h`:** rewrite by `rec3_hi h` (`1` line);
* **`Ut₀.e_hi d y y' h`:** rewrite by `rec3_hi h` and `tau_fixed h` (`2` lines).

### 4.2 `HT2` selection and `Us₀ : UpperRow L.suffix (upperHiSuffix L)`

For $d : \text{Fin } 412$, define

$$\text{rec}_2(d, y) : \text{Option } \big(\text{Fin } 512 \to \text{Fin } (2^{128})\big) := \text{match } \text{Ut}_0.\text{e}\;d\;y \text{ with } \big|\; \text{none} \Rightarrow \text{none} \;\big|\; \text{some }(\_, \text{tri}, c) \Rightarrow \text{sel}_2\;d\;\text{tri}\;c\;\big(\text{fun } j \Rightarrow y(L.\text{top.block}\;d\;j)\big).$$

* **Lemma 4.2 (`rec2_hi`):** If $\forall q \in \text{upperHiSuffix } L,\; y(q) = y'(q)$,
  then $\text{rec}_2(d, y) = \text{rec}_2(d, y')$.
  *Proof:* $\text{upperHiTop } L = L.\text{fixed} \subseteq \text{upperHiSuffix } L$,
  so `Ut₀.e_hi` gives $\text{Ut}_0.\text{e}\;d\;y = \text{Ut}_0.\text{e}\;d\;y'$;
  and $L.\text{top.block}\;d\;j \in L.\text{top.cells} \subseteq \text{upperHiSuffix } L$,
  so the block argument agrees by `funext`. $\square$

Define **`Us₀ : UpperRow L.suffix (upperHiSuffix L)`** (address
$s = (c, d) : \text{Tail}$, tree $n_s = c.\text{val} + 512 \cdot d.\text{val}$,
judge layer $\ell = 2$, $\text{newCT } 2 = 55713$):

* `Us₀.E := E_1` $= \text{Option }\big(\text{Tail} \times \text{Tri}_1 \times \text{Fin } (\text{newCT } 2)\big)$;
* `Us₀.enabled s y := (rec_2 s.2 y).isSome`;
* `Us₀.e s y := (rec_2 s.2 y).map (fun opp => (s, τ_1 y (s.1.val + 512 * s.2.val), outCarry_2 opp s.1))`;
* `Us₀.zeros s := mathcal{Z}_1(s)`;
* **`Us₀.enabled_hi s y y' h`:** rewrite by `rec2_hi h` (`1` line);
* **`Us₀.e_hi s y y' h`:** rewrite by `rec2_hi h` and `tau_fixed` on
  $L.\text{fixed} \subseteq \text{upperHiSuffix } L$ (`2` lines).

### 4.3 `HT1` selection and `Ub₀ : UpperRow L.branch (upperHiBranch L)`

For $s : \text{Tail}$, define

$$\text{rec}_1(s, y) : \text{Option } \big(\text{Fin } 992 \to \text{Fin } (2^{128})\big) := \text{match } \text{Us}_0.\text{e}\;s\;y \text{ with } \big|\; \text{none} \Rightarrow \text{none} \;\big|\; \text{some }(\_, \text{tri}, c) \Rightarrow \text{sel}_1\;s\;\text{tri}\;c\;\big(\text{fun } j \Rightarrow y(L.\text{suffix.block}\;s\;j)\big).$$

* **Lemma 4.3 (`rec1_hi`):** If $\forall q \in \text{upperHiBranch } L,\; y(q) = y'(q)$,
  then $\text{rec}_1(s, y) = \text{rec}_1(s, y')$ (by `Us₀.e_hi` on
  $\text{upperHiSuffix } L \subseteq \text{upperHiBranch } L$ and
  $L.\text{suffix.block}\;s\;j \in L.\text{suffix.cells} \subseteq \text{upperHiBranch } L$). $\square$

Define **`Ub₀ : UpperRow L.branch (upperHiBranch L)`** (address
$\beta = (b, s) : \text{Branch}$, tree
$n_\beta = b.\text{val} + 1024(s.1.\text{val} + 512 \cdot s.2.\text{val})$,
judge layer $\ell = 1$, $\text{newCT } 1 = 55563$):

* `Ub₀.E := E_0` $= \text{Option }\big(\text{Branch} \times \text{Tri}_0 \times \text{Fin } (\text{newCT } 1)\big)$;
* `Ub₀.enabled β y := (rec_1 β.2 y).isSome`;
* `Ub₀.e β y := (rec_1 β.2 y).map (fun opp => (β, τ_0 y n_β, outCarry_1 opp β.1))`;
* `Ub₀.zeros β := mathcal{Z}_0(β)`;
* **`Ub₀.enabled_hi β y y' h` & `Ub₀.e_hi β y y' h`:** rewrite by `rec1_hi h` and
  `tau_fixed` on $L.\text{fixed} \subseteq \text{upperHiBranch } L$ (`2` lines).

### 4.4 `HT0` selection and `Uo₀ : OwnerRow L`

For $\beta : \text{Branch}$, define

$$\text{rec}_0(\beta, y) : \text{Option } \big(\text{Fin } 512 \to \text{Fin } (2^{128})\big) := \text{match } \text{Ub}_0.\text{e}\;\beta\;y \text{ with } \big|\; \text{none} \Rightarrow \text{none} \;\big|\; \text{some }(\_, \text{tri}, c) \Rightarrow \text{sel}_0\;\beta\;\text{tri}\;c\;\big(\text{fun } j \Rightarrow y(L.\text{branch.block}\;\beta\;j)\big).$$

* **Lemma 4.4 (`rec0_hi`):** If $\forall q \in \text{upperHiLeaf } L,\; y(q) = y'(q)$,
  then $\text{rec}_0(\beta, y) = \text{rec}_0(\beta, y')$ (by `Ub₀.e_hi` on
  $\text{upperHiBranch } L \subseteq \text{upperHiLeaf } L$ and
  $L.\text{branch.block}\;\beta\;j \in L.\text{branch.cells} \subseteq \text{upperHiLeaf } L$). $\square$

For $p = (a, (b, (c, d))) : P$, let its packed 37-bit position and width exponent be

$$\text{pos}(p) := a.\text{val} + 2^9 b.\text{val} + 2^{19} c.\text{val} + 2^{28} d.\text{val}, \qquad d_p := 4 + [b.\text{val} \ge 960] + [d.\text{val} \ge 312] \in \{4, 5, 6\}.$$

Define **`Uo₀ : OwnerRow L`** (judge layer $\ell = 0$, $\text{newCT } 0 = 54398$):

* `Uo₀.T := P × Fin (newCT 0)`;
* `Uo₀.N := Σ p : P, (L.leaf.J p → Ans)`;
* `Uo₀.t p y := (p, match rec_0 p.2 y with | some opp => outCarry_0 opp p.1 | none => ⟨0, by decide⟩)`;
* `Uo₀.nb p y := ⟨p, fun j => y (L.leaf.block p j)⟩`;
* `Uo₀.exitOne (p_t, carry) ⟨p_n, v⟩`: holds iff $p_t = p_n$ and the isolated
  zero-base owner call on `im_log` ([Uniform2754WorkerThreeRebase](Uniform2754WorkerThreeRebase.md) §4)
  reaches a finite first return to the saved caller link with `x10 = 1`.
  Concretely, initialize `im_log` at the width-$2^{d_p}$ owner entry
  (`0x7180` -> `tree_4` at `0x74c0` for $d_p = 4$; `0x7238` -> `tree_5` at
  `0x7c28` for $d_p = 5$; `0x72f0` -> `tree_6` at `0x840c` for $d_p = 6$, with
  saved return link `0x7190`, `0x7248`, `0x7300` respectively), `x2 = 0x18d0`,
  `x11 = mem64[4320] = pos(p_t)`, `mem64[4376] = d_{p_t}`, `TARGET = mem64[x2 + 32] = carry.val`,
  `PAD = mem64[x2 + 40] = 0`, zero-base row-2 endpoints `E(2, i) = 0` for
  $0 \le i < 8 \cdot 2^{d_{p_t}}$ in `[0x44000, 0x44000 + 256 \cdot 2^{d_{p_t}})`,
  clean menu cache flags (offset `+56` zeroed at every 64-byte slot in
  `[0x80000, 0x80000 + 8192 \cdot 2^{d_{p_t}})`), intact count banks and ROM
  payload at `0xff6000`, and oracle table $H_v : \text{Query} \to \text{Ans}$
  sending `(L.leaf.block p_n j).1` to `v j` and all other queries to `0`
  (well-defined by `L.leaf.block.injective`; every query issued by `menu`,
  `_owner_tip`, `_pair`, and `('offer', 0)` before caller return has
  `row2752 q = some (.leaf p_t)`, hence lies in `L.leaf.J p_t`). `exitOne` is
  `True` iff there exists an instruction count $k \in \mathbb{N}$ at which the
  RISC-V step function first reaches the saved caller link `0x7190 / 0x7248 / 0x7300`
  and at that state `x10 = 1`.
* **`Uo₀.t_hi p y y' h`:** rewrite by `rec0_hi h` (`2` lines);
* **`Uo₀.nb_F p y y' h`:** `congrArg (Sigma.mk p) (funext fun j => h _ (L.leaf.own p j))` (`1` line).

---

## 5. Downstream interface properties and Lean cost summary

1. **Disabled-tag absence for `R2` and `R3`:** By construction of `Ut₀.zeros`,
   `Us₀.zeros`, and `Ub₀.zeros`, every element has first component `some _`, so
   `(none, v) ∉ U.zeros a` holds unconditionally for all `v : R.J a → Ans`.
   Whenever `¬ U.enabled a x`, `U.e a x = none`, so `(U.e a x, v) ∉ U.zeros a`
   holds immediately (`by simp`).
2. **Owner install identity for `R3`:** On `(L.leaf.place p).install x v`,
   $(L.\text{leaf.place } p).\text{fresh}\;x\;v\;j$ gives
   $$\text{Uo}_0.\text{nb}\;p\;\big((L.\text{leaf.place } p).\text{install}\;x\;v\big) = \langle p, v\rangle$$
   by `funext` (`1` line), so `OwnerFacts.issue` reduces directly to proving
   `Uo₀.exitOne (p, carry) ⟨p, v⟩` on the replacement block `v`.
3. **Cylinder constancy for `R4` and `R5` (`rec_keep`):** On any active upper
   return-`1` cylinder $[r]$ ($(r, \text{opp}) \in \mathcal{S}_l(a, \text{tri}, c)$),
   Corollary 2 of Lemma 3.3 ensures `U.W a y = False` for every free completion
   $y|_{J_l(a)} \in [r]$; on disabled states `U.W a y = False`; on singletons
   the whole block is fixed. Thus `W2752` is constant across free completions of
   every atom of the `UpperLaw §3.3` / [ReaderMixture2752](ReaderMixture2752.md) §2
   partition.
4. **Lean transcription budget (`S`, ~150 lines, zero `decide` tables):**
   * One pure module `Uniform2752ReaderRowsLog.lean` (~150 lines, `< 5 s` build
     time, `< 2 GB` RAM): defines `q_end`, `tau`, `J_HT3`, `sel_3..sel_0`,
     `outCarry`, `Ut₀`, `Us₀`, `Ub₀`, `Uo₀`, and `fixedFactors` parametrically
     in `(D : Finset Query) (hbook : Bank.book ⊆ D)`, with every `*_hi` and
     `nb_F` field proved in 1–3 lines of `congr` / `funext`.
