# Capped-Log Row Determinism, Owner Rebasing, Prefix Equivalence, and Interface Closure at 2,752 (`R1`–`R3`, `A5`, `S11`, `F`)

## Scope and target obligations

This note provides complete, transcription-grade proofs closing all remaining open mathematical obligations in **Item 3** of [OpenMath2752](OpenMath2752.md) on the 80-word capped 15-payment failure-log signer `SignLogCode2752` (instruction SHA-256 `eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3`, [Uniform2754WorkerThreeLogCap2752](Uniform2754WorkerThreeLogCap2752.md) §2; uncapped 8,006-word baseline `SignLogImage2752` `955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5` in [SignLogImage2752.lean](../../src/SignLogImage2752.lean)):

1. **`R1` Lemma 3.3 — Exact RV64 common-request determinism and memory-read isolation (§1):**
   Complete RV64 address-footprint and step-lockstep proof for `tree l` ($l \in \{3, 2, 1, 0\}$) from `_frames` (`0x581c`, `0x4d2c`, `0x4200`, `0x375c`) to caller return (`mem64[0xb2000]`), proving shift-quotient isolation on `mem64[4320] >>> SHIFT[ℓ]`, strict below-`END` list and bucket-chain reads (`0x3be8`, `0x3c18`, `0x3c54`), complete non-reading of partial field-buffer writes in `[0x70000, 0x710e0)` and mark buffers `[0x800000, 0x830000)`, cylinder disjointness of $\mathcal{S}_l$, and disjointness from $\mathcal{Z}_l(a)$ ([ReaderRowsLog2752](ReaderRowsLog2752.md) §3).
2. **`R1` §4.4 — Physical-to-zero-base owner bisimulation and `MenuChain.walk` degree-parameter independence (§2):**
   Complete proof that `MenuChain.walk` ([MenuChainSpec2752.lean](../../src/MenuChainSpec2752.lean#L47-L52)) has first projection (degree-`0` endpoint) and emitted query sequence completely independent of the target mark degree $d \in \{0, \dots, 7\}$, that bytes `+24..+47` of every 64-byte menu cache slot in `[0x80000, 0x80000 + 8192 n)` are write-only throughout `menu` (`0x6da8..0x7028`) and `owner_tree` (`0x74c0..0x8c70`), and that query conjugation by $\Psi_{Z(p)}$ on `[0x44000, 0x44000 + 256 n)` yields an instruction-by-instruction bisimulation between physical `owner_tree` (under *arbitrary* message digits $(D_0, D_1) = (\text{mem}_8[5120], \text{mem}_8[5121]) \in \{0, \dots, 7\}^2$) and isolated zero-base `Uo₀.exitOne`, together with common-request determinism of `Uo₀.exitOne`.
3. **`R2` Theorem 2.2, `R2` Lemma 3.3, & `R3` §§3–4 — Coupled RV64 state invariant, `any_short_le` loss routing, and `UpperFacts.issue` / `OwnerFacts.issue` (§3):**
   Explicit 6-clause RV64 machine invariant $\mathcal{I}_{\mathrm{cap}}$ coupling the enlarged demand-driven 80-word capped traversal (`12250/2640/1250` and `11800/2540`, `Full -> Miss`, tail-appended bucket chains `0x3be8/0x3c18/0x3c54` with 256-entry limit, and mutable 64-byte owner cache across arbitrary pauses/resumes) to the static `LocalRows` old-width reference lists under `¬ short nd`; self-contained stopped-prefix decoupling and Lean routing of `E_ovf` through `Uniform2752.JoinTails.any_short_le` ([Uniform2752JoinTails.lean](../../src/Uniform2752JoinTails.lean#L129-L136)) inside the $1279 / 2^{e_i + 10}$ slack (avoiding the $2^{-87}$ cap of `Cover.remainder_le`); and formal closure of `UpperFacts.issue` and `OwnerFacts.issue` ([Uniform2752MaskFirstFacts.lean](../../src/Uniform2752MaskFirstFacts.lean#L43-L81)) via `judgeAll_ok_iff` / `judgeAll_bad_iff` ([Uniform2752Judge.lean](../../src/Uniform2752Judge.lean#L126-L153)).
4. **`A5`, `S11`, & `F` capped-log interface closure verification (§4):**
   Exact verification of `CapStageModel` field equivalence ([CapCoverAudit2752](CapCoverAudit2752.md) §1), startup-vs-retry stage read-domain completeness (`AtRequest` / `Reached` / `ComparedVisit` + `HasCounts` preservation across all four failure prefixes), `VisitsCap` 15-slot moving-limit guard $L(j) = 2^{25} - j \cdot 2^{21}$ (`62,805,287,472 < 2^{36}` cover reserve, `67,017,582,400 < 2^{36}` universal ceiling, tail $< 0.041152 \cdot 2^{-395}$), and `F` first-fill request floor ($3{,}219{,}371 \ge 3{,}217{,}187$).

Standalone script [ReaderCappedRowsProof2752.py](scripts/ReaderCappedRowsProof2752.py) executes the assembled 8,006-word RV64 image `eb9d8170…` and exact integer/rational checks verifying §§1–4.

---

## 1. RV64 memory-read isolation and common-request determinism (`R1` Lemma 3.3)

### 1.1 Exact PC windows and memory map of `tree l` ($l \in \{3, 2, 1, 0\}$)

On both `SignLogCode2752` (`eb9d8170…`) and `SignLogImage2752` (`955d7e95…`), each HT tree routine `tree l` (`generators/ht3_image_2752.py:905–930`) saves `x1` at `mem64[0xb2000]`, saves `x11 = tnum_l(a)` at `mem64[0xb2008]`, calls `leaves`, and returns to its search setup PC (`cap_l`), which writes offer credit `mem32[0xb2010]`, initializes hash port registers `(x5, x10, x11, x12) = (0, 0x2000, 64, 0x2040)` with `mem64[0x2008] = tnum_l(a)`, builds all $2 N_l - 1$ heap descriptors (`_frames`, plus `init` at `0x3be8` on `SignLogCode2752` for $l \in \{2, 1, 0\}$), and enters `seek_l`:

| Layer $l$ | Judge $\ell$ | $N_l$ | `cap_l` (post-`leaves`) | `seek_l` | `partner_l` (`0x3c18` at `-4`) | `twin_l` (`0x3c54` at `-4`) | `Full_l` | `Miss_l` | `offer_ℓ` | `L_2, L_3` (root-child `LIMIT`) | Heap end |
| :---: | :---: | ---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3` (`HT3`) | — | `412` | `0x581c` | `0x5a3c` | `0x5ad8` | `0x5c74` | `0x5cb8` | `0x5df8` | inline | `0xf81e0`, `0x176618` | `0x4d7288` |
| `2` (`HT2`) | `3` | `512` | `0x4d2c` | `0x4f2c` | `0x4fc8` | `0x51a4` | `0x51e8` | `0x5414` | `0x316c` | `0x115d80`, `0x1d6fe0` | `0x7b0840` |
| `1` (`HT1`) | `2` | `992` | `0x4200` | `0x4428` | `0x44c4` | `0x46a0` | `0x46e4` | `0x4910` | `0x2c10` | `0x1086c0`, `0x1ab5f0` | `0x7b8880` |
| `0` (`HT0`) | `1` | `512` | `0x375c` | `0x3954` | `0x39f0` | `0x3b8c` | `0x3bd0` | `0x3dfc` | `0x2648` | `0x11c300`, `0x1eb9c0` | `0x77e980` |

Here `Heap end` is `LAST.LIMIT + 40 · c_{\mathrm{tip}}` (`72 c_k` bytes per non-root frame $2 \le k < 2 N_l$: `32 c_k` bytes for the 32-byte record array `[START(k), LIMIT(k))` followed by `40 c_k` bytes containing `[LIMIT(k), LIMIT(k) + 512)` for root children $k \in \{2, 3\}$ or second-pass pointer tables `[OUT(k), STOP(k))` with `STOP(k) = LIMIT(k) + 4 c_k` on `HT3`), strictly below `0x800000`.

### 1.2 Theorem 1.1 (Shift-quotient isolation and read/write memory partition)

Fix $l \in \{3, 2, 1, 0\}$ and consider any execution of `SignLogCode2752` (or `SignLogImage2752`) starting at `cap_l` with `x2 = 0x18d0`, `x3 = 0xb2000`, `mem64[0xb2000] = link_l` (`even`, outside the search interior), and `mem64[0xb2008] = tnum_l(a)`, running until first arrival at `pc = link_l`.

1. **Read-only external inputs:** Every byte read during `[cap_l → link_l]` that was **not** previously written during `[cap_l → link_l]` belongs to:
   * instruction words in `.text` (`[0x1000, 0x8d18)`) and read-only tables in `.rodata` (`[0xff6000, 0x1000000)`);
   * the leaf-triple array `tri` in `[0x80000, 0x80000 + 72 N_l)` ($29{,}664$, $36{,}864$, $71{,}424$, $36{,}864$ bytes for $l = 3, 2, 1, 0$);
   * control words `mem64[0xb2000]` (return link) and `mem64[0xb2008]` (`tnum_l(a)`);
   * for $l \in \{2, 1, 0\}$ ($\ell = l + 1 \in \{3, 2, 1\}$) only:
     - `mem64[4328 + 8ℓ]` (`Tree.offset`, [SignUpperOfferHash.lean](../../src/SignUpperOfferHash.lean#L33)) and the **shifted quotient** `mem64[4320] >>> SHIFT[ℓ]` (`SHIFT = [9, 19, 28, 37]`, `Tree.shift`, [SignUpperOfferHash.lean](../../src/SignUpperOfferHash.lean#L35-L36));
     - `TARGET = mem64[0x18f0]` (`x2 + 32`), initial `PAD = mem64[0x18f8]` (`x2 + 40`, `0` on entry), and the DP count banks `allCounts` in `[0x10000, 0x40000)`.
   * For $l = 3$ (`HT3`), `callback = None` (`generators/ht3_image_2752.py:864–866`), so **no** address in `[0x1000, 0x2000)` (`4320..5200`, `0x18d0..0x1980`), `[0x10000, 0x40000)`, or `.rodata` is ever read after `0x581c`.
2. **Exact shift-quotient dependence on `mem64[4320]` ($l \in \{2, 1, 0\}$):**
   Across the entire search window `[cap_l → link_l]` (including `[0x3be8, 0x3cac)` and `offer_ℓ`), `mem64[4320]` (`0x10e0 = x2 - 2032`) is loaded at a **single** instruction: word `5` (`0x81013303`, `ld x6, -2032(x2)`) of `UpperOffer.packetCode` ([SignUpperOfferHash.lean](../../src/SignUpperOfferHash.lean#L16-L23)), immediately followed at word `6` by `srli x6, x6, SHIFT[ℓ]`, storing `x6` to `mem64[0x4008]` at word `7` and overwriting `x6` before return. Consequently, all lower coordinate bits `mem64[4320] mod 2^{SHIFT[ℓ]}` (which vary across visits to different descendants of upper tree $a$), as well as lower leaf-digit words `mem64[4328 + 8m]` for $m < \ell$ (read only inside `leaves` prior to `cap_l`), are **completely unread and invisible** to `[cap_l → link_l]`.
3. **Disjointness from signature field buffer and mark buffers:**
   Every memory store during `[cap_l → link_l]` targets:
   * `[0x18f8, 0x1900)` (`PAD`, when $l < 3$),
   * `[0x2000, 0x2060)` (`PACKET` and 32-byte reply),
   * `[0x4000, 0x4060)` (`GROUP` offer packet/reply, when $l < 3$) and `[0x42000, 0x420b0)` (`DIGITS` unranking scratch, when $l < 3$),
   * `[0x92040, 0x92040 + 64(2 N_l - 1))` (64-byte frame descriptors),
   * `[0xb2010, 0xb2070)` (offer counter `+16` and 11-register callback save area `+24..+104`),
   * `[0xc0000, 0x7b8880)` (32-byte list slots and root-child head / second-pass pointer tables).
   In particular, `[cap_l → link_l]` **neither reads nor writes** `[0x70000, 0x710e0)` (the 180-triple, 24-byte-stride `PackValue` signature field buffer `[0x70000, 0x70000 + 24 · 180)`), `[0x44000, 0x50000)` (`ROW2`), `[0x58000, 0x60000)` (failure bitmaps and log), or `[0x800000, 0xfcf000)` (chain marks). Partial signature field writes from `decode`, `path`, `reveal`, or earlier aborted paid visits can never feed back into tree search control. $\square$

### 1.3 Lemma 1.2 (Strict write-before-read discipline on heap frames, list slots, and bucket heads)

Throughout `[cap_l → link_l]`, maintain for every non-root frame $2 \le k < 2 N_l$ the live slot boundary `END(k) = START(k) + 32 · n_k` ($0 \le n_k \le c_k$, `LIMIT(k) = START(k) + 32 · c_k`):

1. **Frame descriptors:** `_frames` writes every field read by `seek`, `partner`, `twins`, `Full`, and `batch` (`START`, `END := START`, `LIMIT`, `MOD`, `LEFT`, `PARENT`, `STEP := 0`, `CUR := 0`, `HEADER`/tip pointer, `COMPLETE := 0`, `OUT := LIMIT`, `USED := LIMIT`, `STOP := LIMIT + 4 c_k`) before `seek_l` begins, and writes `x7 := 0`, `x26 := 0`, `x27 := 131`.
2. **Occupied list slots `[START(k), END(k))`:** A 32-byte slot `addr = END(k)` is committed (`END(k) ← addr + 32`) *only after* `_tip` or `_pair` has written all 32 bytes of `[addr, addr + 32)`:
   * `+0..+15`: two 64-bit reduced payload words;
   * `+16..+23`: tip metadata `(nonce, 0)` at `HT` tips (or `(half_ptr_0, half_ptr_1)` at `Owner` tips), or `(left_ptr, right_ptr) ∈ [START(2k), END(2k)) × [START(2k+1), END(2k+1))` at internal joins;
   * `+24..+27`: reduced parent tag `((val mod 2^{120}) mod MOD(k))`;
   * `+28..+31`: `0` (subsequently updated only to `1` by non-root `twins`, or to a 32-bit pointer in `[START(k), END(k))` by root-child `append` at `0x3c54`).
3. **No read at or above `END(k)` in `partner`, `twins`, `scan`, `append`, or `batch`:**
   * *Non-root `partner` ($k \ge 4$, or $k = 1$ on uncapped `SignLogImage2752`):* at `STEP(parent) = 2j + b`, before reaching `partner`, every prior half-step $0, \dots, 2j + b - 1$ and the current supplier demand have completed without `Miss`, forcing `n_{2p} ≥ j + 1` and `n_{2p+1} ≥ j + b`. Hence the peer scan limit `x22 = START(peer) + 32(j + b) ≤ END(peer)`, so `x16 ∈ [START(peer), x22)` reads exclusively inside `[START(peer), END(peer))`.
   * *Non-root `twins` ($k \ge 4$, or $k \ge 2$ on uncapped `SignLogImage2752`):* `x16` walks `[START(k), x8)` where `x8 = END(k)` is the newly written slot prior to `END(k) ← x8 + 32`, comparing only committed slots `< END(k)` against the newly written `[x8, x8 + 16)`.
   * *Root-child bucket tables on `SignLogCode2752` ($k \in \{2, 3\}$, $l \in \{2, 1, 0\}$):* `init` (`0x3be8`, called at the end of `_frames`) zeroes all `128 × 4 = 512` bytes of `[LIMIT(2), LIMIT(2) + 512)` and `[LIMIT(3), LIMIT(3) + 512)` before `seek_l` begins. Every head load in `scan` (`0x3c18`) or `append` (`0x3c54`) addresses `LIMIT(k) + 4 · label` with `0 ≤ label < MOD(k) ≤ 128`, hence lies inside that zeroed 512-byte table; and every nonzero link word stored by `append` is a newly committed slot address `x8 ∈ [START(k), END(k))` whose own `+28` word was zeroed before insertion. Thus every pointer dereferenced by `0x3c18` or `0x3c54` lies strictly inside `[START(k), END(k)) ∪ [LIMIT(k), LIMIT(k) + 512)`.
   * *`HT3` second pass (`batch`, $l = 3$, and uncapped `SignLogImage2752`):* `finish_list` sets `COMPLETE(k) ← END(k)` and writes `OUT(k)..USED(k)` sequentially starting at `OUT(k) = LIMIT(k) ≤ STOP(k)` from `[START(k), END(k))`; `old_pair`, `lone`, and `combine` read exclusively from `[START(k), COMPLETE(k)) ⊆ [START(k), END(k))` and `[OUT(k), USED(k))`.
   * *Scratch buffers (`PACKET`, `GROUP`, `DIGITS`, callback save):* every word read after `ECALL` or during `unrank`/restore is written earlier in the same packet, `writeHash`, `unrank`, or callback-entry block.

Therefore, pre-existing memory contents in `[END(k), LIMIT(k))`, stale head cells, and uninitialized scratch never influence any executed instruction. $\square$

### 1.4 Theorem 1.3 (`R1` Lemma 3.3 — Common-request determinism and cylinder disjointness)

Fix $l \in \{3, 2, 1, 0\}$ and an active input (`tri ∈ Tri_3` for $l = 3$; `(a, tri, c) ∈ E_l^{\mathrm{act}}` for $l \in \{2, 1, 0\}$). Let Run 1 and Run 2 be any two completed executions of `[cap_l → link_{l,1}]` and `[cap_l → link_{l,2}]` on `im_log` (`SignLogCode2752` or `SignLogImage2752`) whose entry states carry that same active input (with `PAD = 0` and intact `allCounts` when $l < 3$) and whose examined partial oracle maps $r_1 : \mathrm{dom}(r_1) \to \mathrm{Ans}$ and $r_2 : \mathrm{dom}(r_2) \to \mathrm{Ans}$ ($\mathrm{dom}(r_i) \subseteq J_l(a)$, where $J_3(\_) := J_{\mathrm{HT3}}$) satisfy
$$\forall q \in \mathrm{dom}(r_1) \cap \mathrm{dom}(r_2), \qquad r_1(q) = r_2(q).$$
Then:
1. Run 1 and Run 2 execute the **exact same number $T$ of RISC-V steps** before reaching `link_{l,1}` and `link_{l,2}`, issue the **exact same ordered query list** `[q_1, …, q_M]` ($\mathrm{dom}(r_1) = \mathrm{dom}(r_2)$ and $r_1 = r_2$), and return the **exact same exit code** `x10 ∈ {0, 1}`;
2. When `x10 = 1`, Run 1 and Run 2 finish with **identical root-pair pointers** `(x17, x18)`, **identical occupied slot counts** `END(k)`, and **byte-identical committed record arrays** `[START(k), END(k))` for all $2 \le k < 2 N_l$, whence walking child links `+16/+20` from `(x17, x18)` down to tips (`path(a, l)`) produces **$\mathrm{opp}_1 = \mathrm{opp}_2$**.

*Proof:* Define a step-indexed coupling relation $\mathcal{R}_t(s_1, s_2)$ ($t \ge 0$) between the two machine states prior to caller return asserting:
(i) `s_1.pc = s_2.pc ≠ link_{l,i}`;
(ii) equality of all live registers (with `mem64[0xb2000]` holding each run's own `link_{l,i}`, which is never read until the final `ld x1, 0(x3); jalr x0, 0(x1)` at `return`);
(iii) equality on every address in the read-only input footprint of Theorem 1.1(1)–(2) (specifically `tri`, `mem64[0xb2008] = tnum_l(a)`, and for $l < 3$: `mem64[4328 + 8ℓ]`, `mem64[4320] >>> SHIFT[ℓ]`, `mem64[0x18f0] = c.val`, `mem64[0x18f8]`, and `[0x10000, 0x40000)`); and
(iv) equality on every initialized word of `[0x92040, 0x92040 + 64(2 N_l - 1))`, `[0xb2010, 0xb2070)` (as written), `[START(k), END(k))` for all $2 \le k < 2 N_l$, `[LIMIT(2), LIMIT(2) + 512)` and `[LIMIT(3), LIMIT(3) + 512)` (on `SignLogCode2752`; or `[OUT(k), USED(k))` in `batch`), and live packet/reply/digit scratch.

At $t = 0$ (`pc = cap_l`), $\mathcal{R}_0$ holds because both runs have identical active input (`tri`, `tnum_l(a)`, and `(a, c, PAD = 0, allCounts)` when $l < 3$) while no frames or slots are yet initialized. Suppose $\mathcal{R}_t(s_1, s_2)$ holds before return:
* **Ordinary instruction at `s_1.pc = s_2.pc`:** By Theorem 1.1 and Lemma 1.2, every register or memory byte read by the fetched instruction (except `ld x1, 0(x3)` at `return`) either lies in the common read-only footprint (accessing `mem64[4320]` only through `mem64[4320] >>> SHIFT[ℓ]`) or was already written during `[cap_l → s_i]` and hence agrees by (iv). Thus both runs compute equal values, write equal bytes to the same destination address (preserving (iv)), and transition to equal next PCs (or both execute `ld x1, 0(x3); jalr x0, 0(x1)` at `return`, reaching `link_{l,1}` and `link_{l,2}` simultaneously with identical `x10`, `(x17, x18)`, and `[START(k), END(k))`).
* **Hash `ECALL` (`x5 = 0`):** The 64-byte source buffer (`[0x2000, 0x2040)` in `_tip`/`_pair`, or `[0x4000, 0x4040)` in `offer_ℓ`) lies in the live written scratch of (iv), so `hashInput s_1 = hashInput s_2 =: q`. Every query issued during `[cap_l → link_l]` belongs to $J_l(a)$ ([SignLogAtRequest2752](SignLogAtRequest2752.md) §4.1), so $q$ is examined by both runs: $q \in \mathrm{dom}(r_1) \cap \mathrm{dom}(r_2)$. By hypothesis, $r_1(q) = r_2(q)$, so `writeHash` writes identical 32-byte replies to `[0x2040, 0x2060)` or `[0x4040, 0x4060)` and advances both PCs by `4`, preserving $\mathcal{R}_{t+1}$.

Since Run 1 is completed, it reaches `return` at some finite step $T$, forcing Run 2 to reach `return` at the exact same step $T$ with identical query trace, identical `x10`, and (when `x10 = 1`) identical `(x17, x18)` and `[START(k), END(k))`. Because `path(a, l)` computes $\mathrm{opp}(i)$ for each leaf $i \in \mathrm{Fin}\;N_l$ solely by following `+16/+20` child pointers from `(x17, x18)` through `[START(k), END(k))` and reading the opposite tip's two 64-bit limbs `+0..+15`, $\mathrm{opp}_1 = \mathrm{opp}_2$.

**Immediate corollaries ([ReaderRowsLog2752](ReaderRowsLog2752.md) §3 Corollaries 1–2):**
* *Cylinder disjointness:* If $(r_1, \mathrm{opp}_1), (r_2, \mathrm{opp}_2) \in \mathcal{S}_l(\dots)$ and $v \in [r_1] \cap [r_2]$, then $r_1|_{D_{12}} = v|_{D_{12}} = r_2|_{D_{12}}$ on $D_{12} := \mathrm{dom}(r_1) \cap \mathrm{dom}(r_2)$, so $(r_1, \mathrm{opp}_1) = (r_2, \mathrm{opp}_2)$. Thus `sel_l` is single-valued.
* *Disjointness from `zeros`:* If $(r, \mathrm{opp}) \in \mathcal{S}_l(a, \mathrm{tri}, c)$ and $v|_{\mathrm{dom}(r)} = r$, no return-`0` execution with active input `(a, tri, c)` and block $v$ can exist (its examined partial map $r_0 = v|_{\mathrm{dom}(r_0)}$ agrees with $r$ on $\mathrm{dom}(r_0) \cap \mathrm{dom}(r)$, contradicting `0 ≠ 1`), so $(\mathrm{some}\;(a, \mathrm{tri}, c), v) \notin \mathcal{Z}_l(a)$. $\square$

---

## 2. Physical-to-zero-base owner bisimulation and `MenuChain.walk` `d`-independence (`R1` §4.4)

On a physical paid visit to place $p \in P$ ($d_p \in \{4, 5, 6\}$, $n = 2^{d_p} \in \{16, 32, 64\}$), `menu` (`0x6da8..0x7028`, `generators/sign_image_2752.py:777–868`) reads **two** visit-dependent regions that differ from the isolated zero-base `Uo₀.exitOne (p, carry) ⟨p, v_0⟩` state of [ReaderRowsLog2752](ReaderRowsLog2752.md) §4.4:
1. the row-2 endpoint buffer `ROW2 = [0x44000, 0x44000 + 256 n)` (`8 n` 32-byte records holding 129-bit triples $Z(p) = (Z_{q, 0}, Z_{q, 1})_{0 \le q < 4n}$, versus all zeros in `Uo₀.exitOne`);
2. the message digest's decoded row-0 and row-1 ring digits `D_0 = mem8[5120] ∈ {0, …, 7}` (`lbu x23, (5120 - STATE)(x2)` at half-chain setup, `sign_image_2752.py:842`) and `D_1 = mem8[5121] ∈ {0, …, 7}` (`lbu x23, (5121 - STATE)(x2)` at quarter-chain setup, `sign_image_2752.py:828`), versus `D_0 = D_1 = 0` in `Uo₀.exitOne`.

We prove that (2) affects **only** write-only mark slots `+24..+47` that are never read during `owner_tree`, while (1) is **exact query conjugation** by the rebasing involution $\Psi_{Z(p)}$.

### 2.1 Lemma 2.1 (`MenuChain.walk` degree-parameter independence)

In `Alias29.U2752.Signer.MenuChain` ([MenuChainSpec2752.lean](../../src/MenuChainSpec2752.lean#L47-L56)):
```lean
def walk (q : Hash) (hdr : Word) (base d : Nat) : Nat → Triple → Triple × Triple
  | 0, x => (x, x)
  | n+1, x =>
    let y := absorb q hdr (serial base n) x zero
    let ans := walk q hdr base d n y
    (ans.1, if d = n+1 then x else ans.2)
```
For every oracle `q : Hash`, `hdr : Word`, `base : Nat`, fuel `m : Nat`, starting triple `x : Triple`, and any two degree parameters `d_1, d_2 : Nat`:
1. `(walk q hdr base d_1 m x).1 = (walk q hdr base d_2 m x).1`;
2. `walk q hdr base d_1 m x` and `walk q hdr base d_2 m x` evaluate `q` on the **exact same sequence of `m` unary queries** `[query hdr (serial base (m - 1)) x zero, …]`;
3. When $d_1, d_2 \in \{0, \dots, 7\}$, the concrete RV64 routine `chain` (`pc = 28712 = 0x7028..0x7150`, `MenuChain.Ready` $\to$ `MenuChain.Done` in `MenuChainRun2752.lean:199`) executes the **exact same 243 RV64 instructions** (with `beq x4, x29` storing `(13, 14, 15)` to `x30 = dest + 24..+40` unconditionally or on match without branching over any `HASH` or arithmetic instruction; see `alias(0x3194, 0x31a4)` where `beq`/`bne` skips 3 stores only or executes fixed straight-line select), issues the **exact same 8 `ECALL` queries** (`1` pair query at `pairTag base nonce` + `7` unary queries at `serial base 6 .. serial base 0`), and writes the **exact same degree-`0` endpoint `(spec q s hdr base 0 nonce).1` to `dest + 0..+16`** and `131` to `dest + 56`, differing **solely** in `dest + 24..+47` (`load t (dest + 24) = (spec q s hdr base d nonce).2`).

*Proof:* Claims (1) and (2) hold by immediate induction on `m`: at `m = 0`, `(x, x).1 = x` issues `[]`; at `m + 1`, `y = absorb q hdr (serial base m) x zero` does not mention `d`, and the induction hypothesis on `(m, y)` gives identical first projection `ans.1` and identical remaining `m` unary queries. Claim (3) follows directly from `MenuChain.run` (`src/MenuChainRun2752.lean:199`) and `MenuChain.Done` ([MenuChainSpec2752.lean](../../src/MenuChainSpec2752.lean#L97-L107)): `Ready` requires `d ≤ 7` (satisfied by `D_0, D_1 ∈ {0, …, 7}` on every decoded digest and by `0 ≤ 7` on zero-base), `Done.root` gives `load t dest = (spec q s hdr base d nonce).1 = (spec q s hdr base 0 nonce).1`, and `Done.frame` + `Done.flag` isolate all `d`-dependent memory differences to `[dest + 24, dest + 48)`. *(Note on instruction count: `chain` skips 3 `sd` instructions when `serial ≠ wanted`, changing step count by at most 3 ordinary steps per cold fill when $d = 0$ vs $1 \le d \le 7$, with zero effect on queries, registers outside `clobbered`, or any byte outside `[dest + 24, dest + 48)`.)* $\square$

### 2.2 Lemma 2.2 (Write-only isolation of `slot + 24..+47` throughout `owner_tree`)

For width $n = 2^{d_p} \in \{16, 32, 64\}$, partition the menu cache `[0x80000, 0x80000 + 8192 n)` into $70 n$ disjoint 64-byte slots `slot(z, s) = 0x80000 + 8192 z + 64 s` ($0 \le z < n$, $0 \le s < 70$: quarters $0 \le s < 20$, halves $20 \le s < 70$). Throughout `owner_tree` (`0x74c0..0x7c28`, `0x7c28..0x840c`, `0x840c..0x8c70`, including `menu` at `0x6da8..0x7028`, `chain` at `0x7028..0x7150`, `[0x3be8, 0x3cac)`, and `OwnerOffer` at `0x20ec..0x2644`), **no instruction ever reads any byte in `[slot(z, s) + 24, slot(z, s) + 48)`**.

*Proof:* Inspect every load targeting `[0x80000, 0x100000)` during `owner_tree` (`generators/sign_image_2752.py:775–895`):
1. Half-slot readiness check (`L789`): `ld x6, 56(x31)` reads `+56`.
2. Quarter-slot readiness check (`L823`): `ld x7, 56(x22)` reads `+56`.
3. Half-chain input pointer loads (`L839–840`): `lwu x6, 48(x31); lwu x7, 52(x31)` read `+48, +52` of the cold half slot `x31` (just written at `L821`), and `chain` (`MenuChain.load`, [MenuChainSpec2752.lean](../../src/MenuChainSpec2752.lean#L27-L28)) reads `[x6, x6 + 24)` and `[x7, x7 + 24)` (`+0..+23` of the two certified quarter slots).
4. `.bgsOwnerRoot` input loads (`L858–860`): `lwu x6, 16(x20); lwu x7, 20(x20)` load the two certified half-slot pointers from the tip record, and `alias(0x3094, 0x30ac)` (`MenuChain.load`) reads `[x6, x6 + 24)` and `[x7, x7 + 24)` (`+0..+23` of the two half slots).
5. Heap traversal and `OwnerOffer`: heap descriptors live at `0x101040..`, list records at `0x104000..`, control at `0x100000`, count banks at `[0x10000, 0x40000)`, `DIGITS` at `0x42000`, and `GROUP` at `0x4000` — none accesses `[0x80000, 0x100000)`.

Bytes `slot + 24..+47` (and the quarter nonce `slot + 48..+51`) are read **only** at `opening` (`sign_image_2752.py:915–934`), *after* `owner_tree` has already exited to `0x7190 / 0x7248 / 0x7300` with `x10 = 1`. $\square$

### 2.3 Definition 2.3 (Exact row-2 query rebasing involution $\Psi_{Z(p)}$)

Let $Z(p) = (Z_{q, 0}, Z_{q, 1})_{0 \le q < 4n}$ be any tuple of canonical 129-bit triples (`Triple` with `lo : Word`, `mid` having bits `57..63` equal to `(r % 131) <<< 57`, `hi = (r % 131) >>> 7`, so the packed 258-bit pair payload `P_258(x, y)` in words `3..7` of `MenuChain.packet` [MenuChainSpec2752.lean](../../src/MenuChainSpec2752.lean#L30-L38) injects `(x, y)` into `BitVec 258`, with `P_258(zero, zero) = 0`).

For any 1-block query $Q = \text{mkQuery } 1\;\_\;w$, `MenuChain.packet` sets:
* `w 0 = (pos(p) <<< 8) ||| 231`,
* `w 1 = pairTag (2^{26} + 256 + q · 2^{14}) ν = (2^{26} + 2048 + q · 2^{14}) + ν · 2^{32}` (`deg1 = (w 1 >>> 8) % 64 = 8`, `row = (w 1 >>> 26) % 64 = 1`, quarter site `q = ((w 1 % 2^{26}) >>> 14) < 4n`, nonce `ν = w 1 >>> 32`),
* `w 2 = 0`, and `(w 3, w 4, w 5, w 6, w 7)` holding the 258-bit payload (bits `62..63` of `w 3` through bit `63` of `w 7`, with low 62 bits of `w 3` equal to `0`).

Define the **XOR rebasing involution** $\Psi_{Z(p)} : \mathrm{Query} \to \mathrm{Query}$ on 1-block queries $Q = \langle 0, B\rangle$ by:
* If `w 0 = (pos(p) <<< 8) ||| 231`, `w 2 = 0`, `(w 1 >>> 8) % 64 = 8`, `(w 1 >>> 26) % 64 = 1`, `(w 1) % 2^{14} = 2048`, and `q := ((w 1 % 2^{26}) >>> 14) < 4n`, XOR words `3..7` of $Q$ with words `3..7` of `MenuChain.packet (w 0) (w 1) Z_{q, 0} Z_{q, 1}`;
* Otherwise, $\Psi_{Z(p)}(Q) := Q$.

**Key properties of $\Psi_{Z(p)}$:**
1. *Exact involution:* $\Psi_{Z(p)}(\Psi_{Z(p)}(Q)) = Q$ for all $Q \in \mathrm{Query}$ (XORing a fixed 5-word mask twice is the identity, and `(w 0, w 1, w 2)` are preserved so the branch condition is invariant).
2. *Block preservation:* Since `(w 0, w 1)` are unchanged, `classifyQuery (Ψ_{Z(p)} Q) = classifyQuery Q` (`= .ringQuarter`), `row2752 (Ψ_{Z(p)} Q) = row2752 Q = some (.leaf p)`, and `deepPlace (Ψ_{Z(p)} Q) = deepPlace Q = none`. Thus $\Psi_{Z(p)}$ restricts to a bijection on $L.\mathrm{leaf.J}\;p$ whenever $D$ is closed under $\Psi_{Z(p)}$ on `.ringQuarter` queries at $p$ (and in particular on `Bank.book ⊆ D`, which contains *every* 1-block query `⟨0, B⟩`!).
3. *Zero-to-physical conjugation on all owner queries:*
   * On a quarter degree-`7` pair query `Q_0 = MenuChain.query hdr (pairTag base_q ν) zero zero` (where words `3..7` are `0`), $\Psi_{Z(p)}(Q_0) = \text{MenuChain.query } hdr\;(\text{pairTag } base_q\;\nu)\;Z_{q, 0}\;Z_{q, 1}$!
   * On every `.ringUnary` query (`deg1 ∈ {1..7} ≠ 8`), `.ringHalf` query (`row = 0 ≠ 1`), `.bgsOwnerRoot` query (`tag = 0 ≠ 231`), `.bgsMerkle` query (`tag = 0 ≠ 231`), and `('offer', 0)` query (`tag = 4 ≠ 231`), $\Psi_{Z(p)}(Q) = Q$!

### 2.4 Theorem 2.4 (Physical-to-zero-base owner bisimulation and common-request determinism of `Uo₀.exitOne`)

Fix $p \in P$ ($n = 2^{d_p}$), `carry : Fin (newCT 0)`, row-2 triples $Z(p)$ in `[0x44000, 0x44000 + 256 n)`, any decoded message digits $(D_0, D_1) \in \{0, \dots, 7\}^2$, and any oracle $H : \mathrm{Query} \to \mathrm{Ans}$. Define $v_0 : L.\mathrm{leaf.J}\;p \to \mathrm{Ans}$ by
$$v_0(j) := H\!\Big(\Psi_{Z(p)}\big((L.\mathrm{leaf.block}\;p\;j).1\big)\Big).$$

1. **Physical-to-zero-base equivalence:** Consider any physical execution of `owner_tree` (`0x74c0 / 0x7c28 / 0x840c` $\to$ `0x7190 / 0x7248 / 0x7300`) on `im_log` under oracle $H$ starting from clean menu flags (`mem64[slot + 56] = 0` for all $70 n$ slots in `[0x80000, 0x80000 + 8192 n)`), `ROW2` holding $Z(p)$, `mem8[5120] = D_0`, `mem8[5121] = D_1`, `mem64[4320] = x11 = pos(p)`, `mem64[4328] = p_0.val`, `TARGET = carry.val`, `PAD = 0`, and intact `allCounts` & `.rodata`, and compare it with the isolated zero-base `Uo₀.exitOne (p, carry) ⟨p, v_0⟩` execution under $H_{v_0}$ (`ROW2 = 0`, `mem8[5120] = mem8[5121] = 0`). Then:
   * Both executions visit the **exact same sequence of `menu` calls, cache hits/misses, heap transitions, and `OwnerOffer` callbacks**;
   * Their emitted `ECALL` query lists `[Q_{\mathrm{phys}, 1}, …, Q_{\mathrm{phys}, M}]` and `[Q_{0, 1}, …, Q_{0, M}]` satisfy $Q_{\mathrm{phys}, r} = \Psi_{Z(p)}(Q_{0, r})$ and $H(Q_{\mathrm{phys}, r}) = H_{v_0}(Q_{0, r})$ for every $1 \le r \le M$;
   * Both reach caller return with the **exact same `x10 ∈ {0, 1}`** (so the physical call returns `x10 = 1` **iff** `Uo₀.exitOne (p, carry) ⟨p, v_0⟩` holds!), and when `x10 = 1` both select the **exact same `(x17, x18)` root pair, heap DAG, and certified `+0..+16` / `+48..+52` menu endpoints and links**.
2. **Common-request determinism of `Uo₀.exitOne`:** Any two zero-base executions of `owner_tree` at `(p, carry)` whose examined partial maps $r_1, r_2$ on $L.\mathrm{leaf.J}\;p$ agree on $\mathrm{dom}(r_1) \cap \mathrm{dom}(r_2)$ issue the exact same query list ($\mathrm{dom}(r_1) = \mathrm{dom}(r_2)$, $r_1 = r_2$) and return the same `x10 ∈ {0, 1}`.

*Proof:*
For (1), maintain at every boundary outside `chain` (`seek`, `menu` entry/side loop, `0x3c18`, `0x3c54`, `OwnerOffer`, and caller return) the bisimulation relation asserting:
* equal PCs, equal live control/heap registers, equal heap frames `[0x101040, 0x101040 + 64(2n - 1))`, equal occupied slot counts `END(k)` and byte-identical `[START(k), END(k))` arrays for all $2 \le k < 2n$, equal 512-byte root-child bucket tables `[0x163b40, 0x163d40)` and `[0x23b090, 0x23b290)` (on `SignLogCode2752`), equal `PAD` and remaining offer credit `mem32[0x100010]`; and
* at every 64-byte menu cache slot `slot(z, s)` ($0 \le z < n$, $0 \le s < 70$), equal readiness flag `mem64[slot + 56] ∈ {0, 131}`, and whenever `mem64[slot + 56] = 131`: byte-identical degree-`0` triple at `slot + 0..+23` and (on half slots $20 \le s < 70$) byte-identical quarter pointers at `slot + 48..+55` (and on quarter slots $0 \le s < 20$, equal nonce byte at `slot + 48..+51`), allowing `slot + 24..+47` to differ (`(spec … D_r …).2` vs `(spec … 0 …).2`).

At `owner_tree` entry, all $70 n$ flags `+56` are `0` (zeroed by `LogMenu.clear`, `0x6d8c..0x7164`), `_frames` + `init` (`0x3be8`) initialize identical frames and zeroed bucket tables, so the invariant holds.
* **Cold quarter `chain` call (`0 ≤ s < 20`):** `menu` loads `(Z_{q, 0}, Z_{q, 1})` on physical vs `(zero, zero)` on zero-base, and `x23 = 256 D_1` vs `0`. The first `ECALL` issues `Q_{\mathrm{phys}} = MenuChain.query hdr (pairTag base_q ν) Z_{q, 0} Z_{q, 1} = Ψ_{Z(p)}(Q_0)` where `Q_0 = MenuChain.query hdr (pairTag base_q ν) zero zero ∈ L.leaf.J p` (`Bank.included rfl`). By definition of $v_0$, $H_{v_0}(Q_0) = v_0(\langle Q_0, \_ \rangle) = H(\Psi_{Z(p)}(Q_0)) = H(Q_{\mathrm{phys}})$! Hence both runs unpack the **exact same** degree-`7` reply triple `x`, and by Lemma 2.1(1)–(3) with $\Psi_{Z(p)} = \mathrm{id}$ on `.ringUnary`, all 7 subsequent unary queries satisfy $Q_{\mathrm{phys}} = Q_0 = \Psi_{Z(p)}(Q_0)$, receive identical replies, store the **exact same** degree-`0` endpoint `ans.1` at `slot + 0..+16` and `131` at `slot + 56`, differing only in `slot + 24..+47`.
* **Cold half `chain` call (`20 ≤ s < 70`):** Both runs read the already-certified quarter degree-`0` endpoints `+0..+16` (identical by the cache invariant; `+24..+47` is unread by Lemma 2.2!). Since $\Psi_{Z(p)} = \mathrm{id}$ on `.ringHalf` and `.ringUnary`, Lemma 2.1 gives identical queries $Q_{\mathrm{phys}} = Q_0 = \Psi_{Z(p)}(Q_0)$, identical replies, and identical `slot + 0..+16`, `slot + 48..+55`, and `slot + 56 = 131`.
* **Cache hits (`mem64[slot + 56] ≠ 0`), `.bgsOwnerRoot`, `.bgsMerkle`, `0x3c18`, `0x3c54`, and `('offer', 0)`:** By Lemma 2.2, `+24..+47` is never read; `('offer', 0)` reads `mem64[4328] = p_0.val` and `mem64[4320] >>> 9 = pos(p) / 512` (identical on both sides, [SignOwnerOfferHash.lean](../../src/SignOwnerOfferHash.lean#L25-L31)); and $\Psi_{Z(p)} = \mathrm{id}$ on all `.bgsOwnerRoot`, `.bgsMerkle`, and `('offer', 0)` packets. Thus every transition preserves the bisimulation up to caller return!

Claim (2) follows by setting $Z(p) = 0$, $(D_0, D_1) = (0, 0)$ and combining the same cache-flag invariant (`+56 = 0` on entry $\implies$ cold slots are written before `+0..+16` or `+48..+52` are ever read) with the heap lockstep proof of Theorem 1.3. $\square$

---

## 3. Coupled RV64 prefix equivalence, `any_short_le` loss routing, and `issue` (`R2` & `R3`)

### 3.1 The 6-clause coupled state invariant $\mathcal{I}_{\mathrm{cap}}$ (`R2` Theorem 2.2 & `R3` §3)

Fix judge layer $\ell \in \{0, 1, 2, 3\}$ (`Owner` with $n = 2^{d_p} \in \{16, 32, 64\}$ at $\ell = 0$; `HT0`, `HT1`, `HT2` with $N_l \in \{512, 992, 512\}$ at $\ell = 1, 2, 3$), active row input (`(p, carry)` for $\ell = 0$; `(a, tri, carry)` for $\ell \in \{1, 2, 3\}$), and an oracle block $v : R.J\;a \to \mathrm{Ans}$ whose non-draw part $\mathrm{nd} := (\mathrm{sp.equiv}\;v).1$ satisfies **`¬ short nd`** as defined in [ReaderShortListsLog2752](ReaderShortListsLog2752.md) §2.2 (all tip, menu-degree, and old-width internal join lists `L_{\mathrm{ref}}(k)` of length $\mathrm{oldCap}(k)$ exist and satisfy `List.Nodup`; for $b \in \{0, 1\}$ and every $r < m_0(\ell)$, $\#\{x \in L_{\mathrm{ref}}(2 + b) \mid \mathrm{tag}(x) = r\} \le 256$; and `rootPairs := Match.disc agree_{m_0} L_{\mathrm{ref}}(2) L_{\mathrm{ref}}(3) (2 c_1)` has length $\ge u_0 := (\mathrm{data}\;\ell).\mathrm{offers}$).

Compare the old reference capacities $\mathrm{oldCap}(k)$ and the installed `SignLogCode2752` capacities $\mathrm{newCap}(k)$ ($c_1 := \mathrm{oldCap}_1(\ell) \le \mathrm{newCap}_1(\ell)$, $u_0 \le \mathrm{credit}(\ell)$):
* $\ell = 0$ (`Owner`): `(u_0, c_1, c_2, c_3) = (722181, 9667, 2319, 1183) ≤ (1150000, 12250, 2640, 1250) = (credit(0), newCap_1..3)`, deeper caps identical (`616`; `162, 274`; `162, 77, 211`); $m_0(0) = 128$.
* $\ell = 1$ (`HT0`): `(u_0, c_1, c_2) = (898520, 10611, 2430) ≤ (1100000, 11800, 2540) = (credit(1), newCap_1..2)`, deeper caps identical (`1214, 448, 293, 129, 74, 64, 8`); $m_0(1) = 124$.
* $\ell = 2$ (`HT1`): `(u_0, c_1, …) = (1090041, 9270, 2283, 1185, 627, 344, 140, 81, 81, 69, 9, 3)` identical; $m_0(2) = 78$.
* $\ell = 3$ (`HT2`): `(u_0, c_1, …) = (1328199, 10988, 2482, 1237, 458, 293, 135, 105, 64, 8)` identical; $m_0(3) = 90$.

**Definition 3.1 (Coupled RV64 invariant $\mathcal{I}_{\mathrm{cap}}(s, t)$ after $t < u_0$ emitted offers):**
At every `seek` entry, `resume` point (`word 18`), `scan` call (`0x3c18`), `append` call (`0x3c54`), `menu` entry/exit, and `offer` callback entry while $t < u_0$ root offers have been completed (none yet returning `x10 = 1` or `status = 4`):

1. **Control, first-pass mode, and twin-free flag:** `x2 = 0x18d0`, `x3 = CONTROL`, `x6 = ROOT`, `x7 = 0`, `x26 = 0`, `x27 = 131`, `PAD = mem64[0x18f8] < 14`, and remaining physical offer counter `mem32[CONTROL + 16] = credit(ℓ) - t ≥ u_0 - t > 0` (at callback entry before decrement; `credit(ℓ) - (t + 1)` upon resume).
2. **Sub-old-width occupancy and exact prefix contents:** For every non-root frame $2 \le k < 2 N$, the physical occupancy $n_k := (\mathrm{END}(k) - \mathrm{START}(k)) / 32$ satisfies
   $$0 \le n_k \le \mathrm{oldCap}(k) \le \mathrm{newCap}(k),$$
   and the $n_k$ committed 32-byte records at `START(k) + 32 i` ($0 \le i < n_k$) have 128-bit payload `(lo, hi)` equal to `L_{\mathrm{ref}}(k)[i]`, tag `+24` equal to `tag_k(L_{\mathrm{ref}}(k)[i])`, and valid child pointers `+16/+20`. Moreover, for every frame $k_m \ge 2$ on the active waiting stack `1 = k_0 → k_1 → … → k_d` from the root to the currently executing `seek` request, $n_{k_m} < \mathrm{oldCap}(k_m) \le \mathrm{newCap}(k_m)$, so `END(k_m) < LIMIT(k_m)` strictly!
3. **Internal suspension alignment ($2 \le k < N$):**
   * If $n_k = 0$ and $k$ is not on the active waiting stack, `STEP(k) = CUR(k) = 0` and $n_{2k} = n_{2k+1} = 0$.
   * At any internal frame $k \ge 2$ with `STEP(k) = 2j + b` ($b \in \{0, 1\}$):
     - when `CUR(k) = 0` (idle or waiting on supplying child $2k + b$), `(n_{2k}, n_{2k+1}) = (j + b, j)` (with $j < \mathrm{oldCap}(2k + b)$ whenever $n_k < \mathrm{oldCap}(k)$!) and `L_{\mathrm{ref}}(k).take n_k` equals the exact output of the first `2j + b` half-steps of `Match.disc` on `L_{\mathrm{ref}}(2k), L_{\mathrm{ref}}(2k+1)`;
     - when `CUR(k) ≠ 0` (suspended mid-half-step `2j + b`, $k \ge 2$), `(n_{2k}, n_{2k+1}) = (j + 1, j + b)` and `CUR(k) = START(peer) + 32 · idx_next` ($1 \le \mathrm{idx\_next} \le j + b$) points immediately after the last matched partner of half-step `2j + b`, so `[CUR(k), START(peer) + 32(j + b))` contains the exact remaining matches of half-step `2j + b`.
4. **Root-child residue bucket chains ($k = 2 + b \in \{2, 3\}$):** For every $0 \le r < 128$:
   * if $r \ge m_0(\ell)$, `mem32[LIMIT(k) + 4r] = 0`;
   * if $r < m_0(\ell)$, the `0`-terminated 32-bit pointer chain starting at head cell `LIMIT(k) + 4r` and stepping `ptr ↦ mem32[ptr + 28]` visits `[START(k) + 32 i_1, …, START(k) + 32 i_s]` for the **exact** increasing index list $\{0 \le i < n_k \mid \mathrm{tag}_1(L_{\mathrm{ref}}(k)[i]) = r\}$, of length
     $$s \;\le\; \#\big\{x \in L_{\mathrm{ref}}(k) \;\big|\; \mathrm{tag}_1(x) = r\big\} \;\le\; 256.$$
5. **Root `scan` (`0x3c18`) cursor & `disc` prefix alignment (`k = 1`):** Let `STEP(1) = 2j + b`. Because `rootPairs = Match.disc agree_{m_0} L_{\mathrm{ref}}(2) L_{\mathrm{ref}}(3) (2 c_1)` has length $\ge u_0 > t$, we have $2j + b < 2 c_1$ ($j < c_1$).
   * When `CUR(1) = 0`, `(n_2, n_3) = (j + b, j)` and the $t$ root pairs emitted so far equal the exact output of the first `2j + b` half-steps of `Match.disc`.
   * When `CUR(1) ≠ 0`, `(n_2, n_3) = (j + 1, j + b)` (peer $3 - b$ is **frozen** at length $j + b$ throughout the sweep!), `CUR(1) = q_{\mathrm{prev}} + 28` for the most recently emitted partner slot `q_prev = START(3 - b) + 32 i_{\mathrm{prev}}` ($i_{\mathrm{prev}} < j + b$), the $t$ pairs emitted so far equal the first `2j + b` half-steps plus the matches of half-step `2j + b` up through $i_{\mathrm{prev}}$, and the null-terminated chain starting at `mem32[CUR(1)]` visits the exact remaining matches $\{i_{\mathrm{prev}} < i_p < j + b \mid \mathrm{tag}_1(L_{\mathrm{ref}}(3 - b)[i_p]) = \mathrm{tag}_1(L_{\mathrm{ref}}(2 + b)[j])\}$ in increasing $i_p$ order.
6. **Owner menu cache ($\ell = 0$):** Every 64-byte slot `slot(z, s)` ($0 \le z < n$, $0 \le s < 70$) satisfies `mem64[slot + 56] ∈ {0, 131}`; when `131`, `slot + 0..+16` holds the exact static zero-base reference degree-`0` triple of `LocalRows` §2.1 (and on halves $20 \le s < 70$, `slot + 48..+55` holds the exact two quarter slot addresses).

### 3.2 Theorem 3.2 (Preservation of $\mathcal{I}_{\mathrm{cap}}$ and exact old-width prefix emission)

Under `¬ short nd`, $\mathcal{I}_{\mathrm{cap}}(s, 0)$ holds at initial `seek` entry, and while $t < u_0$ and no offer has yet returned `x10 = 1` or `status = 4`, the machine deterministically reaches the $(t + 1)$-st `offer` callback entry in finitely many steps with $\mathcal{I}_{\mathrm{cap}}(s', t)$ and root operand pair `(left, right) = rootPairs[t]` (`pairs nd h ⟨t, _⟩`), never taking `Full -> Miss`, never hitting a root-child twin or 257th-bucket `Miss` in `0x3c54`, and never setting `x26 = 1`.

*Proof:* At $t = 0$, `_frames` + `init` (`0x3be8`) sets all $n_k = 0$, `STEP = CUR = 0`, `x7 = x26 = 0`, `x27 = 131`, zeroed 128-word root-child head tables, and `credit(ℓ) ≥ u_0 > 0` (plus zeroed `+56` cache flags at $\ell = 0$), establishing $\mathcal{I}_{\mathrm{cap}}(\_, 0)$. Given $\mathcal{I}_{\mathrm{cap}}(s, t)$ at `seek` (`k = 1`) with $t < u_0$:
1. **Why no `Full -> Miss` occurs on any recursive demand:**
   If `CUR(1) = 0`, `STEP(1) = 2j + b < 2 c_1` ($j < c_1 = \mathrm{oldCap}(2 + b)$), so root demands entry $j < \mathrm{oldCap}(2 + b)$ from child $2 + b$. Inductively at any internal node $k \ge 2$ asked for entry $n_k < \mathrm{oldCap}(k)$, because `Match.disc` on `L_{\mathrm{ref}}(2k), L_{\mathrm{ref}}(2k+1)` (each of length $\mathrm{oldCap}(2k)$) produces $\ge \mathrm{oldCap}(k) > n_k$ matches (no join shortage in `¬ short nd`!), the $(n_k + 1)$-st match occurs at some half-step $2 j' + b' < 2 \cdot \mathrm{oldCap}(2k)$, so `STEP(k)` never reaches $2 \cdot \mathrm{oldCap}(2k)$ and every child demand satisfies $j' < \mathrm{oldCap}(2k) \le \mathrm{newCap}(2k)$, keeping `END < LIMIT` (`Full` is never taken!).
2. **Tip / `menu` production equals `L_{\mathrm{ref}}(k)[n_k]`:**
   * At an `HT` tip ($k \ge N_l$), nonce is `(END(k) - START(k))/32 = n_k < oldCap(k)`, reading `tri(lf(k))` and issuing the exact `.htLeafFirst` (and `.htLeafAgain` at $\ell \in \{2, 3\}$) query of `L_{\mathrm{ref}}(k)[n_k]`.
   * At an `Owner` tip ($k = 2^{d_p} + z$, request $n_k < c_{\mathrm{ow}} \in \{616, 274, 211\}$), Clause 6 guarantees every warm cache hit (`+56 = 131`) returns the exact static zero-base degree-`0` triple, while every cold quarter or half fill evaluates `MenuChain.spec` on the exact static inputs (`0` for quarters, certified quarter degree-`0` triples for halves) and sets `+56 ← 131` only after storing `+0..+16` (preserving all previously certified slots across arbitrary pauses/resumes), so the `.bgsOwnerRoot` call produces `L_{\mathrm{ref}}(k)[n_k]`.
3. **Deeper twin loop ($k \ge 4$) keeps `x26 = 0`:**
   At $k \ge 4$, `0x3c54` sees `PARENT(k) ≠ ROOT` (`x6`) and returns to `twin + 4`, comparing `L_{\mathrm{ref}}(k)[n_k]` against `L_{\mathrm{ref}}(k)[0 .. n_k - 1]`. Because `L_{\mathrm{ref}}(k)` (of length $\mathrm{oldCap}(k) > n_k$) satisfies `List.Nodup` in `¬ short nd`, all $n_k$ comparisons are unequal, leaving `+28 = 0` and **`x26 = 0`**, and advancing `END(k)` to `START(k) + 32(n_k + 1)`.
4. **Root-child indexed `append` (`0x3c54`, $k = 2 + b \in \{2, 3\}$) never overflows or twins:**
   Before committing entry $n_k < c_1$, Clause 4 gives that the existing chain at `LIMIT(k) + 4r` ($r = \mathrm{tag}_1(L_{\mathrm{ref}}(k)[n_k]) < m_0(\ell)$) holds $\{i < n_k \mid \mathrm{tag}_1(L_{\mathrm{ref}}(k)[i]) = r\}$ in increasing order. Since $\{i < n_k \mid \dots\} \cup \{n_k\} \subseteq \{i < c_1 \mid \mathrm{tag}_1(L_{\mathrm{ref}}(k)[i]) = r\}$ and the latter set has size $\le 256$ by `¬ E_ovf` (`¬ short nd`), the existing chain before insertion has length $s \le 255$! And since `L_{\mathrm{ref}}(k)` (length $c_1$) satisfies `List.Nodup`, none of the $s$ prior entries equals `L_{\mathrm{ref}}(k)[n_k]`. In `0x3c54` (`Uniform2754WorkerThreeLogCap2752.py:114–138`), `x17` starts at `256`, tests `beq x19, x0, store` *before* comparing/decrementing, so after $s \le 255$ unequal steps `x17 = 256 - s ≥ 1` (**never** taking `beq x17, x0, miss` and **never** taking the twin `miss` branch!), reaches the null tail cell `x19 = 0`, writes `x8 = START(k) + 32 n_k` (whose own `+28` word is `0`) into `[x18]`, increments `END(k)` by `32`, and restores Clause 4 for $n_k + 1$!
5. **Root `scan` (`0x3c18`, `k = 1`) emits `rootPairs[t]`:**
   With supplier $2 + b$ at length $j + 1$ and peer $3 - b$ frozen at length $j + b$, `0x3c18` loads either head `mem32[LIMIT(3 - b) + 4 r_{\mathrm{sup}}]` (when `CUR(1) = 0`) or `mem32[CUR(1)]` (when `CUR(1) = q_{\mathrm{prev}} + 28 ≠ 0`). If `0` (bucket exhausted for half-step `2j + b`), `0x3c18` jumps to `exhausted`, setting `CUR(1) ← 0` and `STEP(1) ← 2j + b + 1` (preserving Clause 5; because `|rootPairs| ≥ u_0 > t`, exhaustion can repeat at most $2 c_1 - 1 - (2j + b)$ times before finding the $(t + 1)$-st match!). On the first nonzero pointer `q = START(3 - b) + 32 i_p` ($i_p < j + b$), `0x3c18` writes `CUR(1) ← q + 28` and `x16 ← q + 32`, `partner + 48` recovers `q = x16 - 32` and orders `(x17, x18)` by parity $b$, arriving at `offer` with the exact $(t + 1)$-st pair `rootPairs[t]` and Clause 5 ready for any subsequent `Resume`! $\square$

### 3.3 Stopped-prefix bucket decoupling and Lean routing via `any_short_le` (`R2` Lemma 3.3 & `R3` §2)

1. **Why adaptive physical queries decouple without circular conditioning:**
   Let $T_{\mathrm{slot}}$ be the total number of prospective non-draw 256-bit oracle calls in the old-width tree (`105,160` `HT2`; `104,496` `HT1`; `95,406` `HT0`; `56,890`, `63,258`, `82,234` `Owner` $16, 32, 64$). Fix a deterministic topological schedule $0, 1, \dots, T_{\mathrm{slot}} - 1$ (children before parents; degrees `7 → 0`). In this schedule, each root child $2 + b$ ($b \in \{0, 1\}$) is an internal Merkle join (`.htMerkle` or `.bgsMerkle`) owning a **deterministic, non-random injection** $\mathrm{slot}_b : \mathrm{Fin}\;c_1 \hookrightarrow \mathrm{Fin}\;T_{\mathrm{slot}}$.
   Along any non-draw assignment, run the schedule step-by-step and stop at the **first** failure (a `Nodup` duplicate, an internal join shortage, a root-child 257th bucket entry, or root shortage `< u_0`). Prior to that first stop:
   * every already-built deeper list passed `Nodup` and met its `oldCap`, so every scheduled query $q_r \in \mathrm{sp.N}$ has a fresh `(header, nonce)` or fresh `(header, ordered operand pair)` distinct from $\{q_0, \dots, q_{r-1}\}$;
   * by the stopped-prefix bijection (`SignLogCapNondraw2752.TreeModel` / [ReaderShortListsLog2752](ReaderShortListsLog2752.md) Lemma 3.1), pushing the uniform law on `sp.N → Ans` (which is independent of `Fin (2^256) → Ans` under `sp.equiv`) to the uniform i.i.d. space $\Omega = (\mathrm{Fin}\;T_{\mathrm{slot}} \to \mathrm{Ans})$ maps root child $2 + b$'s $k$-th reply before the first stop to $\omega(\mathrm{slot}_b(k))$.

   Now bound `short_slot(ω)` on the **unconditioned** uniform product space $\Omega$ by the union $E_{\mathrm{join}}(\omega) \cup E_{\mathrm{rem}}(\omega) \cup E_{\mathrm{rep}}(\omega) \cup E_{\mathrm{ovf}}(\omega)$, where
   $$E_{\mathrm{ovf}}(\omega) :\iff \exists b \in \{0, 1\},\; \exists r < m_0(\ell),\quad X_{b, r}(\omega) := \sum_{k=0}^{c_1 - 1} \mathbf{1}\big[(\omega(\mathrm{slot}_b(k)).\mathrm{toNat} \bmod 2^{120}) \bmod m_0(\ell) = r\big] \ge 257.$$
   Because $\mathrm{slot}_b$ is a fixed injection on the unconditioned product space $\Omega$, refreshing $\mathrm{slot}_b(m)$ via `Function.update ω (slot_b m) v` ([ReaderShortListsLog2752](ReaderShortListsLog2752.md) Lemma 3.3) gives $\mathbb{E}_\omega[2^{X_{b, r}}] \le (1 + m_0^{-1} + 2^{-120})^{c_1}$, hence by Markov at $2^{257}$ (or by the exact geometric-binomial integer inequality $2^v \cdot 2 m_0 \binom{c_1}{257} (m_0 - 1)^{c_1 - 257} A < m_0^{c_1}(A - c_1 + 257)$ with $A = 258(m_0 - 1)$ plus $2 c_1 m_0 / 2^{120} < 2^{-98}$ incomplete-interval redraw of [ReaderIssueBuckets2752](ReaderIssueBuckets2752.md) §2):
   * $\ell = 0$ ($c_1 = 9667, m_0 = 128$): $\mathrm{pr}(E_{\mathrm{ovf}}) \le \delta_{\mathrm{old}}(0) < 2^{-111}$ (exact binomial $< 2^{-191}$, since $128 \mid 2^{120}$ has zero redraw discrepancy!);
   * $\ell = 1$ ($c_1 = 10611, m_0 = 124$): $\mathrm{pr}(E_{\mathrm{ovf}}) \le \delta_{\mathrm{old}}(1) < 2^{-112}$ (exact binomial $+ 2 c_1 m_0 / 2^{120} < 2^{-159} + 2^{-98}$);
   * $\ell = 2$ ($c_1 = 9270, m_0 = 78$): $\mathrm{pr}(E_{\mathrm{ovf}}) \le \delta_{\mathrm{old}}(2) < 2^{-79}$ (exact binomial $+ \text{redraw} < 2^{-85} + 2^{-98}$);
   * $\ell = 3$ ($c_1 = 10988, m_0 = 90$): $\mathrm{pr}(E_{\mathrm{ovf}}) \le \delta_{\mathrm{old}}(3) < 2^{-74}$ (exact binomial $+ \text{redraw} < 2^{-79} + 2^{-98}$).

2. **Lean routing for $\ell \in \{1, 2, 3\}$ (`any_short_le` vs `Cover.remainder_le`):**
   In [Uniform2752JoinTails.lean](../../src/Uniform2752JoinTails.lean#L139-L147), the existing structure `JoinTails.Cover` hardcodes `remainder_le : pr remainder ≤ 1 / 2 ^ 87` and `other_le : pr other ≤ 1 / 2 ^ 86`. At $\ell = 2$ (`HT1`, $e_1 = 46$) and $\ell = 3$ (`HT2`, $e_2 = 52$), $\mathrm{pr}(E_{\mathrm{ovf}}) \approx 2^{-85}, 2^{-79}$ exceeds $2^{-86}$, so `E_ovf` **must not** be routed through `Cover.remainder` or `Cover.other`. Instead, invoke **`Uniform2752.JoinTails.any_short_le`** ([Uniform2752JoinTails.lean](../../src/Uniform2752JoinTails.lean#L129-L136)) directly:
   $$\mathrm{pr}(E_{\mathrm{join}}) \;\le\; \frac{255 \cdot 1023}{2^{e_i + 10}} \;=\; \frac{260{,}865}{2^{e_i + 10}} \;=\; \frac{1}{2^{e_i - 8}} - \frac{1279}{2^{e_i + 10}} \qquad (e_i \in \{41, 46, 52\}).$$
   Even at $e_2 = 52$, the spare priced budget is $\frac{1279}{2^{62}} > 2^{-52}$, which absorbs $\mathrm{pr}(E_{\mathrm{rem}}) + \mathrm{pr}(E_{\mathrm{ovf}}) < 2^{-87} + 2^{-74} < 2^{-73} \ll 2^{-52}$ with $> 20$ bits to spare! Combining with $\mathrm{pr}(E_{\mathrm{rep}}) \le P_{\mathrm{rep}} / 2^{119} < 2^{-91} \le 2^{-86}$ (and for $\ell = 0$, $\frac{39 \cdot 1023}{2^{46}} + 2^{-91} + 2^{-111} < \frac{39}{2^{36}} + \frac{1}{2^{80}}$) yields $\mathrm{pr}(\mathrm{short}) \le \mathrm{Rates.loss}\;\ell$ for all $\ell \in \{0, 1, 2, 3\}$ with **zero change** to `Rates.loss` and **`0 µG`** extra fee.

### 3.4 Theorem 3.3 (Closure of `UpperFacts.issue` and `OwnerFacts.issue`)

Fix $\ell \in \{0, 1, 2, 3\}$, `carry : Fin (newCT ℓ)`, and $v : R.J\;a \to \mathrm{Ans}$ satisfying `h : ¬ short (sp.equiv v).1` and
$$\mathrm{hexh} :\; \mathrm{exhausted}\;(\mathrm{unitPolicy}\;\ell\;\mathrm{carry}).\mathrm{step}\;(\mathrm{data}\;\ell).\mathrm{offers}\;14\;()\;\big(\mathrm{fun}\;t \Rightarrow \mathrm{BitVec.ofFin}\;((\mathrm{sp.equiv}\;v).2\;(\mathrm{pairs}\;\_\;h\;t))\big) = \mathrm{false}.$$
Write $u_0 := (\mathrm{data}\;\ell).\mathrm{offers}$ and $d_t := \mathrm{BitVec.ofFin}\;((\mathrm{sp.equiv}\;v).2\;(\mathrm{pairs}\;\_\;h\;t))$ for $t : \mathrm{Fin}\;u_0$.

1. **Existence of a first accepting offer $t^* < u_0$ prior to refusal 14:**
   In `unitPolicy ℓ carry` ([Uniform2752Judge.lean](../../src/Uniform2752Judge.lean#L126-L153)), one step on draw $d_t$ tests `judge := judgeAll ℓ carry.val`:
   * if `judge.ok d_t = true` (cutoff + carry match + `Screened`), `exhausted` terminates immediately with **`false`**;
   * if `judge.bad d_t = true` (cutoff + carry match + `¬ Screened`), remaining refusals decrement `r ↦ r - 1` (terminating with **`true`** if `r - 1 = 0`, i.e. on the 14th bad draw) and remaining offers decrement;
   * otherwise (`¬ cutoff ∨ carry mismatch`), `r` is unchanged and remaining offers decrement (terminating with **`true`** when remaining offers reach `0`).
   Because `hexh` evaluates to `false`, the sequence $d_0, \dots, d_{u_0 - 1}$ cannot exhaust all $u_0$ offers without `judge.ok`, nor reach a 14th `judge.bad` draw before the first `judge.ok`. Hence there is a **unique least** $t^* < u_0$ such that:
   * for all $s < t^*$, `judge.ok d_s = false`;
   * $r_{\mathrm{bad}}(t^*) := \#\{s < t^* \mid \mathrm{judge.bad}\;d_s = \mathrm{true}\} \le 13 < 14$; and
   * `judge.ok d_{t^*} = true`.

2. **Physical RV64 callback execution to `x10 = 1` at offer $t^*$:**
   Consider the RV64 search execution on block $v$ (starting at `cap_l` with active input `(a, tri, carry)` for $\ell = l + 1 \in \{1, 2, 3\}$, or isolated zero-base `owner_tree` at `(p, carry)` on $H_v$ for $\ell = 0$). By induction on $0 \le s \le t^*$ using Theorem 3.2:
   * At each offer $s < t^*$, the machine arrives at `('offer', ℓ)` with $\mathcal{I}_{\mathrm{cap}}(\_, s)$, `PAD = r_{\mathrm{bad}}(s) ≤ 13`, `x7 = 0`, `x26 = 0`, `rem_phys = credit(ℓ) - s ≥ u_0 - s > 0`, and root operand pair `rootPairs[s] = pairs _ h ⟨s, _⟩`, so `UpperOffer.query` / `OwnerOffer.query` equals `drawEmb ℓ a (pairs _ h ⟨s, _⟩)` and receives reply $d_s$.
   * By `judgeAll_ok_iff` and `judgeAll_bad_iff` ([Uniform2752Judge.lean](../../src/Uniform2752Judge.lean#L126-L153)) and agreement of the RV64 cutoff/carry/unranking/screening block with `judgeAll ℓ carry.val` (`SignLogOwnerLocal2752`, `UpperInputs §§4–5`):
     - if `judge.bad d_s = false` (gate miss), the callback returns `x10 = 0` without incrementing `PAD` (`PAD` stays `r_{\mathrm{bad}}(s)`), debits `rem_phys` to `credit(ℓ) - (s + 1) ≥ u_0 - (s + 1) > 0` (since $s < t^* < u_0$), and resumes `seek` with $\mathcal{I}_{\mathrm{cap}}(\_, s + 1)$;
     - if `judge.bad d_s = true` (screen refusal), `PAD` increments from `r_{\mathrm{bad}}(s) ≤ 12` (since $r_{\mathrm{bad}}(t^*) \le 13$ and $s < t^*$ satisfies `judge.bad d_s = true`!) to `r_{\mathrm{bad}}(s + 1) ≤ 13 < 14`, so the `PAD == 14` branch (`status = 4`) is **not** taken; the callback returns `x10 = 0`, sees `rem_phys > 0`, and resumes `seek` with $\mathcal{I}_{\mathrm{cap}}(\_, s + 1)$.
   * At offer $s = t^* < u_0$: the machine arrives at `('offer', ℓ)` with `PAD = r_{\mathrm{bad}}(t^*) ≤ 13`, `x7 = 0`, `x26 = 0`, `rem_phys = credit(ℓ) - t^* ≥ 1`, issues `drawEmb ℓ a (pairs _ h ⟨t^*, _⟩)`, receives $d_{t^*}$ with `judge.ok d_{t^*} = true`, passes gate and screen (`x10 = 1` from callback), tests `x7 = 0` and `x26 = 0` (`selected`, **not** `Veto`!), and returns **`x10 = 1`** to the saved caller link!

3. **Conclusion for `UpperFacts.issue` ($\ell \in \{1, 2, 3\}$) and `OwnerFacts.issue` ($\ell = 0$):**
   * *`UpperFacts.issue`:* Let `carry := match U.e a x with | some (_, _, c) => c | none => ⟨0, by decide⟩`. If `U.e a x = none`, `(none, v) ∉ U.zeros a` holds immediately because every element of $\mathcal{Z}_l(a)$ has first component `some _` ([ReaderRowsLog2752](ReaderRowsLog2752.md) §5.1). If `U.e a x = some (a', tri, c)` (where $a' = a$ and $c = \mathrm{carry}$ by definition of `Ut₀, Us₀, Ub₀`), suppose for contradiction that `(some (a, tri, carry), v) ∈ U.zeros a`. By Definition 3.2 of [ReaderRowsLog2752](ReaderRowsLog2752.md), there is a completed physical call of `tree l` on `im_log` with active input `(a, tri, carry)` and oracle $H|_{J_l(a)} = v$ that returned `x10 = 0`. Both that return-`0` execution and the return-`1` execution of step 2 have active input `(a, tri, carry)` and read replies from the **same** block $v$, so their examined partial maps agree on their intersection — contradicting Theorem 1.3 (`0 = 1`)! Hence `(U.e a x, v) ∉ U.zeros a`.
   * *`OwnerFacts.issue`:* Take `carry := (Uo₀.t p x).2`, so `Uo₀.t p x = (p, carry)`. By `(L.leaf.place p).fresh`, `Uo₀.nb p ((L.leaf.place p).install x v) = ⟨p, v⟩`. Step 2 directly constructs the finite zero-base execution on $H_v$ reaching first caller return `0x7190 / 0x7248 / 0x7300` with `x10 = 1`, proving `Uo₀.exitOne (Uo₀.t p x) (Uo₀.nb p ((L.leaf.place p).install x v))`. $\square$

---

## 4. Capped-log `A5`, `S11`, and `F` interface closure verification

We verify that no mathematical gap remains across the four capped-log producer obligations of [OpenMath2752](OpenMath2752.md) §3.4 and [CapCoverAudit2752](CapCoverAudit2752.md):

1. **`CapStageModel` glue equivalence (`CapCoverAudit2752` §1):**
   At `visit := SignerLog.Scan.TargetStages.visit sk m = (S sk m).compose` (`rfl`), `CapStageModel SignerLog.sub visit (S sk m) sk m` (`SignLogCapTail2752`) requires four fields `(loaded, compose, guarded, replay)`:
   * `loaded := tailLoaded sk m`, `compose := rfl`, and `replay := TargetStages.replay sk m` (`SignLogTargetReplay2752`, since `LogCapTail.C = LogRows.C` and `LogCapTail.R = LogRows.R` are judgmentally equal definitions on `Query`);
   * `guarded`: `TargetStages.guarded` proves `LogPrefix.Guarded guardAt (S sk m)`, where each stage `k ∈ {3, 2, 1, 0}` is wrapped in `restrict (permitted (addr k p))` (`permitted u q ↔ q.1 ≠ 0 ∨ (unpackWord q.2 0 ≠ 3 ∧ (row2752 q = none ∨ row2752 q = some u))`). Because `LogPrefix.Guarded` and `LogCapTail.Guarded` have identical 4-field propositions over definitionally identical `guardAt` and `addr`, copying the four fields transfers `Guarded` with zero machine obligation.

2. **Startup-vs-retry stage read-domain completeness (`AtRequest` / `Reached` / `ComparedVisit`, `A5`):**
   On a paid visit at `w` (`w.pc = treePC .ht2 = 0x1c78`) after arbitrary scan skips and $j < 15$ earlier failed paid visits, compare every address read along `HT2 → reveal(.ht2) → HT1 → reveal(.ht1) → HT0 → reveal(.ht0) → RingRows → LogMenu.clear → owner_tree → opening → Pack.strip` against the model stage runs launched from startup state `v`:
   * *Secret seed & message:* `[16, 32)` (128-bit `sk` seed read by `leaves` and `RingRows`) and `[48, 80)` (256-bit `m`) lie in immutable low RAM `< 0x1000` preserved by `Carry`.
   * *Decoded coordinates, digits, profile, tokens, and root quotients:* `decode` (`t → u_{\mathrm{dec}}`, `310` steps before `HT3.walk`) freshly overwrites `4320` (`packPos p`), `4328..4352` (`digit p 0..3`), `4360..4376` (`profile`, `height p`), `5120..5165` (`D_0..D_{45}`), and `5184..5544` (route bytes), while `Carry` (augmented with the `4` `RootQuotientWord`s `5008, 5016, 5024, 5032` and `< 2^{62} · 190214365` top-token bounds of [SignLogAtRequest2752](SignLogAtRequest2752.md) §1.2) preserves `4992..5032` from `v`, so `HT3.walk` writes identical `F0, F139` and incoming `HT2` target `mem64[0x18f0] = readTarget w`.
   * *Hot DP count banks `[0x10000, 0x40000)` (`HasCounts`) and `.rodata` `[0xff6000, 0x1000000)`:* `HasCounts w` holds at `w`, and along every stage (`HT2`, `reveal`, `HT1`, `reveal`, `HT0`, `reveal`, `RingRows`, `LogMenu.clear`, `owner_tree`, `owner_cut`, and `Row.failure` retry handlers), every memory store lies in `[0x1000, 0x6210) ∪ [0x42000, 0x60000) ∪ [0x70000, 0x1000000)` — **disjoint from `[0x10000, 0x40000)`** — establishing both stage read agreement and `HasCounts (runPrefix h w f).1` across all four failure stages `f ∈ {.third, .second, .first, .owner}` ([SignLogAtRequest2752](SignLogAtRequest2752.md) §6.1).
   * *Heap, list, bucket-head, and menu-cache isolation:* Theorems 1.1–1.2 and Lemma 2.2 prove that `HT2`, `HT1`, `HT0`, and `owner_tree` (preceded by `LogMenu.clear` zeroing all `+56` flags in `[0x80000, 0x100000)` and `init` at `0x3be8` zeroing all 512-byte bucket head tables) never read dirty heap/list memory above `END`, stale bucket links, or earlier chain marks `[0x800000, 0xfcf000)`.
   * *`PackValue` 180-triple field buffer `[0x70000, 0x710e0)` (stride `24`, `PackValue.addr i = 0x70000 + 24 i`):* unread until `Pack.strip` (`0x621c`, after `owner_tree` returns `x10 = 1` and `opening` completes). On a winning visit, every active field `0..179` has its active low limbs freshly overwritten by `SaltWords` (`0`), `RingRows` (`1, 4..47`), `opening` (`2, 3, 138`), `HT3.Output` (`48..68, 137, 139, 143`), `After2/After1/After0` `Stage` reveals (`69..133, 134..136, 140..142`), and `path` (`144..179`, descending `0x710e0 → 0x70d80`), while the `52` `PadWord`s (including `0x70010 = 0`, single-limb/two-limb unused `+8/+16` words, and profile-shortened path slots among `144..179`, never touched by any writer after boot zeroing!) remain `0` by `ZeroPads` ([SignLogAtRequest2752](SignLogAtRequest2752.md) §§1.2, 5.1).
   * *Single-visit step budget:* `721,000,000 + (567 + 698,000,000) + (346 + 674,000,000) + (359 + 700,000,000) + 45 = 2,793,001,317 ≤ 2,794,000,000` (`998,683` steps slack), and with `5,833 + 5` launch/tail steps `2,794,005,838 ≤ 2,839,000,000`.

3. **`VisitsCap` 15-payment moving-limit guard, cycle ceiling, and completeness tail (`S11`, `A5`):**
   * *Moving-limit guard:* With $F = 2^{25} = 33{,}554{,}432$, $S = 15$, and $L(j) = F - j \cdot 2^{21}$ ($0 \le j \le 15$), both skip/blocked-pick continuation (`0x1364 / 0x1220`) and post-failure retry (`0x1450`, `Cap.retry_steps` testing `i + 1 < L(j + 1)` and `j + 1 < 15`) enforce `Active i j ↔ j < 15 ∧ i < 2^{25} - j · 2^{21}`. Because $j < 15 \implies j \le 14$, the physical branch/owner failure log at `0x58200` stores at most `15 < 26` entries (never overflowing the 26-entry allocation).
   * *Cycle bounds:* Along `issue_fuel`, `4,416,150,000 + 471 · 2^{25} + 2,839,000,000 · 15 = 62,805,287,472 < 2^{36} = 68,719,476,736` (`5,914,189,264` cycles spare, `reserve_room`); universally across *all* tapes (including reject exits), $\max_{0 \le k \le 15} \big(4.5 \cdot 10^9 + 600(2^{25} - \max(k - 1, 0) \cdot 2^{21}) + 4 \cdot 10^9 k + 10^6\big) = 67{,}017{,}582{,}400 < 2^{36}$ (attained at $k = 15$, leaving **`1,701,894,336` spare cycles**).
   * *Completeness failure tail:* Adding the root-child bucket overflow rates $\delta_{\mathrm{new}}(\ell)$ to the stage failure rates keeps total scan-retry rate $\mathrm{ACC} \cdot \sum_{\ell=0}^3 r_\ell \le v := 98{,}704 \cdot 10^{-18}$ against acceptance floor $a := 123{,}456 \cdot 10^{-10} \le \mathrm{ACC} - 14 \cdot \mathrm{LAST}$, giving total capped failure probability
     $$(v / a)^{15} + \sum_{j=0}^{14} \binom{\min(2^{25}, L(j) + 2^{21})}{j} v^j (1 - a)^{L(j) - j} \;<\; 41{,}152 \cdot 10^{-6} \cdot 2^{-395} \;\ll\; 2^{-395}.$$

4. **`F` first-fill request floor ([SignLogFirstFill2752](SignLogFirstFill2752.md)):**
   Every `.success` execution of `SignLogCode2752` (`eb9d8170…`) (and of `SignLogImage2752` `955d7e95…`) must pass startup `HT3` leaf construction (`34 · 13 + 5 = 447` PRF calls `+ 412 · (41 + 21 · 42) = 380,276` chain calls `= 380,723` requests, since column `0` of `HT3` has width `42` = `41` steps and columns `1..21` have width `43` = `42` steps) and, on its final winning paid visit, complete all three lower leaf builders (`HT2`: `42 · 13 + 9 + 512 · 21 · 53 = 43 + 512(1 + 21 · 53) = 570,411`; `HT1`: `82 · 13 + 9 + 992 · 22 · 42 = 83 + 992(1 + 22 · 42) = 917,683`; `HT0`: `570,411`) followed by the 44-row fixed ring (`780,143` at $h = 4$; `793,974` at $h = 5$; `807,293` at $h = 6$), issuing at least
   $$380{,}723 + 570{,}411 + 917{,}683 + 570{,}411 + 780{,}143 \;=\; 3{,}219{,}371 \;\ge\; 3{,}217{,}187$$
   one-block `ECALL` hash requests (`+2,184` requests spare), preserving the `3,115,008` reader suffix-padding constant with `0 µG` extra fee.
