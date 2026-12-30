# Capped-Log Row Determinism, Owner Rebasing, Prefix Equivalence, and Interface Closure at 2,752 (`R1`–`R3`, `A5`, `S11`, `F`)

## Scope and target obligations

This is a mathematical argument for Item 3 of [OpenMath2752](OpenMath2752.md).
Fix the 8,006-word program obtained by the 80 replacements of
[Uniform2754WorkerThreeLogCap2752](Uniform2754WorkerThreeLogCap2752.md) §2.
Its instruction SHA-256 is `eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3`.
Write `im_log` for that image with the original payload and `sub_cap` for the
submission with this signer and the same keygen, verifier and sizes.
The test fixture can be assembled from the pre-patch image `955d7e95…`.
Every comparison below fixes the same capped program on both sides.

* §1 gives the caller contract, initialized read domain and paired transitions for upper tree determinism.
* §2 couples physical and zero-base owner calls at chain boundaries.
* §3 relates each recursive demand to an old-width prefix, then accounts for the stopped prefix and issuance.
* §4 identifies the capped stage and cover interfaces, step fuel, cycles and first-fill floor.

[ReaderCappedRowsProof2752.py](scripts/ReaderCappedRowsProof2752.py)
checks concrete executions and arithmetic. The inductions below address arbitrary valid inputs.

---

## 1. RV64 memory-read isolation and common-request determinism (`R1` Lemma 3.3)

### 1.1 Exact PC windows and memory map of `tree l` ($l \in \{3, 2, 1, 0\}$)

On `im_log`, each HT tree routine `tree l` (`generators/ht3_image_2752.py:905–930`) saves `x1` at `mem64[0xb2000]`, saves `x11 = tnum_l(a)` at `mem64[0xb2008]`, calls `leaves`, and returns to its search setup PC (`cap_l`), which writes offer credit `mem32[0xb2010]`, initializes hash port registers `(x5, x10, x11, x12) = (0, 0x2000, 64, 0x2040)` with `mem64[0x2008] = tnum_l(a)`, builds all $2 N_l - 1$ heap descriptors (`_frames`, plus `init` at `0x3be8` on `SignLogCode2752` for $l \in \{2, 1, 0\}$), and enters `seek_l`:

| Layer $l$ | Judge $\ell$ | $N_l$ | `cap_l` (post-`leaves`) | `seek_l` | `partner_l` (`0x3c18` at `-4`) | `twin_l` (`0x3c54` at `-4`) | `Full_l` | `Miss_l` | `offer_ℓ` | `L_2, L_3` (root-child `LIMIT`) | Heap end |
| :---: | :---: | ---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3` (`HT3`) | — | `412` | `0x581c` | `0x5a3c` | `0x5ad8` | `0x5c74` | `0x5cb8` | `0x5df8` | inline | `0xf81e0`, `0x176618` | `0x4d7288` |
| `2` (`HT2`) | `3` | `512` | `0x4d2c` | `0x4f2c` | `0x4fc8` | `0x51a4` | `0x51e8` | `0x5414` | `0x316c` | `0x115d80`, `0x1d6fe0` | `0x7b0840` |
| `1` (`HT1`) | `2` | `992` | `0x4200` | `0x4428` | `0x44c4` | `0x46a0` | `0x46e4` | `0x4910` | `0x2c10` | `0x1086c0`, `0x1ab5f0` | `0x7b8880` |
| `0` (`HT0`) | `1` | `512` | `0x375c` | `0x3954` | `0x39f0` | `0x3b8c` | `0x3bd0` | `0x3dfc` | `0x2648` | `0x11c300`, `0x1eb9c0` | `0x77e980` |

The helper calls marked at offset −4 apply only to the three lower trees.
Each nonroot frame of capacity $c$ reserves $72c$ bytes. The first
$32c$ bytes hold first-pass records. The next $32c$ bytes provide
additional record space on HT3 and contain the indexed head arrays
on the two root children of each lower tree. The final $8c$ bytes
include a $4c$-byte pointer array. Thus the last allocation ends at
`LAST.LIMIT + 40c`, below `0x800000` on each layer.

### 1.2 Theorem 1.1 (Shift-quotient isolation and read/write memory partition)

Start after `leaves` at `cap_l` in a valid caller state. Require
`x2 = 0x18d0`, `x3 = 0xb2000`, an even saved link at `0xb2000` outside
the search interior, the correct tree number at `0xb2008`, initialized
leaf triples, readable installed data and the caller's register and
memory layout. For $l<3$ require the position and current digit for
the active tree, a legal target, zero initial PAD and valid DP count
banks. In particular, the accepted rank is below the count for its
sum and remaining length. At a split, the consecutive subcounts
partition that count. Subtracting only whole preceding subcounts
leaves a rank below the chosen subcount. Induction on remaining length
therefore keeps unranking inside the certified table and digit bounds.
Consider the window through first arrival at the saved link.

1. **External reads.** Instructions are fetched from the fixed text.
   For data loads whose bytes have no earlier write in this window,
   the following list gives the external inputs.

   * the leaf-triple array `tri` in `[0x80000, 0x80000 + 72 N_l)` ($29{,}664$, $36{,}864$, $71{,}424$, $36{,}864$ bytes for $l = 3, 2, 1, 0$);
   * control words `mem64[0xb2000]` (return link) and `mem64[0xb2008]` (`tnum_l(a)`);
   * for $l \in \{2, 1, 0\}$ ($\ell = l + 1 \in \{3, 2, 1\}$) only:
     - `mem64[4328 + 8ℓ]` (`Tree.offset`, [SignUpperOfferHash.lean](../../src/SignUpperOfferHash.lean#L33)) and the position word `mem64[4320]` (`SHIFT = [9, 19, 28, 37]`, `Tree.shift`, [SignUpperOfferHash.lean](../../src/SignUpperOfferHash.lean#L35-L36));
     - installed read-only tables in `[0xff6000, 0x1000000)`,
     - `TARGET = mem64[0x18f0]` (`x2 + 32`), initial `PAD = mem64[0x18f8]` (`x2 + 40`, `0` on entry), and the DP count banks `allCounts` in `[0x10000, 0x40000)`.
   * For $l = 3$ (`HT3`), `callback = None` (`generators/ht3_image_2752.py:864–866`), so **no** address in `[0x1000, 0x2000)` (`4320..5200`, `0x18d0..0x1980`), `[0x10000, 0x40000)`, or `.rodata` is ever read after `0x581c`.

2. **Position dependence.** At the HT0, HT1 and HT2 callbacks the
   respective load PCs are `0x265c`, `0x2c24` and `0x3180`. Word
   `0x81013303` loads the entire position into x6. The next instruction
   shifts it right by 19, 28 or 37 respectively. Only then does
   `0x00653423` store the quotient at `0x4008`. No branch, store or
   request can inspect the discarded bits between the load and shift.
   The other header coordinate is the current judge's digit. Lower
   digits are outside this post-leaves read domain. HT3 has no callback.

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

Use the following projection of live memory. Initialization extends
it only after each store. A pointer to a record is usable once its
fields are defined and the corresponding publication block has finished.

**Descriptors.** The stores in [`_frames`](../../generators/ht3_image_2752.py)
give, for a nonroot frame of capacity $c$,

$$
\begin{aligned}
\mathrm{END}&=\mathrm{START}, &\mathrm{LIMIT}&=\mathrm{START}+32c,\\
\mathrm{OUT}&=\mathrm{USED}=\mathrm{LIMIT}+32c, &
\mathrm{STOP}&=\mathrm{OUT}+4c,\\
\mathrm{START}_{\mathrm{next}}&=\mathrm{STOP}+4c .
\end{aligned}
$$

MOD, LEFT, PARENT, STEP, CUR, HEADER and the applicable tip pointer
are written before use. STEP and CUR start at zero. Offset 44
(`COMPLETE`) may contain arbitrary bytes until `finish_list` freezes
the current END there. No comparison of whole descriptors is required.

**First pass.** For frame $k\ge2$, `END = START + 32 n` with
$0\le n\le c$. A slot at END is tentative. The producer writes both
limbs at offsets 0 and 8, its tip metadata or two committed child
addresses at 16 and 20, the matching label at 24 and zero at 28.
HT1 and HT2 tips retain 55 high-limb bits in addition to the low
64 bits, before packing the extra residue. Their parent modulus is 1.
The other HT tips and internal joins retain 56 high-limb bits.
The matching label is this low 119- or 120-bit quantity reduced
modulo the **parent's** MOD. In particular both root children use
120 bits and the root modulus. The extra residue is outside these bits.

For a waiting parent $k$ with STEP $2j+b$, $b\in\{0,1\}$, the supply
from child $2k+b$ at index $j$ must have returned before an initial
scan. The child lengths then equal $(j+1,j+b)$, by the alternating
demand order. The peer has $j+b$ records. At every nonroot internal
parent, including 2 and 3, and at the HT3 root, the linear scan tests
its pointer against `START(peer) + 32 (j+b)` before loading a label.
A resumed scan starts just past the previous match. The ordinary twin
loop compares with earlier committed records strictly below the new
slot. Its flag stores use initialized fields.

For HT0, HT1 and HT2 the helper at `0x3be8` clears 128 four-byte
heads at each root-child LIMIT. These 512 bytes fit in the second
$32c$ bytes. The label bound is respectively 124, 78 or 90.
Each link is zero or a pointer to a previously published record.
At `0x3c54`, x18 addresses the link cell, x16 is its contents and
x19 is scratch. The null test is on x16. A nonzero link permits
reading the two limbs and the next link at offset 28. A duplicate or
exhausted comparison count goes to Miss. On success the terminal link
is written before END advances. Treat these two writes as one
publication transition, with no intervening traversal. The new record
already has a zero link. This proves the link property inductively and
justifies head and cursor dereferences by `0x3c18`.

**HT3 batch.** Descending heap index processes both children before
a parent. While finishing a prefix, each supplier index is tested
against its child's frozen length and the peer stop is clamped to
the peer's frozen length. The batch draw tests the sum of the two frozen lengths before
continuing to the supplier check. A tip writes its pointer array sequentially.
For an internal frame, `combine` takes child pointers only from their
filtered intervals `[OUT, USED)`. The reuse search `old_pair` stops
at COMPLETE. If no pair is reused, a new record can be appended
beyond COMPLETE. Each such record accounts for one pointer in the
current output, and the pointer count is bounded by $c$ through STOP.
Thus the frozen prefix and the new records together require at most
$2c$ slots, ending no later than OUT. Each pointer stored by `use`
names a committed record below the current END. The filter `lone`
can follow such pointers beyond the frozen prefix. It reads only
published pointers and compacts them with write cursor at or behind
read cursor. The root exits on selection or exhaustion. It needs no
output list.

**Scratch.** Packet assembly writes all input words before HASH.
The reply is installed before any reply load. Callback saves precede
restores, and digit scratch is populated along the unranking path
before screening. The shared fields reloaded at each new packet
remain initialized. These cases exclude dependence on stale bytes.

### 1.4 Theorem 1.3 (`R1` Lemma 3.3 — Common-request determinism and cylinder disjointness)

Fix $l \in \{3, 2, 1, 0\}$ and an active input (`tri ∈ Tri_3` for $l = 3$; `(a, tri, c) ∈ E_l^{\mathrm{act}}` for $l \in \{2, 1, 0\}$). Let Run 1 and Run 2 be any two completed executions of `[cap_l → link_{l,1}]` and `[cap_l → link_{l,2}]` on `im_log` whose valid entry states as in Theorem 1.1 carry that same active input (with `PAD = 0` and intact `allCounts` when $l < 3$) and whose examined partial oracle maps $r_1 : \mathrm{dom}(r_1) \to \mathrm{Ans}$ and $r_2 : \mathrm{dom}(r_2) \to \mathrm{Ans}$ ($\mathrm{dom}(r_i) \subseteq J_l(a)$, where $J_3(\_) := J_{\mathrm{HT3}}$) satisfy
$$\forall q \in \mathrm{dom}(r_1) \cap \mathrm{dom}(r_2), \qquad r_1(q) = r_2(q).$$
Then:
1. Run 1 and Run 2 execute the **exact same number $T$ of RISC-V steps** before reaching `link_{l,1}` and `link_{l,2}`, issue the **exact same ordered query list** `[q_1, …, q_M]` ($\mathrm{dom}(r_1) = \mathrm{dom}(r_2)$ and $r_1 = r_2$), and return the **exact same exit code** `x10 ∈ {0, 1}`;
2. When `x10 = 1`, Run 1 and Run 2 finish with **identical root-pair pointers** `(x17, x18)`, **identical occupied slot counts** `END(k)`, and **byte-identical committed record arrays** `[START(k), END(k))` for all $2 \le k < 2 N_l$, whence walking child links `+16/+20` from `(x17, x18)` down to tips (`path(a, l)`) produces **$\mathrm{opp}_1 = \mathrm{opp}_2$**.

**Proof.** Compare runs at matching boundaries. At entry the same
active input fixes the leaf triples and tree number. For a lower
tree it fixes the current digit, shifted position, target and
initialized count banks. PAD starts at zero. Each run has its own
saved return link. Compare the PC and live registers, these input
projections, PAD, the initialized descriptor and list projection of
Lemma 1.2, and all live portions of partially formed records, packets,
replies, scratch and callback saves. Include the initialized heads
on indexed trees and published pointer ranges during HT3 batch.

* For ordinary instructions the fixed text and equal live operands
  give equal destinations, results and branch decisions. Theorem 1.1 and Lemma 1.2
  justify every data load apart from the two special transitions
  below. Track each write at its actual width, including a four-byte
  update beside a live half of a doubleword.
* Compare the position load and shift as a two-instruction block.
  The intermediate x6 may differ. At block exit the shifted quotients
  agree and x6 can be compared again.
* At HASH the complete 64-byte packets agree **before** any answer
  is used. Both runs therefore examine the same query, in the
  intersection of the two examined domains. Their answers agree,
  restoring the relation on the 32-byte reply. This argument does
  not assume equal domains in advance.
* Compare the final saved-link load and indirect return as a second
  two-instruction block. Allow distinct x1 values inside the block.
  The even links take the machines to their respective caller PCs,
  preserving the returned status, selected pointers and records.

Each transition consumes the same number of steps on each side.
Induction through the finite first run gives simultaneous arrival
and equal ordered traces, hence equal examined domains. On success,
following the identical child links at offsets 16 and 20 and reading
the opposite tip's two limbs gives the same opposite-value vector.

**Immediate corollaries ([ReaderRowsLog2752](ReaderRowsLog2752.md) §3 Corollaries 1–2):**
* *Cylinder disjointness:* If $(r_1, \mathrm{opp}_1), (r_2, \mathrm{opp}_2) \in \mathcal{S}_l(\dots)$ and $v \in [r_1] \cap [r_2]$, then $r_1|_{D_{12}} = v|_{D_{12}} = r_2|_{D_{12}}$ on $D_{12} := \mathrm{dom}(r_1) \cap \mathrm{dom}(r_2)$, so $(r_1, \mathrm{opp}_1) = (r_2, \mathrm{opp}_2)$. Thus `sel_l` is single-valued.
* *Disjointness from `zeros`:* If $(r, \mathrm{opp}) \in \mathcal{S}_l(a, \mathrm{tri}, c)$ and $v|_{\mathrm{dom}(r)} = r$, no return-`0` execution with active input `(a, tri, c)` and block $v$ can exist (its examined partial map $r_0 = v|_{\mathrm{dom}(r_0)}$ agrees with $r$ on $\mathrm{dom}(r_0) \cap \mathrm{dom}(r)$, contradicting `0 ≠ 1`), so $(\mathrm{some}\;(a, \mathrm{tri}, c), v) \notin \mathcal{Z}_l(a)$. $\square$

---

## 2. Physical-to-zero-base owner bisimulation and `MenuChain.walk` `d`-independence (`R1` §4.4)

On a physical paid visit to place $p \in P$ ($d_p \in \{4, 5, 6\}$, $n = 2^{d_p} \in \{16, 32, 64\}$), `menu` (`0x6da8..0x7028`, `generators/sign_image_2752.py:777–868`) reads **two** visit-dependent regions that differ from the isolated zero-base `Uo₀.exitOne (p, carry) ⟨p, v_0⟩` state of [ReaderRowsLog2752](ReaderRowsLog2752.md) §4.4:
1. the row-2 endpoint buffer `ROW2 = [0x44000, 0x44000 + 256 n)` (`8 n` 32-byte records holding 129-bit triples $Z(p) = (Z_{q, 0}, Z_{q, 1})_{0 \le q < 4n}$, versus all zeros in `Uo₀.exitOne`);
2. the message digest's decoded row-0 and row-1 ring digits `D_0 = mem8[5120] ∈ {0, …, 7}` (`lbu x23, (5120 - STATE)(x2)` at half-chain setup, `sign_image_2752.py:842`) and `D_1 = mem8[5121] ∈ {0, …, 7}` (`lbu x23, (5121 - STATE)(x2)` at quarter-chain setup, `sign_image_2752.py:828`), versus `D_0 = D_1 = 0` in `Uo₀.exitOne`.

We prove that (2) affects the location in the trace of the stores to write-only mark slots `+24..+47` and the values stored there, while (1) is **exact query conjugation** by the rebasing involution $\Psi_{Z(p)}$.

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

3. For legal degrees 0 through 7, `chain` executes 243 instructions
   and issues the same eight requests in order, one pair and seven
   unary requests. It stores the same degree-zero endpoint at offsets
   0, 8 and 16 and writes 131 at offset 56. The selected triple at
   offsets 24, 32 and 40 may differ.

**Proof.** At fuel zero the endpoint is x and the trace is empty.
At successor fuel the next input y and first request are independent
of d. Apply induction to the smaller fuel and y. The conditional on
d selects only the second projection after recursion.

For the concrete run use [`MenuChain.run`](../../src/MenuChainRun2752.lean)
and `MenuChain.Done`. At `0x713c`, inequality of x28 and x29 skips
three mark stores. Exactly one of the eight iterations matches each
legal degree. The stores can move between iterations, with the same
total instruction count. They leave the request data and next
endpoint unchanged. The endpoint stores at `0x7150` through `0x7158`
and flag store at `0x715c` precede the return at `0x7160`.
Compare a cold chain from entry to return, allowing different
intermediate PCs.

### 2.2 Lemma 2.2 (Write-only isolation of `slot + 24..+47` throughout `owner_tree`)

For width $n = 2^{d_p} \in \{16, 32, 64\}$, use the active portion of the menu cache `[0x80000, 0x80000 + 8192 n)` consisting of $70 n$ disjoint 64-byte slots `slot(z, s) = 0x80000 + 8192 z + 64 s` ($0 \le z < n$, $0 \le s < 70$: quarters $0 \le s < 20$, halves $20 \le s < 70$). Throughout `owner_tree` (`0x74c0..0x7c28`, `0x7c28..0x840c`, `0x840c..0x8c70`, including `menu` at `0x6da8..0x7028`, `chain` at `0x7028..0x7160`, `[0x3be8, 0x3cac)`, and `OwnerOffer` at `0x20ec..0x2644`), **no instruction ever reads any byte in `[slot(z, s) + 24, slot(z, s) + 48)`**.

*Proof:* Inspect every load targeting `[0x80000, 0x100000)` during `owner_tree` (`generators/sign_image_2752.py:775–895`):
1. Half-slot readiness check (`L789`): `ld x6, 56(x31)` reads `+56`.
2. Quarter-slot readiness check (`L823`): `ld x7, 56(x22)` reads `+56`.
3. Half-chain input pointer loads (`L839–840`): `lwu x6, 48(x31); lwu x7, 52(x31)` read `+48, +52` of the cold half slot `x31` (just written at `L821`), and `chain` (`MenuChain.load`, [MenuChainSpec2752.lean](../../src/MenuChainSpec2752.lean#L27-L28)) reads `[x6, x6 + 24)` and `[x7, x7 + 24)` (`+0..+23` of the two certified quarter slots).
4. `.bgsOwnerRoot` input loads (`L858–860`): `lwu x6, 16(x20); lwu x7, 20(x20)` load the two certified half-slot pointers from the tip record, and `alias(0x3094, 0x30ac)` (`MenuChain.load`) reads `[x6, x6 + 24)` and `[x7, x7 + 24)` (`+0..+23` of the two half slots).
5. Heap traversal and `OwnerOffer`: heap descriptors live at `0x101040..`, list records at `0x104000..`, control at `0x100000`, count banks at `[0x10000, 0x40000)`, `DIGITS` at `0x42000`, and `GROUP` at `0x4000` — none accesses `[0x80000, 0x100000)`.

Bytes `slot + 24..+47` (and the quarter nonce `slot + 48..+51`) are read **only** at `opening` (`sign_image_2752.py:915–934`), *after* `owner_tree` has already exited to `0x7190 / 0x7248 / 0x7300` with `x10 = 1`. $\square$

### 2.3 Definition 2.3 (Exact row-2 query rebasing involution $\Psi_{Z(p)}$)

Let $Z(p) = (Z_{q, 0}, Z_{q, 1})_{0 \le q < 4n}$ be any tuple of canonical 129-bit triples (`Triple` with `lo : Word`, `mid` having bits `57..63` equal to `(r % 131) <<< 57`, `hi = (r % 131) >>> 7`, so the packed 258-bit pair payload `P_258(x, y)` in words `3..7` of `MenuChain.packet` [MenuChainSpec2752.lean](../../src/MenuChainSpec2752.lean#L30-L38) injects `(x, y)` into `BitVec 258`, with `P_258(zero, zero) = 0`).

For the quarter pair 1-block query $Q = \text{mkQuery } 1\;\_\;w$, `MenuChain.packet` sets:
* `w 0 = (pos(p) <<< 8) ||| 231`,
* `w 1 = pairTag (2^{26} + 256 + q · 2^{14}) ν = (2^{26} + 2048 + q · 2^{14}) + ν · 2^{32}` (`deg1 = (w 1 >>> 8) % 64 = 8`, `row = (w 1 >>> 26) % 64 = 1`, quarter site `q = ((w 1 % 2^{26}) >>> 14) < 4n`, nonce `ν = w 1 >>> 32`),
* `w 2 = 0`, and `(w 3, w 4, w 5, w 6, w 7)` holding the 258-bit payload (bits `62..63` of `w 3` through bit `63` of `w 7`, with low 62 bits of `w 3` equal to `0`).

Define the **XOR rebasing involution** $\Psi_{Z(p)} : \mathrm{Query} \to \mathrm{Query}$ on 1-block queries $Q = \langle 0, B\rangle$ by:
* If `w 0 = (pos(p) <<< 8) ||| 231`, `w 2 = 0`, `(w 1 >>> 8) % 64 = 8`, `(w 1 >>> 26) % 64 = 1`, `(w 1) % 2^{14} = 2048`, and `q := ((w 1 % 2^{26}) >>> 14) < 4n`, XOR words `3..7` of $Q$ with words `3..7` of `MenuChain.packet (w 0) (w 1) Z_{q, 0} Z_{q, 1}`;
* Otherwise, $\Psi_{Z(p)}(Q) := Q$.

**Key properties of $\Psi_{Z(p)}$:**
1. *Exact involution:* $\Psi_{Z(p)}(\Psi_{Z(p)}(Q)) = Q$ for all $Q \in \mathrm{Query}$ (XORing a fixed 5-word mask twice is the identity, and `(w 0, w 1, w 2)` are preserved so the branch condition is invariant).

2. **Block preservation.** On the branch where the mask is applied,
   the header identifies a `.ringQuarter` query with `row2752 = some (.leaf p)`
   and `deepPlace = none`. These tests use unchanged words. Every other
   query is fixed, retaining its own classification. Thus the involution
   restricts to a bijection on the leaf block whenever the ambient
   domain contains the conjugate quarter queries, in particular when
   it contains the one-block book.

3. *Zero-to-physical conjugation on all owner queries:*
   * On a quarter degree-`7` pair query `Q_0 = MenuChain.query hdr (pairTag base_q ν) zero zero` (where words `3..7` are `0`), $\Psi_{Z(p)}(Q_0) = \text{MenuChain.query } hdr\;(\text{pairTag } base_q\;\nu)\;Z_{q, 0}\;Z_{q, 1}$.
   * On every `.ringUnary` query (`deg1 ∈ {1..7} ≠ 8`), `.ringHalf` query (`row = 0 ≠ 1`), `.bgsOwnerRoot` query (`tag = 0 ≠ 231`), `.bgsMerkle` query (`tag = 0 ≠ 231`), and `('offer', 0)` query (`tag = 4 ≠ 231`), $\Psi_{Z(p)}(Q) = Q$.

### 2.4 Theorem 2.4 (Physical-to-zero-base owner bisimulation and common-request determinism of `Uo₀.exitOne`)

Fix $p \in P$ ($n = 2^{d_p}$), `carry : Fin (newCT 0)`, row-2 triples $Z(p)$ in `[0x44000, 0x44000 + 256 n)`, any decoded message digits $(D_0, D_1) \in \{0, \dots, 7\}^2$, and any oracle $H : \mathrm{Query} \to \mathrm{Ans}$. Define $v_0 : L.\mathrm{leaf.J}\;p \to \mathrm{Ans}$ by
$$v_0(j) := H\Big(\Psi_{Z(p)}\big((L.\mathrm{leaf.block}\;p\;j).1\big)\Big).$$

1. **Physical-to-zero-base equivalence:** Consider any physical execution of `owner_tree` (`0x74c0 / 0x7c28 / 0x840c` $\to$ `0x7190 / 0x7248 / 0x7300`) on `im_log` under oracle $H$ starting from clean menu flags (`mem64[slot + 56] = 0` for all $70 n$ slots in `[0x80000, 0x80000 + 8192 n)`), `ROW2` holding $Z(p)$, `mem8[5120] = D_0`, `mem8[5121] = D_1`, `mem64[4320] = x11 = pos(p)`, `mem64[4328] = p_0.val`, `TARGET = carry.val`, `PAD = 0`, and intact `allCounts` & `.rodata`, and compare it with the isolated zero-base `Uo₀.exitOne (p, carry) ⟨p, v_0⟩` execution under $H_{v_0}$ (`ROW2 = 0`, `mem8[5120] = mem8[5121] = 0`). Then:
   * Both executions visit the **exact same sequence of `menu` calls, cache hits/misses, heap transitions, and `OwnerOffer` callbacks**;
   * Their emitted `ECALL` query lists `[Q_{\mathrm{phys}, 1}, …, Q_{\mathrm{phys}, M}]` and `[Q_{0, 1}, …, Q_{0, M}]` satisfy $Q_{\mathrm{phys}, r} = \Psi_{Z(p)}(Q_{0, r})$ and $H(Q_{\mathrm{phys}, r}) = H_{v_0}(Q_{0, r})$ for every $1 \le r \le M$;
   * Both reach caller return with the **exact same `x10 ∈ {0, 1}`** (so the physical call returns `x10 = 1` **iff** `Uo₀.exitOne (p, carry) ⟨p, v_0⟩` holds), and when `x10 = 1` both select the **exact same `(x17, x18)` root pair, heap DAG, and certified `+0..+16` / `+48..+52` menu endpoints and links**.
2. **Common-request determinism of `Uo₀.exitOne`:** Any two zero-base executions of `owner_tree` at `(p, carry)` whose examined partial maps $r_1, r_2$ on $L.\mathrm{leaf.J}\;p$ agree on $\mathrm{dom}(r_1) \cap \mathrm{dom}(r_2)$ issue the exact same query list ($\mathrm{dom}(r_1) = \mathrm{dom}(r_2)$, $r_1 = r_2$) and return the same `x10 ∈ {0, 1}`.

*Proof:*
For (1), maintain at the following matching call boundaries outside `chain` (`seek`, `menu` entry/side loop, `0x3c18`, `0x3c54`, `OwnerOffer`, and caller return) the bisimulation relation asserting:
* equal PCs, equal search registers except the degree selector and temporary chain inputs, equal live initialized fields of heap frames `[0x101040, 0x101040 + 64(2n - 1))`, equal occupied slot counts `END(k)` and byte-identical `[START(k), END(k))` arrays for all $2 \le k < 2n$, equal 512-byte root-child bucket tables `[0x163b40, 0x163d40)` and `[0x23b090, 0x23b290)` (on `SignLogCode2752`), equal `PAD` and remaining offer credit `mem32[0x100010]`; and
* at every 64-byte menu cache slot `slot(z, s)` ($0 \le z < n$, $0 \le s < 70$), equal readiness flag `mem64[slot + 56] ∈ {0, 131}`, and whenever `mem64[slot + 56] = 131`: byte-identical degree-`0` triple at `slot + 0..+23` and (on half slots $20 \le s < 70$) byte-identical quarter pointers at `slot + 48..+55` (and on quarter slots $0 \le s < 20$, equal nonce word at `slot + 48..+51`), allowing `slot + 24..+47` to differ (`(spec … D_r …).2` vs `(spec … 0 …).2`).

At `owner_tree` entry both calls have the same carry, position, count banks and installed data. All $70 n$ flags `+56` are `0` (zeroed by `LogMenu.clear`). `_frames` + `init` (`0x3be8`) initialize the same live frame fields and zeroed bucket tables. Each call saves its own return link, which the final paired return consumes.
* **Cold quarter `chain` call (`0 ≤ s < 20`):** `menu` loads `(Z_{q, 0}, Z_{q, 1})` on physical vs `(zero, zero)` on zero-base, and `x23 = 256 D_1` vs `0`. The first `ECALL` issues `Q_{\mathrm{phys}} = MenuChain.query hdr (pairTag base_q ν) Z_{q, 0} Z_{q, 1} = Ψ_{Z(p)}(Q_0)` where `Q_0 = MenuChain.query hdr (pairTag base_q ν) zero zero ∈ L.leaf.J p` (`Bank.included rfl`). By definition of $v_0$, $H_{v_0}(Q_0) = v_0(\langle Q_0, \_ \rangle) = H(\Psi_{Z(p)}(Q_0)) = H(Q_{\mathrm{phys}})$ Hence both runs unpack the **exact same** degree-`7` reply triple `x`, and by Lemma 2.1(1)–(3) with $\Psi_{Z(p)} = \mathrm{id}$ on `.ringUnary`, all 7 subsequent unary queries satisfy $Q_{\mathrm{phys}} = Q_0 = \Psi_{Z(p)}(Q_0)$, receive identical replies, store the **exact same** degree-`0` endpoint `ans.1` at `slot + 0..+16` and `131` at `slot + 56`, differing only in `slot + 24..+47`.
* **Cold half `chain` call (`20 ≤ s < 70`):** Both runs read the already-certified quarter degree-`0` endpoints `+0..+16` (identical by the cache invariant; `+24..+47` is unread by Lemma 2.2). Since $\Psi_{Z(p)} = \mathrm{id}$ on `.ringHalf` and `.ringUnary`, Lemma 2.1 gives identical queries $Q_{\mathrm{phys}} = Q_0 = \Psi_{Z(p)}(Q_0)$, identical replies, and identical `slot + 0..+16`, `slot + 48..+55`, and `slot + 56 = 131`.
* **Cache hits (`mem64[slot + 56] ≠ 0`), `.bgsOwnerRoot`, `.bgsMerkle`, `0x3c18`, `0x3c54`, and `('offer', 0)`:** By Lemma 2.2, `+24..+47` is never read; `('offer', 0)` reads `mem64[4328] = p_0.val` and `mem64[4320] >>> 9 = pos(p) / 512` (identical on both sides, [SignOwnerOfferHash.lean](../../src/SignOwnerOfferHash.lean#L25-L31)); and $\Psi_{Z(p)} = \mathrm{id}$ on all `.bgsOwnerRoot`, `.bgsMerkle`, and `('offer', 0)` packets. Thus these transitions preserve the relation up to caller return. The resume code consumes the certified endpoints and links, so it needs no equality of temporary degree selectors or scratch from the preceding chain.

Claim (2) follows by setting $Z(p) = 0$, $(D_0, D_1) = (0, 0)$ and combining the same cache-flag invariant (`+56 = 0` on entry $\implies$ cold slots are written before `+0..+16` or `+48..+52` are ever read) with the paired transitions of Theorem 1.3. For each paired chain, the next packet is determined by the common endpoint inputs and the replies so far. The query therefore belongs to both examined domains before agreement of its answer is used. $\square$

---

## 3. Coupled RV64 prefix equivalence, `any_short_le` loss routing, and `issue` (`R2` & `R3`)

### 3.1 Recursive demand invariant for R2 and R3

Fix judge layer $\ell \in \{0, 1, 2, 3\}$ (`Owner` with $n = 2^{d_p} \in \{16, 32, 64\}$ at $\ell = 0$; `HT0`, `HT1`, `HT2` with $N_l \in \{512, 992, 512\}$ at $\ell = 1, 2, 3$), active row input (`(p, carry)` for $\ell = 0$; `(a, tri, carry)` for $\ell \in \{1, 2, 3\}$), and an oracle block $v : R.J\;a \to \mathrm{Ans}$ whose non-draw part $\mathrm{nd} := (\mathrm{sp.equiv}\;v).1$ satisfies **`¬ short nd`** as defined in [ReaderShortListsLog2752](ReaderShortListsLog2752.md) §2.2 (all tip, menu-degree, and old-width internal join lists `L_{\mathrm{ref}}(k)` of length $\mathrm{oldCap}(k)$ exist and satisfy `List.Nodup`; for $b \in \{0, 1\}$ and every $r < m_0(\ell)$, $\#\{x \in L_{\mathrm{ref}}(2 + b) \mid \mathrm{tag}(x) = r\} \le 256$; and `rootPairs := Match.disc agree_{m_0} L_{\mathrm{ref}}(2) L_{\mathrm{ref}}(3) (2 c_1)` has length $\ge u_0 := (\mathrm{data}\;\ell).\mathrm{offers}$).

Compare the old reference capacities $\mathrm{oldCap}(k)$ and the installed `SignLogCode2752` capacities $\mathrm{newCap}(k)$ ($c_1 := \mathrm{oldCap}_1(\ell) \le \mathrm{newCap}_1(\ell)$, $u_0 \le \mathrm{credit}(\ell)$):
* $\ell = 0$ (`Owner`): `(u_0, c_1, c_2, c_3) = (722181, 9667, 2319, 1183) ≤ (1150000, 12250, 2640, 1250) = (credit(0), newCap_1..3)`, deeper caps identical (`616`; `162, 274`; `162, 77, 211`); $m_0(0) = 128$.
* $\ell = 1$ (`HT0`): `(u_0, c_1, c_2) = (898520, 10611, 2430) ≤ (1100000, 11800, 2540) = (credit(1), newCap_1..2)`, deeper caps identical (`1214, 448, 293, 129, 74, 64, 8`); $m_0(1) = 124$.
* $\ell = 2$ (`HT1`): `(u_0, c_1, …) = (1090041, 9270, 2283, 1185, 627, 344, 140, 81, 81, 69, 9, 3)` identical; $m_0(2) = 78$.
* $\ell = 3$ (`HT2`): `(u_0, c_1, …) = (1328199, 10988, 2482, 1237, 458, 293, 135, 105, 64, 8)` identical; $m_0(3) = 90$.

**Definition 3.1.** Use a phase for every active demand. At a
quiescent boundary a nonroot node has committed exactly the outputs
already consumed from its ordered reference sequence. At the root,
$t$ counts completed continuing callbacks. Suspended ancestors retain
their local phase. A child returning its next output changes the
waiting parent's phase at that same boundary.

The following assertions hold across the four phases.

* For each nonroot frame $k$, the first $n_k$ slots agree with the
  prefix of $L_{\rm ref}(k)$ in reduced payload, matching label
  and child references. Here $0\le n_k\le\mathrm{oldCap}(k)\le
  \mathrm{newCap}(k)$ and END is START plus $32n_k$. Require strict
  room at a demand for a new record. The last commit may fill a frame.
* Each of frames 2 and 3 represents, for each residue $r<m_0(\ell)$,
  **all** its committed indices with that label in increasing order.
  The four-byte head at LIMIT plus $4r$ points to the first such
  record. Its successors are the four-byte links at offset 28.
  An empty list and the end of a list use zero. The unused heads up
  to 128 remain zero.
* In the live search context x2 is the stack base, x3 names CONTROL,
  x6 names the root, x7 and x26 are zero and x27 is 131. During calls
  use the saved context for registers that the callee may overwrite.
  At continuation boundaries PAD counts prior screening refusals and
  is below 14. At owner cache boundaries each of the 70 slots per
  owner has flag zero or 131. A ready slot carries its reference
  endpoint and certified half links or quarter nonce as in §2.4.
  During a cold fill use the entry-to-return relation of §2.1.

For an internal frame $k$, write STEP as $2j+b$, $b\in\{0,1\}$.
The supplier is $2k+b$ and its peer is $2k+1-b$. One half-step of
`Match.disc` takes supplier index $j$, examines the first $j+b$
peer indices in order and emits the label matches, left operand first.

1. **Demand or wait.** Before requesting supplier index $j$, and
   while that request is pending, CUR is zero and child lengths are
   $(j+b,j)$. The frame has consumed precisely the matches of earlier
   half-steps. At a tip the demand instead names nonce $n_k$.
2. **Supplier returned or sweep resumed.** The child lengths are now
   $(j+1,j+b)$, including the first scan with CUR still zero. They stay
   frozen for the sweep. A resumed nonroot scan starts at the next
   linear peer slot, possibly the end. A resumed root scan dereferences
   the link at the previous matched peer address plus 28. On fresh
   entry it dereferences the matching head. Exhaustion increments STEP
   and clears CUR, giving the next demand lengths. For $b=0$ these
   are $(j+1,j)$, and for $b=1$ they are $(j+1,j+1)$.
3. **Pending output.** On finding a match, advance the cursor and
   retain one oriented pair in addition to the committed prefix.
   For a nonroot join the scan has consumed $n_k+1$ matches while
   END still represents $n_k$. Hash, reduce and publish the pending
   record before incrementing the committed count. A tip publishes
   its own result without an operand sweep. At the root the pending
   pair is `rootPairs[t]` and passes to the offer phase.
4. **Offer and response.** Let $e$ indicate an outstanding root pair.
   The cursor has consumed $t+e$ matches, including the pending pair
   when $e=1$. At local `offer` entry credit is
   $\mathrm{credit}(\ell)-t$. The store at CONTROL plus 16 debits it
   before the callback jump. At callback entry $e=1$ and credit is
   $\mathrm{credit}(\ell)-(t+1)$. A continuing reply increments $t$,
   clears $e$ and retains CUR for the next sweep. On acceptance or
   refusal 14, stop the comparison at this pair. The local refusal
   exit converts callback status 4 into tree result 0. If credit runs out
   on a continuing answer, the requested prefix is already complete.

Thus neither zero CUR nor the number of completed callbacks alone
determines the current phase.

### 3.2 Theorem 3.2. Ordered prefix through the first stopping response

Under `¬ short nd`, each requested offer of index $t<u_0$ is reached
with operands `rootPairs[t]` provided all earlier responses continued.
No structural failure precedes that offer.

**Proof.** Installation gives empty lists, zero STEP and CUR, zero
heads, clean flags and the initial context. For a nonroot record
request use induction on subtree height, starting at the current
position of the suspended scan. At the root use the same argument
for an offer ordinal. The requested ordinal lies below the old
capacity, or below $u_0$ at the root. Absence of shortage puts its
match within the finite reference half-steps. Every supplier request
up to and including that match therefore has index strictly below
the supplier's old width. Sibling widths agree, including at the
even row boundaries of HT1. This proves strict room at each such
demand before descending. It also bounds the number of half-steps
and peer comparisons needed to reach the requested match.

At an HT tip the committed count supplies exactly the reference
nonce. The triple and header determine the first request, and HT1
and HT2 use the same second request derived from its answer. At an
owner tip a cache hit reads the certified endpoint. A cold fill
computes it from the same zero-base quarter inputs or the certified
quarter endpoints by §2.4, preserving every earlier ready slot.
The owner root request therefore also produces the prescribed value.
Owner tips use their separate `tip_twins` loop.

At an internal demand the inductive result gives the next supplier
record. In phase 2 no further child demand intervenes. A linear scan
skips precisely the unequal labels. At the root the complete ordered
chain in the opposite child contains exactly the matching indices
below $j+b$, because the peer is frozen at that length. No separate
x22 limit is needed. The scan at `0x3c18` returns to `partner + 20`
for operand orientation and `partner + 48` for exhaustion. Parity
puts the supplier first for $b=0$ and second for $b=1$, exactly as in
[`newp` and `disc`](../../src/Alias29PortDisc.lean).

A pending nonroot pair uses the reference header and ordered operands,
hence the same reply and reduction. The reference list has no equal
earlier full value. The ordinary twin loop and the owner tip loop
therefore preserve x26 equal to zero. For a root child the pending
record belongs to a reference bucket of size at most 256, so at most
255 earlier entries have its label. At `0x3c54` x18 names the current
link slot, x16 holds its pointer and x19 is comparison scratch.
After $s$ unequal comparisons x17 equals $256-s\ge1$. Thus x16
reaches zero before a miss, and the store through x18 links the new
address in x8. The new slot's link was cleared before this call.
Publishing the terminal link and END extends that chain by exactly
its largest index and leaves the other chains unchanged. This closes
the record induction, including resumes after a parent pause.

The root instead issues the next pair. Since $t<u_0\le
\mathrm{credit}(\ell)$ the debit is legal. On a continuing reply
with $t+1<u_0$ credit remains positive and phase 2 resumes. Induction
on completed replies proves the stated prefix, stopping at the first
terminal response or after $u_0$ offers.

### 3.3 Stopped-prefix bucket decoupling and Lean routing via `any_short_le` (`R2` Lemma 3.3 & `R3` §2)

1. **Why adaptive physical queries decouple without circular conditioning:**
   Let $T_{\mathrm{slot}}$ be the total number of prospective non-draw 256-bit oracle calls in the old-width tree (`105,160` `HT2`; `104,496` `HT1`; `95,406` `HT0`; `56,890`, `63,258`, `82,234` `Owner` $16, 32, 64$). Fix a deterministic topological schedule $0, 1, \dots, T_{\mathrm{slot}} - 1$ (children before parents; degrees `7 → 0`). In this schedule, each root child $2 + b$ ($b \in \{0, 1\}$) is an internal Merkle join (`.htMerkle` or `.bgsMerkle`) owning a **deterministic, non-random injection** $\mathrm{slot}_b : \mathrm{Fin}\;c_1 \hookrightarrow \mathrm{Fin}\;T_{\mathrm{slot}}$.
   Fix the active input before sampling. Stop at the first duplicate,
   shortage, 257th same-label root-child entry or insufficient root
   prefix. For a feasible stopped transcript of $r$ answers, every
   query up to and including the last one is fresh. Headers separate
   nodes, nonces and degree tags separate the tip and menu requests,
   and each join uses distinct ordered pairs from earlier duplicate-free
   lists. A shared menu cell is filled once. Freshness includes the
   query whose answer first creates a duplicate. A shortage detected
   before another request requires no additional answer.

   Prescribing these answers fixes each next address by induction and
   fixes the stopping decision. The transcript cylinder has mass
   $|\mathrm{Ans}|^{-r}$ both on the uniform oracle table and on the
   product of scheduled slots. Distinct stopped transcripts are
   disjoint. Summing their masses transfers the stop probability to
   the product space. A bucket stop there implies the full scheduled
   count event even with unused coordinates filled arbitrarily.

   Now bound `short_slot(ω)` on the **unconditioned** uniform product space $\Omega$ by the union $E_{\mathrm{join}}(\omega) \cup E_{\mathrm{rem}}(\omega) \cup E_{\mathrm{rep}}(\omega) \cup E_{\mathrm{ovf}}(\omega)$, where
   $$E_{\mathrm{ovf}}(\omega) :\iff \exists b \in \{0, 1\},\; \exists r < m_0(\ell),\quad X_{b, r}(\omega) := \sum_{k=0}^{c_1 - 1} \mathbf{1}\big[(\omega(\mathrm{slot}_b(k)).\mathrm{toNat} \bmod 2^{120}) \bmod m_0(\ell) = r\big] \ge 257.$$
   Each fixed coordinate has probability at most $1/m+2^{-120}$
   of hitting one specified residue, with $m=m_0(\ell)$. Independence
   on the product gives $\mathbb E[2^{X_{b,r}}]\le(1+1/m+2^{-120})^{c_1}$.
   Markov at $2^{257}$ and a union over both children and all $m$
   residues give the following bounds. With $U=m2^{120}$ the exact
   check for each row is
   $$2^v\,2m\,(U+2^{120}+m)^{c_1}<2^{257}U^{c_1}.$$

   | Judge | $c_1$ | $m$ | $v$ with $\Pr(E_{\rm ovf})<2^{-v}$ |
   |---|---:|---:|---:|
   | Owner | 9667 | 128 | 111 |
   | HT0 | 10611 | 124 | 112 |
   | HT1 | 9270 | 78 | 79 |
   | HT2 | 10988 | 90 | 74 |

   In particular the HT0 exponent 112 uses the moment estimate.
   The alternative incomplete-interval redraw allowance of $2^{-98}$
   would suffice for the budget but does not establish that exponent.

2. **Upper join loss.** The upper estimates for HT1 and HT2 do not establish the
   fixed `Cover.remainder_le` and `Cover.other_le` allowances. Apply
   [`any_short_le`](../../src/Uniform2752JoinTails.lean#L129-L136) directly.

   $$\mathrm{pr}(E_{\mathrm{join}}) \;\le\; \frac{255 \cdot 1023}{2^{e_i + 10}} \;=\; \frac{260{,}865}{2^{e_i + 10}} \;=\; \frac{1}{2^{e_i - 8}} - \frac{1279}{2^{e_i + 10}} \qquad (e_i \in \{41, 46, 52\}).$$
   Even at $e_2 = 52$, the spare priced budget is $\frac{1279}{2^{62}} > 2^{-52}$, which absorbs $\mathrm{pr}(E_{\mathrm{rem}}) + \mathrm{pr}(E_{\mathrm{ovf}}) < 2^{-87} + 2^{-74} < 2^{-73} \ll 2^{-52}$ with $> 20$ bits to spare. Combining with $\mathrm{pr}(E_{\mathrm{rep}}) \le P_{\mathrm{rep}} / 2^{119} < 2^{-91} \le 2^{-86}$ (and for $\ell = 0$, $\frac{39 \cdot 1023}{2^{46}} + 2^{-91} + 2^{-111} < \frac{39}{2^{36}} + \frac{1}{2^{80}}$) yields $\mathrm{pr}(\mathrm{short}) \le \mathrm{Rates.loss}\;\ell$ for all $\ell \in \{0, 1, 2, 3\}$ with **zero change** to `Rates.loss` and **`0 µG`** extra fee.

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

   Apply Theorem 3.2 to the upper active input, or the isolated
   zero-base owner call. Induct on the number $s$ of completed
   continuing responses, starting with zero PAD. At the local
   `offer` label for $s\le t^*$ the pair is `rootPairs[s]`, PAD is
   $r_{\rm bad}(s)$ and credit is $\mathrm{credit}(\ell)-s>0$.
   The store to CONTROL plus 16 precedes the jump to the callback.
   Thus the callback sees $\mathrm{credit}(\ell)-(s+1)$. Its packet
   uses `drawEmb` at the designated pair, so the reply is $d_s$.

   By `judgeAll_ok_iff` and `judgeAll_bad_iff` and the cutoff, carry,
   unranking and screening code, a gate miss preserves PAD. A bad
   draw before $t^*$ increments PAD from at most 12 to at most 13.
   Both cases restore the saved search context, including x7 and x26
   equal to zero. For $s<t^*$ the already debited credit is at least
   $u_0-(s+1)>0$, so the zero response resumes the sweep.

   At $s=t^*$ the accepting answer reaches `accept` before the
   post-callback zero-credit test. This includes the last legal
   offer when $t^*=u_0-1$ and $\mathrm{credit}(\ell)=u_0$.
   The restored flags take the selected path and return x10 equal to 1.

3. **Conclusion for `UpperFacts.issue` ($\ell \in \{1, 2, 3\}$) and `OwnerFacts.issue` ($\ell = 0$):**
   * *`UpperFacts.issue`:* Let `carry := match U.e a x with | some (_, _, c) => c | none => ⟨0, by decide⟩`. If `U.e a x = none`, `(none, v) ∉ U.zeros a` holds immediately because every element of $\mathcal{Z}_l(a)$ has first component `some _` ([ReaderRowsLog2752](ReaderRowsLog2752.md) §5.1). If `U.e a x = some (a', tri, c)` (where $a' = a$ and $c = \mathrm{carry}$ by definition of `Ut₀, Us₀, Ub₀`), suppose for contradiction that `(some (a, tri, carry), v) ∈ U.zeros a`. By Definition 3.2 of [ReaderRowsLog2752](ReaderRowsLog2752.md), there is a completed physical call of `tree l` on `im_log` with active input `(a, tri, carry)` and oracle $H|_{J_l(a)} = v$ that returned `x10 = 0`. Both that return-`0` execution and the return-`1` execution of step 2 have active input `(a, tri, carry)` and read replies from the **same** block $v$, so their examined partial maps agree on their intersection — contradicting Theorem 1.3 (`0 = 1`)! Hence `(U.e a x, v) ∉ U.zeros a`.
   * *`OwnerFacts.issue`:* Take `carry := (Uo₀.t p x).2`, so `Uo₀.t p x = (p, carry)`. By `(L.leaf.place p).fresh`, `Uo₀.nb p ((L.leaf.place p).install x v) = ⟨p, v⟩`. Step 2 directly constructs the finite zero-base execution on $H_v$ reaching first caller return `0x7190 / 0x7248 / 0x7300` with `x10 = 1`, proving `Uo₀.exitOne (Uo₀.t p x) (Uo₀.nb p ((L.leaf.place p).install x v))`. $\square$

---

## 4. Capped-log `A5`, `S11`, and `F` interface closure verification

Use `sub_cap` throughout, including its initial state, every
`TargetStages` program, `AtRequest`, `Reached`, `ComparedVisit`,
`CapStageModel` and `CapActualCover`. An implementation can use
`SignerLog.sub` for this name only when its sign field is the capped
`im_log`. Equal sizes and initial data alone do not identify the two
runs. The 257th insertion and the first-pass Full exit can distinguish
the images.

1. **Stage model.** Let `S_cap` and `visit_cap` denote the target
   stage family and visit built from the capped program. The goal is
   `CapStageModel sub_cap visit_cap S_cap sk m`. Its four fields are
   obtained as follows.

   * **Loaded.** The payload, layout and input sizes are unchanged.
     The same loading calculation gives `tailLoaded sk m` for the
     capped initial state.
   * **Compose.** For each salt, digest and place, `visit_cap sk m sa a p`
     unfolds to `(S_cap sk m sa a).compose p`.
   * **Guarded.** Each stage uses `restrict (permitted (addr k p))`.
     The address projections agree by cases on 0, 1, 2 and all larger
     indices. After rewriting the guard, copy `g3`, `g2`, `g1` and
     `g0` from the target guard.
   * **Replay.** Fix a finite covered domain D. The target cover
     condition follows by unfolding the capped cover condition.
     Apply target replay on D. Each target common coordinate remains
     common. For a target coordinate in row k at p, split on `KeyWord`.
     A key-tree coordinate belongs to the capped common region.
     Otherwise address agreement and the negative key test place it
     in the capped row at k and p. Thus every union used for a target
     locality field embeds in the corresponding capped union. Apply
     `liftD_mono` and `within_mono` to each locality field. Retain
     composition, success and carry fields and use the capped
     `noMsgC` and `noMsgR` for the two message exclusions.

2. **Startup and retry reads.** The cover uses
   `CapActualCover sub_cap visit_cap sk m` with this same visit.
   Each `AtRequest` comparison uses the capped instruction array
   and the same oracle through the current request.

   On a paid visit at `w` (`w.pc = treePC .ht2 = 0x1c78`) after arbitrary scan skips and $j < 15$ earlier failed paid visits, compare every address read along `HT2 → reveal(.ht2) → HT1 → reveal(.ht1) → HT0 → reveal(.ht0) → RingRows → LogMenu.clear → owner_tree → opening → Pack.strip` against the model stage runs launched from startup state `v`:
   * *Secret seed & message:* `[16, 32)` (128-bit `sk` seed read by `leaves` and `RingRows`) and `[48, 80)` (256-bit `m`) lie in immutable low RAM `< 0x1000` preserved by `Carry`.
   * *Decoded coordinates, digits, profile, tokens, and root quotients:* `decode` (`t → u_{\mathrm{dec}}`, `310` steps before `HT3.walk`) freshly overwrites `4320` (`packPos p`), `4328..4352` (`digit p 0..3`), `4360..4376` (`profile`, `height p`), `5120..5165` (`D_0..D_{45}`), and `5184..5544` (route bytes), while `Carry` (augmented with the `4` `RootQuotientWord`s `5008, 5016, 5024, 5032` and `< 2^{62} · 190214365` top-token bounds of [SignLogAtRequest2752](SignLogAtRequest2752.md) §1.2) preserves `4992..5032` from `v`, so `HT3.walk` writes identical `F0, F139` and incoming `HT2` target `mem64[0x18f0] = readTarget w`.
   * *Hot DP count banks `[0x10000, 0x40000)` (`HasCounts`) and `.rodata` `[0xff6000, 0x1000000)`:* `HasCounts w` holds at `w`, and along every stage (`HT2`, `reveal`, `HT1`, `reveal`, `HT0`, `reveal`, `RingRows`, `LogMenu.clear`, `owner_tree`, `owner_cut`, and `Row.failure` retry handlers), every memory store lies in `[0x1000, 0x6210) ∪ [0x42000, 0x60000) ∪ [0x70000, 0x1000000)` — **disjoint from `[0x10000, 0x40000)`** — establishing both stage read agreement and `HasCounts (runPrefix h w f).1` across all four failure stages `f ∈ {.third, .second, .first, .owner}` ([SignLogAtRequest2752](SignLogAtRequest2752.md) §6.1).
   * *Heap, list, bucket-head, and menu-cache isolation:* Theorem 1.1, Lemma 1.2 and Lemma 2.2 prove that `HT2`, `HT1`, `HT0`, and `owner_tree` (preceded by `LogMenu.clear` zeroing the active `+56` flags in `[0x80000, 0x100000)` and `init` at `0x3be8` zeroing all 512-byte bucket head tables) never consume stale heap or list bytes, stale bucket links, or earlier chain marks `[0x800000, 0xfcf000)`.
   * *`PackValue` 180-triple field buffer `[0x70000, 0x710e0)` (stride `24`, `PackValue.addr i = 0x70000 + 24 i`):* unread until `Pack.strip` (`0x621c`, after `owner_tree` returns `x10 = 1` and `opening` completes). On a winning visit, every active field `0..179` has its active low limbs freshly overwritten by `SaltWords` (`0`), `RingRows` (`1, 4..47`), `opening` (`2, 3, 138`), `HT3.Output` (`48..68, 137, 139, 143`), `After2/After1/After0` `Stage` reveals (`69..133, 134..136, 140..142`), and `path` (`144..179`, descending `0x710e0 → 0x70d80`), while the `52` `PadWord`s (including `0x70010 = 0`, single-limb/two-limb unused `+8/+16` words, and profile-shortened path slots among `144..179`, preserved from the boot zeroing) remain `0` by `ZeroPads` ([SignLogAtRequest2752](SignLogAtRequest2752.md) §§1.2, 5.1).
   * *Single-visit step budget:* `721,000,000 + (567 + 698,000,000) + (346 + 674,000,000) + (359 + 700,000,000) + 45 = 2,793,001,317 ≤ 2,794,000,000` (`998,683` steps slack), and with `5,833 + 5` launch/tail steps `2,794,005,838 ≤ 2,839,000,000`.

3. **`VisitsCap` 15-payment moving-limit guard, cycle ceiling, and completeness tail (`S11`, `A5`):**
   * *Moving-limit guard:* With $F = 2^{25} = 33{,}554{,}432$, $S = 15$, and $L(j) = F - j \cdot 2^{21}$ ($0 \le j \le 15$), both skip/blocked-pick continuation (`0x1364 / 0x1220`) and post-failure retry (`0x1450`, `Cap.retry_steps` testing `i + 1 < L(j + 1)` and `j + 1 < 15`) enforce `Active i j ↔ j < 15 ∧ i < 2^{25} - j · 2^{21}`. There are at most 14 entries during an active scan. Including the last failure append before rejection at `0x136c`, the physical branch/owner failure log at `0x58200` stores at most `15 < 26` entries (never overflowing the 26-entry allocation).

   * **Step fuel.** The rectangular `issue_fuel` reserve counts
     $o+b$ steps, one per ordinary instruction or hash call.
     $4{,}416{,}150{,}000+471\cdot2^{25}+2{,}839{,}000{,}000\cdot15
     =62{,}805{,}287{,}472$, leaving 5,914,189,264 steps below $2^{36}$.
   * **Cycles.** Charge $o+130b$ for the universal RV64 bound, including
     rejection. For $k=0,\ldots,15$ payments the upper bound is
     $4.5\cdot10^9+600(2^{25}-\max(k-1,0)2^{21})+4\cdot10^9k+10^6$.
     Each increment is positive. At $k=15$ the scan allowance is
     $2^{22}$ and the bound is 67,017,582,400 cycles, leaving
     1,701,894,336 below $2^{36}$.

   * *Completeness failure tail:* Adding the root-child bucket overflow rates $\delta_{\mathrm{new}}(\ell)$ to the stage failure rates keeps total scan-retry rate $\mathrm{ACC} \cdot \sum_{\ell=0}^3 r_\ell \le v := 98{,}704 \cdot 10^{-18}$ against acceptance floor $a := 123{,}456 \cdot 10^{-10} \le \mathrm{ACC} - 14 \cdot \mathrm{LAST}$, giving total capped failure probability
     $$(v / a)^{15} + \sum_{j=0}^{14} \binom{\min(2^{25}, L(j) + 2^{21})}{j} v^j (1 - a)^{L(j) - j} \;<\; 41{,}152 \cdot 10^{-6} \cdot 2^{-395} \;\ll\; 2^{-395}.$$

4. **`F` first-fill request floor ([SignLogFirstFill2752](SignLogFirstFill2752.md)):**
   Every `.success` execution of `SignLogCode2752` (`eb9d8170…`) must pass startup `HT3` leaf construction (`34 · 13 + 5 = 447` PRF calls `+ 412 · (41 + 21 · 42) = 380,276` chain calls `= 380,723` requests, since column `0` of `HT3` has width `42` = `41` steps and columns `1..21` have width `43` = `42` steps) and, on its final winning paid visit, complete all three lower leaf builders (`HT2`: `42 · 13 + 9 + 512 · 21 · 53 = 43 + 512(1 + 21 · 53) = 570,411`; `HT1`: `82 · 13 + 9 + 992 · 22 · 42 = 83 + 992(1 + 22 · 42) = 917,683`; `HT0`: `570,411`) followed by the 44-row fixed ring (`780,143` at $h = 4$; `793,974` at $h = 5$; `807,293` at $h = 6$), issuing at least
   $$380{,}723 + 570{,}411 + 917{,}683 + 570{,}411 + 780{,}143 \;=\; 3{,}219{,}371 \;\ge\; 3{,}217{,}187$$
   one-block `ECALL` hash requests (`+2,184` requests spare), preserving the `3,115,008` reader suffix-padding constant with `0 µG` extra fee.
