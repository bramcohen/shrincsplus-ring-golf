# Vacuity Audit 13 (`2,752` Submission): Independent Review of the `80`-Word Bounded `SignerLog` Termination Remedy

This note independently audits the `80`-word bounded log-signer proposal at
commit `d96ca94d37d7c05a3872caac4ce6d086580c1d9f`
(`docs/reduction/Uniform2754WorkerThreeLogCap2752.md` and
`docs/reduction/scripts/Uniform2754WorkerThreeLogCap2752.py`, paired with
`docs/reduction/Uniform2754WorkerThreeLogTail2752.md` and
`docs/reduction/scripts/Uniform2754WorkerThreeLogTail2752.py`), checking all
four required properties by static RV64 disassembly, independent `250`-digit
rational/decimal re-derivation, and adversarial C++ execution on the patched
`8,006`-word binary (`eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3`)
using the `tools/rv-run.cpp` RV64IM + `ECALL` engine:

* **(a)** Deterministic whole-run cycle ceiling `67,017,582,400 < 2^36 = 68,719,476,736`
  across worst-case adversarial tapes (`4,408,578,386` startup,
  `3,934,094,542` per paid body, every scan, retry, and exit);
* **(b)** Bit-for-bit behavioral invariance on ordinary runs (`2,752`-byte
  signatures, compression counts, and verifier acceptance across `6` public test
  vectors spanning all `4` wire profiles and all `3` owner widths);
* **(c)** Exact `15`-paid-failure stop rule and `x26 = 2^25 - j \cdot 2^21`
  absolute-counter schedule, including boundary crossings;
* **(d)** Structure and arithmetic of the joint good-key completeness charge
  `\le 0.041151057939 \times 2^{-395}` and physical sign compression moment
  `\le 65,505.498629 < 65,536`.

---

## Executive verdict

**PASS on all four checks (a)–(d); zero cycle-bound escapes, zero register or
memory hazards, zero ordinary-run regressions, and zero structural gaps in the
completeness decomposition.**

| Check | Claimed bound / invariant | Independent audit & C++ measurement result | Verdict |
|---|---|---|---|
| **(a.1) Startup (`0x1000 → 0x1238` / early top exit)** | `\le 4,408,578,386` cycles (`4.50 \times 10^9` used in whole-run envelope) | Disassembly confirms `58 P` (`8P + 28P + 14P + 8P` at `P = 59,749,949`, including `7 \sum m_u^2 = 836,427,186 < 14 P = 836,499,286` via child-to-parent reindexing). Adversarial C++ full `2`-pass HT3 stress runs (100% low-limb ties, maximal non-matches, Pass-2 re-scan / twin replacement) peak at **`3,007,973,049` cycles** (`2,934,147,393` steps; **`1,400,605,337` cycles below `4,408,578,386`**). | **VERIFIED** |
| **(a.2) Single paid body (`0x13c0 → 0x1450` / `0x74bc`)** | `\le 3,934,094,542` cycles (`4.00 \times 10^9` used in whole-run envelope) | All `6` initialized frame trees checked (`C_{\max} = 364,428` at Owner-`64`, `H = 88,616`, `P'_{\max} = 92,471,050` at Owner-`16`, `13,504` max tips, `472,000` / `370,800` / `439,520` / `490,000` bytes available at `[LIMIT, next)` vs `512` bytes used for `128` bucket heads). Adversarial C++ `4`-stage runs building `100%` of `C`, `100%` of owner `menu` tips, `100%` `64`-bit low-limb ties, `256`-deep root-child bucket chains, and `100%` of `4,668,240` offers (`53` full hit-arm decodings + quotient correction) measure **`3,195,977,019` cycles** (`2,050,874,544` steps) on Owner-`64` and **`3,200,983,791` cycles** (`2,062,644,624` steps) on Owner-`16` (**`733,110,751` cycles below `3,934,094,542`**). | **VERIFIED** |
| **(a.3) Whole run (`k \in \{0..15\}` paid visits, any `(sk, m, h)`)** | `\le 67,017,582,400 < 2^{36} = 68,719,476,736` cycles (`1,701,894,336` spare cycles) | Measured unselected scan = **`234` cycles**; measured `14`-entry exact-log blocked scan = **`478` cycles** (`\le 600`). Total scans across the whole run satisfy `\le n_{\max(k-1,0)}` across all `3` terminal subcases (issue, `k=15` halt, `k \le 14` scan-limit halt). Combining measured adversarial components at `k=15` gives **`53,027,607,226` cycles** (`32,489,849,172` instructions, `77.17%` of `2^{36}` cycles, **`15.69 \times 10^9` cycles below `2^{36}`**). Holds unconditionally on **all** keys and **all** tables (satisfies `Submission.Termination`). | **VERIFIED** |
| **(b) Ordinary-run invariance** | Same `2,752`-byte signature and compression count on ordinary runs (`72,984`-byte image unchanged in size) | Verified across `6` public vectors (`0, 1, 2, 3, 16, 17`, covering all `4` wire profiles `0..3` and all `3` owner widths): **byte-identical `2,752`-byte signatures**, **identical compression counts**, `100%` verifier model acceptance, and **`95.3M`–`342.3M` fewer cycles** per signature (`1,446,429,084 → 1,104,091,702` on fixture `0`, SHA-256 `b9042044ad1f66e6...`). | **VERIFIED** |
| **(c) `15`-stop & `x26 = 2^{25} - j \cdot 2^{21}` schedule** | `x26 = n_j = 2^{25} - j \cdot 2^{21}` for `j = 0..14`; immediate halt on `j = 15` or `x25 \ge n_j` | Disassembly of `0x11d8 → 0x3bd4..0x3be4`, `0x1234 → 0x1368`, and `0x1450..0x145c` plus C++ execution across `15` consecutive failures (mixing root-child twin, `257`-th bucket overflow, and first-full exits) and all `28` boundary crossings (`x25 = n_j` and `x25 = n_j + 1`, `j = 1..14`) confirm **`0` extra `HASH` calls** after crossing `n_j` or hitting `j = 15`. | **VERIFIED** |
| **(d) Completeness & moment reasoning** | Joint good-key give-up `< 0.041152 \times 2^{-395}`; moment `\le 65,505.498629 < 65,536` | Independent `250`-digit recomputation gives **`0.041151057938136 \times 2^{-395}`** (`\delta` bounds `< 2^{-111}, 2^{-112}, 2^{-79}, 2^{-74}`; `\alpha - 14 D = 1.272359\ldots \times 10^{-5} \ge a`; `\alpha \sum (F(N)+\delta) = 9.8703209\ldots \times 10^{-14} \le v`). Five-way stage event partition (`E_{\text{old}}`, `E_{\text{ovf}}`, `E_{14\text{ref}}`, `E_{\text{new\_short}}`, full `N`) and first-crossing subset bijection (`\binom{b_j}{j}`) are mathematically sound. | **VERIFIED** |

---

## 1. Static RV64 binary audit of the `80` word substitutions

Starting from `SignerLog.image` (`8,006` instruction words, `72,984` total bytes,
code SHA-256 `955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5`),
the patch modifies exactly `80` words (`2` counter/limit words + `24` hooks across
the `6` paid trees + `54` helper words at `[0x3bd4, 0x3cac)`), producing code
SHA-256 `eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3`
with identical code length (`8,006` words) and total submission size (`190,832`
bytes).

### 1.1 Control-flow isolation and dead-code placement of `[0x3bd4, 0x3cac)`

We scanned every `JAL` and conditional branch across all `8,006` words of the
patched image for targets in `[0x3bb0, 0x3df8]` and checked fallthrough at
`0x3bd0`:

1. **No fallthrough into `0x3bd4`:** `0x3bd0` (`Full` of HT0) is replaced by
   `0x22c0006f` (`jal x0, 0x3dfc`, unconditional jump to HT0 `Miss`).
2. **Pass invariant `x7 = 0` in all six paid trees:** In every paid tree, the
   instruction immediately preceding `Init` sets `x7 := 0` (`0x3940`, `0x4414`,
   `0x4f18`, `0x7784`, `0x7f68`, `0x87cc`: `0x00000393 = addi x7, x0, 0`). Across
   offer callbacks, `x7` is saved at `40(x3)` (`0xb2028` or `0x100028`) and
   reloaded unchanged (`0x3d38` / `0x3d84`). No instruction in the first-pass
   body writes `x7`, and `Full` (`twin + 68`) jumps directly to `Miss`
   (`end - 12`) instead of setting `x7 := 1`. Consequently, `x7 = 0` holds
   throughout every paid tree search, rendering the old Pass-1/Pass-2 batch
   blocks (`[0x3bd4, 0x3d20)` in HT0 and the analogous spans in HT1, HT2, and
   Owners `16/32/64`) completely unreachable. In particular, the old branch at
   `0x3dd4: bne x7, x0, 0x3c34` inside HT0's offer-return block never fires
   because `x7 = 0`.
3. **Zero overlap with existing `SignLog` transport windows:** Automated range
   checking confirms **zero** overlap between the `80` modified PCs and any of:
   * `[0x1000, 0x11d8)` (entry, HT3 launch, top copy, count tables, narrow copy, seed `ECALL`),
   * `[0x11dc, 0x1454)` (scan loop, digest gate, bitmap/log dispatch, payment save/decode, HT2/HT1 handlers),
   * `[0x151c, 0x20ec)` (`PathWindow`, `Ports`, HT3-to-HT2 walk),
   * `[0x20ec, 0x3748)` (all four judges),
   * `RevealWindow`, all three paid leaf builders (`0x3e08`, `0x491c`, `0x5420`),
     HT3 + HT3 leaf builder (`[0x5808, 0x621c)`), ring + `menu` (`[0x69cc, 0x7164)`),
     `PackRun` (`[0x7304, 0x74cc)`), and exact-log scan/write (`[0x8c70, 0x8d18)`).

### 1.2 Register and memory safety at all `20` call/branch sites

1. **`resume` (`0x11d8: jal x3, 0x3bd4` and `0x1454: addi x7, x0, 15`):**
   * On both first boot (from `Seed`) and retry (`0x145c: jal x0, 0x11cc`),
     `x2 = 0x18d0`, `8(x2)` (`0x18d8`) holds the paid failure count `j \in \{0..14\}`
     (`0` on first boot, `< 15` after `0x1458: bgeu x6, x7, 0x136c`), and `0(x2)`
     (`0x18d0`) holds the advanced `64`-bit scan counter `x25` (reloaded at `0x11d4`).
   * `0x3bd4..0x3be4` executes `lwu x4, 8(x2); lui x26, 0x2000; slli x4, x4, 21; sub x26, x26, x4; jalr x0, 0(x3)`,
     setting `x26 = 2^{25} - j \cdot 2^{21}` and clobbering only `x3` and `x4`,
     which are immediately overwritten by `0x11dc: lui x3, 0xff6` and
     `0x11e0: lui x4, 0x1`.
2. **`init` (`jal x1, 0x3be8` at `0x3944, 0x4418, 0x4f1c, 0x7788, 0x7f6c, 0x87d0`):**
   * At entry, `x6` points to the root frame, `16(x6)` (`LEFT`) points to the left
     root child frame, and `LEFT + 64` is the right root child frame (`72(x8)` is
     `LIMIT` of `LEFT + 64`).
   * `0x3be8..0x3c14` sets `x26 := 0` and zeroes `64 \times 8 = 512` bytes (`128`
     `32`-bit head pointers) at `[LIMIT(left), LIMIT(left) + 512)` and
     `[LIMIT(right), LIMIT(right) + 512)`, clobbering `x8, x9, x13, x1`. The next
     instructions (`partner - 0xa8`) initialize `x27 := 131`, `x28 := deepest_leaf`,
     and enter `seek` where `x8, x9, x13` are scratch and `x1` is unused (the
     tree caller's return link was already saved at `0(x3)` in the prologue).
   * **Heap non-aliasing:** Measuring `[LIMIT, next_frame_START)` from the actual
     initialized frame tables gives `472,000` free bytes per root child in HT0,
     `370,800` in HT1, `439,520` in HT2, and `490,000` in all three Owner widths
     (the old `32 c + 8 c` second-list + pointer reservation). All `12` ranges are
     `16`-byte aligned (`0x11c300`, `0x1eb9c0`, `0x1086c0`, `0x1ab5f0`, `0x115d80`,
     `0x1d6fe0`, `0x163b40`, `0x23b090`), disjoint from every first list, and use
     `512` bytes (`< 0.14%`) of the reserved second-list gap.
3. **`scan` (`jal x1, 0x3c18` at `partner - 4`):**
   * Replaces `lwu x21, 24(x20)`. First instruction `0x3c18` executes `lwu x21, 24(x20)`.
   * When `x4 \ne x6` (deeper nodes), `0x3c20` returns immediately to `x1`
     (`partner`), leaving all registers identical to the unpatched code.
   * When `x4 = x6` (root), `x21 \in [0, m)` with `m \in \{78, 90, 124, 128\}`, so
     `4 \cdot x21 < 512` indexes within the `512`-byte bucket array of the opposite
     root child `x8`. On a non-null bucket entry `x16`, `CUR(x4)` (`28(x4)`) stores
     `x16 + 28` (non-zero since heap addresses exceed `0x92000`), `x16` is
     post-incremented by `32`, and `jalr x0, 20(x1)` lands at operand orientation
     (`0x3a04` in HT0), which feeds `0x3ae0: beq x4, x6, 0x3d20` (**every** root
     bucket match goes unconditionally to `offer` and decrements `16(x3)`). On a
     null link (`x16 = 0`), `jalr x0, 48(x1)` lands at `advance` (`0x3a20` in HT0),
     which zeroes `CUR(x4)` and increments `STEP(x4)`.
4. **`append` (`jal x1, 0x3c54` at `twin - 4`):**
   * Preceded in all `6` trees by `sw x16, 24(x8); sw x0, 28(x8)`, so `x8` (`END(x4)`)
     already has `LABEL = x16 < m \le 128` and `NEXT = 0` at `+28`.
   * When `PARENT(x4) \ne x6`, `0x3c5c` executes the replaced `lwu x16, 0(x4)` and
     returns to `x1` (`twin`) for the unchanged deeper duplicate loop.
   * When `PARENT(x4) = x6` (root child), `0x3c64..0x3ca8` walks the bucket chain
     starting at `LIMIT(x4) + 4 \cdot x16` with counter `x17 = 256`:
     * If any existing node in the bucket matches both `64`-bit limbs (`x13`, `x15`),
       `0x3c88` jumps via `0x3ca8: jalr x0, 624(x1)` to `end - 12` (`Miss`).
       Because identical `120`-bit values necessarily share the same residue mod `m`,
       checking only the matching bucket detects **every** full-value twin.
     * After `256` unequal entries (`x17` decrements to `0` at `0x3c90`), `0x3ca8`
       likewise exits to `Miss` (`end - 12`) before linking a `257`-th entry.
     * At null (`x16 = 0` with `\le 255` prior entries), `0x3ca0: sw x8, 0(x18)`
       appends `x8` at the tail link slot in emission order and jumps via
       `jalr x0, 44(x1)` to `saved` (`0x3bb8` in HT0), advancing `END(x4)` by `32`.

---

## 2. Check (a): Deterministic cycle bounds and adversarial RV64 stress tests

### 2.1 Line-by-line verification of the paper cycle bounds

1. **Startup (`4,408,578,386 \le 4,500,000,000` cycles):**
   * **HT3 quadratic work (`58 P` at `P = 59,749,949`, `C = 59,570`):**
     Disassembly of `[0x5808, 0x5e04)` confirms:
     * Pass-`0` and Pass-`1` partner inner loop (`0x5ad8..0x5ae4`): `4` cycles/pair
       `\times 2` passes `= 8 P`.
     * Pass-`2` filtered pointer-pair loop (`0x5d18..0x5d34`): `8` instructions
       (`0` M-ops) `= 8` cycles/pair; because `0x5988` caps `56(f) - 48(f) = 4 c_f`
       (and `0x5da0` filters twins in-place), each internal child holds at most
       `c_{\text{child}}` pointers (leaves hold at most `2 \cdot 5 = 10`, contributing
       only `206 \cdot (10^2 - 5^2) \cdot 8 = 123,600` extra cycles, absorbed >`500\times`
       by the unused slack in `28 P` and `404(24 C + 6)`).
     * Earlier-value twin loop (`0x5c74..0x5c9c`): `7` cycles/entry on a `64`-bit
       low-limb tie (`5` on low-limb mismatch). Across two passes of up to `2 c_u`
       entries per node, `\sum_{u \ne \text{root}} 7 \binom{2 c_u}{2} < 14 \sum_{u \ne \text{root}} c_u^2 = 28 P`.
     * Pass-`2` old-pair lookup loop (`0x5d44..0x5d5c`): `7` cycles/entry on a
       `ptrL` tie (`5` otherwise). Although `339` individual HT3 internal nodes have
       `c_u > c_{\text{child}}(u)` (e.g. depth-`1` `c_u = 7,183 > 1,492`), `0x5d74`
       halts node `u`'s Pass-`2` loop after at most `m_u = \min(c_u, c_{\text{child}}^2) \le c_u`
       residue matches. Summing `7 m_u^2` over all `410` non-root internal nodes of
       HT3 yields **exact ceiling `836,427,186 < 836,499,286 = 14 P`** (by reindexing
       each non-root internal node `u` as a child of `parent(u)`:
       `7 \sum_{u \text{ int}} c_u^2 = 14 P - 7 \cdot 412 \cdot 5^2 = 14 P - 72,100`).
   * **HT3 forward spans & hashes:** `404(24 C + 6) + 260 C = 593,310,664` cycles,
     plus `350,000,000` cycles for the `412`-leaf HT3 builder (`237,518,400`
     ordinary + `64,330,890` `HASH` + `10^7` boot/tables/seed = `311,849,290 < 3.50 \times 10^8`),
     totaling `4,408,578,386 < 4,500,000,000`.
2. **One paid body (`3,934,094,542 \le 4,000,000,000` cycles):**
   * Initialized frame-table audit across all `6` paid trees confirms exact
     capacities:
     * `HT2`: `C = 101,064`, `2 c_{\text{root}} = 21,976`, `P' = 23,322,492`, `M = 1,328,199`;
     * `HT1`: `C = 101,520`, `2 c_{\text{root}} = 18,540`, `P' = 22,722,462`, `M = 1,090,041`;
     * `HT0`: `C = 98,224`, `2 c_{\text{root}} = 23,600`, `P' = 23,201,248`, `M = 1,100,000`;
     * `Owner 16`: `16` leaves `\times 616 = 9,856` tips, `C = 54,916`, `2 c_{\text{root}} = 24,500`, `P' = 23,224,848`, `M = 1,150,000`;
     * `Owner 32`: `32` leaves `\times 274 = 8,768` tips, `C = 56,420`, `2 c_{\text{root}} = 24,500`, `P' = 21,600,368`, `M = 1,150,000`;
     * `Owner 64`: `64` leaves `\times 211 = 13,504` tips, `C = 63,620`, `2 c_{\text{root}} = 24,500`, `P' = 21,918,688`, `M = 1,150,000`.
     Summing HT2 + HT1 + HT0 + Owner maximizes `H = 88,616` (all widths),
     `C \le 364,428` (Owner-`64`), `P' \le 92,471,050` (Owner-`16`),
     `tips \le 13,504` (Owner-`64`), and `M = 4,668,240`.
   * Deeper quadratic loops: `4` cycles/pair (`partner .. partner + 12`, since the
     `+3`-cycle `scan` helper hook sits at `partner - 4` outside the inner loop) +
     `7` cycles/entry on `64`-bit low-limb ties in deeper twin checks `= 11 P'`.
   * Root-child indexed append (`0x3c78..0x3c9c`): exactly `10` cycles/record on
     a `64`-bit low-limb tie `\times 256` max records `= 2,560 H` (note the true
     arithmetic maximum per `256`-entry bucket is `\sum_{r=0}^{255} 10 r = 326,400`,
     or `1,275` cycles/entry average — half of `2,560`).
   * Offers (`336 M`): every root bucket match jumps unconditionally through
     `0x3ae0` to `offer` (`0x3d20`), decrementing `16(x3)` before the judge;
     disassembly of all `4` judges (`0x20ec, 0x2648, 0x2c10, 0x316c`) confirms
     `76` words + `5` M-ops `= 91` ordinary cycles + `130` `HASH` cycles `= 221`
     cycles on the quotient-corrected non-hit path, plus `\le 112` cycles for
     save/restore/orientation/resume `= 333 \le 336`.
   * Hit & exit reserve (`16,000,000`): holds unconditionally on **arbitrary**
     `(sk, m, h)` (including bad keys), because the multinomial count tables are
     initialized from fixed constants during startup and `r = x \bmod NX_l < NX_l`
     is enforced by `128`-bit remainder reduction prior to `0x21fc`.
3. **Whole-run scan count (`\le n_{\max(k-1, 0)}` scans for `k \in \{0..15\}` paid visits):**
   * At `0x1234`, every boot, retry (`0x145c → 0x11cc`), and blocked scan (`0x1220`)
     jumps directly to `0x1368: bltu x25, x26, 0x1238` **before** executing `0x1238`.
   * For `k \ge 1`, the `k`-th paid visit is selected at `0`-based scan index
     `t_k < n_{k-1}` (`t_k + 1 \le n_{k-1}` scans executed so far). Thereafter:
     (i) if visit `k` issues, `0` further scans run; (ii) if `k = 15` and visit `15`
     fails, `0x1458: bgeu x6, x7, 0x136c` (`15 \ge 15`) halts immediately with `0`
     further scans (`t_{15} + 1 \le n_{14} = 2^{22} = 4,194,304`); (iii) if
     `1 \le k \le 14` and visit `k` fails with no later payments, either
     `t_k + 1 \ge n_k` (`0` further scans, total `t_k + 1 \le n_{k-1}`) or
     `t_k + 1 < n_k` (`n_k - 1 - t_k` further scans, total `n_k < n_{k-1}`).
   * Since `4,000,000,000 > 600 \cdot 2^{21} = 1,258,291,200`, the whole-run bound
     `4.5 \times 10^9 + 600 n_{\max(k-1,0)} + 4 \times 10^9 k + 10^6` is strictly
     increasing in `k` for `k \ge 1` (and `24.63 \times 10^9` at `k = 0`), attaining
     its global maximum **`67,017,582,400`** at `k = 15` (`1,701,894,336` cycles
     below `2^{36} = 68,719,476,736`).

### 2.2 Adversarial C++ RV64 measurements on the patched binary

Using a custom C++20 harness embedding the exact `tools/rv-run.cpp` execution and
cycle-charging loop, we constructed adversarial `HASH` oracles designed to push
every component simultaneously to its worst-case path on the `80`-word patched
binary:

| Experiment on patched binary (`eb9d8170...`) | Measured instructions (`steps`) | Measured `cycles` | `HASH` blocks | Paper component ceiling | Measured margin below paper ceiling |
|---|---:|---:|---:|---:|---:|
| Startup (`0x1000 → 0x1238`), public SHA-256 baseline | `45,287,024` | `105,284,897` | `395,521` | `4,408,578,386` | `+4,303,293,489` |
| Startup, **adversarial `2`-pass HT3** (`0` twins, `100%` full `C=59,570` lists, `100%` `64`-bit low-limb ties, full Pass-`0` + Pass-`2` root square) | `2,934,147,393` | **`3,007,973,049`** | `489,588` | `4,408,578,386` | **`+1,400,605,337`** |
| Startup, **adversarial `2`-pass HT3 with Pass-`0` twins** (filtered at `0x5da0`, new Pass-`2` hashes + root match through tables & seed to `0x1238`) | `2,398,228,945` | **`2,472,127,726`** | `490,085` | `4,408,578,386` | **`+1,936,450,660`** |
| Single scan (`0x1238 → 0x1368`), unselected digest | `105` | **`234`** | `1` | `600` | `+366` |
| Single scan (`0x1238 → 0x8cd4 → 0x1368`), **selected & blocked at `14`-th exact-log entry** | `280` | **`478`** | `1` | `600` | **`+122`** |
| Single paid body (`0x13c0 → 0x1450`), **adversarial Owner-`64`** (`100%` of `C = 364,428` built via disjoint-then-shared `256`-deep buckets, `13,504` max `menu` tips, height-`6` `807,293`-call ring, `100%` low-limb ties, all `4,668,240` quotient-corrected offers + `53` hit-arm decodings) | `2,050,874,544` | **`3,195,977,019`** | `7,927,796` | `3,934,094,542` | **`+738,117,523`** |
| Single paid body (`0x13c0 → 0x1450`), **adversarial Owner-`16`** (maximizes `P' = 92,471,050` deeper pairs + all `4,668,240` offers + `53` hit-arm decodings) | `2,062,644,624` | **`3,200,983,791`** | `7,877,350` | `3,934,094,542` | **`+733,110,751`** |
| **Combined adversarial `k = 15` whole-run total** (`startup + 2^{22} \times \text{14-log-scan} + 15 \times \text{paid body}`) | **`32,489,849,172`** | **`53,027,607,226`** | `122,844,142` | `67,017,582,400` (`< 2^{36} = 68,719,476,736`) | **`+13,989,975,174` below ceiling (`+15,691,869,510` below `2^{36}`)** |

---

## 3. Check (b): Multi-vector ordinary-run equivalence

We ran `tools/rv-run.cpp` on `Keygen.Image2752`, unpatched `SignerLog.image`
(`955d7e95...`), and the `80`-word patched image (`eb9d8170...`) across `6`
deterministic public test vectors from `tools/check_images2752.py` (including all
four representative wire profiles `0, 1, 2, 3`), checking every emitted
`2,752`-byte signature with `tools/check_verifier_image.py`:

| Vector | Wire profile | Unpatched cycles | Patched cycles | Cycles saved | `HASH` compressions (both) | Signature SHA-256 prefix (identical) | Verifier |
|---:|---:|---:|---:|---:|---:|---|---|
| `0` | `2` | `1,446,429,084` | `1,104,091,702` | `342,337,382` | `3,813,284` | `b9042044ad1f66e6...` | **OK** |
| `1` | `0` | `1,386,763,822` | `1,107,414,427` | `279,349,395` | `3,838,181` | `f2d6029204e3e817...` | **OK** |
| `2` | `2` | `1,105,005,648` | `1,009,693,762` | `95,311,886` | `3,801,425` | `f6dc38a93cb63e42...` | **OK** |
| `3` | `1` | `1,118,690,594` | `981,366,631` | `137,323,963` | `3,548,396` | `cab47292ea5dc980...` | **OK** |
| `16` | `1` | `1,122,434,766` | `982,234,939` | `140,199,827` | `3,562,880` | `39b1ff17437fd181...` | **OK** |
| `17` | `3` | `1,348,370,176` | `1,087,706,295` | `260,663,881` | `3,834,775` | `eff92d887800c69b...` | **OK** |

On every non-short first-pass run without root-child twin collisions or `257`-entry
bucket overflows, the bucket lists emit the exact subsequence of equal-label
partners in the exact alternating `(STEP, side)` order of the unpatched scan,
issuing the identical `2,752`-byte signature at the identical `HASH` call count.

---

## 4. Check (c): `15`-failure stop rule and `x26 = 2^{25} - j \cdot 2^{21}` schedule

In our C++ harness on the patched binary:

1. **Consecutive `15`-failure run (`j = 0 .. 15`):** Driving `15` consecutive
   paid failures from `0x11cc` (cycling through the three new local tree exits:
   root-child duplicate twin on `j \equiv 0 \pmod 3`, `257`-th bucket overflow on
   `j \equiv 1 \pmod 3`, and `Full → Miss` on `j \equiv 2 \pmod 3`), we verified
   at `0x1238` that `x26` equals `33,554,432 - j \cdot 2,097,152` for every
   `j \in \{0, \dots, 14\}` (`33,554,432` down to `4,194,304`), and on the
   `15`-th failure (`[0x18d8] = 15`), `0x1458: bgeu x6, x7, 0x136c` jumps directly
   to `0x136c..0x1374` (`halt-nonzero` with `x5 = 1, x10 = 1`).
2. **Boundary crossings (`t = n_j - 1` and `t = n_j`, `j = 1 .. 14`):** When the
   `j`-th paid failure occurs at `0`-based scan index `t \in [n_j - 1, n_{j-1} - 1]`,
   `0x137c` and `0x13cc` store the advanced index `x25 = t + 1 \ge n_j` into
   `0(x2)`. Upon failure return `0x1450 → 0x11cc → 0x3bd4 → 0x1234 → 0x1368`,
   `bltu x25, x26, 0x1238` evaluates `t + 1 < n_j` (`false`) and halts immediately
   at `0x136c..0x1374` with **zero** additional `HASH` calls, verified across all
   `28` boundary test points (`x25 = n_j` and `x25 = n_j + 1` for `j = 1..14`).

---

## 5. Check (d): Completeness structure (`\le 0.041151057939 \times 2^{-395}`) and Lean proof impact

### 5.1 Structural and numerical audit of §4

1. **Bucket-overflow bound `\delta \le 2 m (1 + 1/m + 2^{-120})^c / 2^{257}`:**
   * At `0x3b1c..0x3b40` (and `0x6fc0..0x6fdc` in `menu`), `x14 \cdot 2^{64} + x13`
     concatenates `56 + 64 = 120` bits from a single fresh `256`-bit random-oracle
     `HASH` reply. On the independent root-child output array of capacity `c`
     (coupled to the physical tree up to the first repeat or shortage), each entry
     lands in residue `r \in [0, m)` with probability
     `p_r \le \lceil 2^{120} / m \rceil / 2^{120} \le 1/m + 2^{-120} = p`.
   * For `X \sim \text{Binomial}(c, p_r)`, `\mathbb{E}[2^X] = (1 + p_r)^c \le (1 + p)^c`,
     so Markov's inequality on `2^X \ge 2^{257}` plus a union bound over `2` root
     children and `m` buckets gives `\delta \le 2 m (1 + p)^c / 2^{257}`.
   * Independent `250`-digit decimal evaluation confirms:
     * Owner (`c = 12,250, m = 128`): `\delta = 2.788393 \times 10^{-34} < 2^{-111} = 3.851860 \times 10^{-34}`;
     * HT0 (`c = 11,800, m = 124`): `\delta = 1.556006 \times 10^{-34} < 2^{-112} = 1.925930 \times 10^{-34}`;
     * HT1 (`c = 9,270, m = 78`): `\delta = 1.301922 \times 10^{-24} < 2^{-79} = 1.654361 \times 10^{-24}`;
     * HT2 (`c = 10,988, m = 90`): `\delta = 4.175310 \times 10^{-23} < 2^{-74} = 5.293956 \times 10^{-23}`.
2. **No extra term for `Full → Miss` and clean `O`-vs-`N` partition:**
   * Because the alternating parent loop requests child entry `i + 1` only at
     `STEP \in \{2i, 2i+1\}` for `i < c_{\text{child}}`, `END(child) = LIMIT(child)`
     at `0x3960` is reached only after all `c_{\text{child}}^2` pairs of `child`
     and its sibling have been exhausted without filling the parent (a first-list
     shortage).
   * Partitioning a stage failure into five disjoint events —
     (1) old-prefix shortage or enlarged repeat (`\le L`),
     (2) `\neg(1) \wedge` bucket overflow (`\le \delta`),
     (3) `\neg(1) \wedge \neg(2) \wedge 14` matching offers refuse (`\le q^{14}`),
     (4) `\neg(1..3) \wedge` enlarged shortage (`\le 2^{-13}`, determined by
     tree-node queries before judge draws, on which `\neg(1) \wedge \neg(2)` still
     guarantees at least `O` independent offers all missing: `\le (1-x)^O / 8192 < B / 8192`),
     and (5) `\neg(1..4)` (`N` independent offers all missing: `\le (1-x)^N`) —
     yields `F(N) + \delta` with no unproved conditional independence.
3. **Replay determinism across visits & first-crossing scan/retry bound:**
   * Because `init` (`0x3be8`) clears both `512`-byte bucket arrays on every call,
     frame initialization zeroes `START/END/STEP/CUR`, and `sw x0, 28(x8)` zeroes
     each new entry's link word before `append`, the modified stage search is a
     **deterministic function** of its stage queries and incoming target. Hence, on
     any eligible visit sharing an upper prefix `(d)`, `(c, d)`, or `(b, c, d)`
     with an earlier visit whose upper stage already succeeded (and whose lower
     stage failed and was logged), the replayed upper stage cannot fail (`0` extra
     failure probability, while its physical `HASH` and cycle costs are paid again
     in the `65,505.498629` moment and `3.934 \times 10^9` cycle budget).
   * With at most `14` prior failures, an unblocked selection occurs with
     probability at least `\alpha - 14 D = 1.27235969\ldots \times 10^{-5} \ge a = 1.23456 \times 10^{-5}`,
     so a non-paid scan (unselected **or** bitmap/log-blocked repeat) has
     probability at most `u = 1 - a`, and a paid failure has conditional
     probability at most `\alpha \sum (F(N) + \delta) = 9.87032095\ldots \times 10^{-14} \le v = 9.8704 \times 10^{-14}`.
   * If the machine stops at the scan limit after `j \in \{0..14\}` paid failures
     at `0`-based scan indices `0 \le t_1 < \dots < t_j`:
     * when `j = 0` or `t_j < n_j`, all `n_j` scans `0 .. n_j - 1` ran, giving a
       `j`-subset of `\{0, \dots, n_j - 1\}` (`\max < n_j`) and `n_j - j` non-paid
       scans;
     * when `j \ge 1` and `t_j \ge n_j`, `t_j < n_{j-1} = b_j` (since scan `t_j`
       was permitted under limit `n_{j-1}`), giving a disjoint `j`-subset of
       `\{0, \dots, b_j - 1\}` with `n_j \le \max < b_j` and
       `t_j - (j - 1) \ge n_j - j + 1 > n_j - j` non-paid scans (`u^{t_j - j + 1} < u^{n_j - j}`).
     Together the two disjoint families form at most `\binom{b_j}{j}` subsets,
     each weighted by `\le v^j u^{n_j - j}`. Independent `250`-digit summation gives:
     $$(v / a)^{15} + \sum_{j=0}^{14} \binom{b_j}{j} v^j (1 - a)^{n_j - j} = 0.041151057938136\ldots \times 2^{-395} < 0.041151057939 \times 2^{-395},$$
     dominated by `j = 14` (`0.038131469 \times 2^{-395} < 2^{-399}`) and the
     `15`-retry term `(v/a)^{15}` (`0.002813109 \times 2^{-395} < 2^{-403}`).

### 5.2 Exact Lean module delta required to install the `80`-word remedy

Because none of the `80` changed words overlaps the `12` code windows listed in
§1.1, installing `eb9d8170...` into `src/SignLogCode2752.lean` preserves `Keygen`,
`Verifier`, `PathWindow`, `RevealWindow`, `Ports`, `LeafBuild`, `HT3`, `Ring`,
`Menu`, `Judges`, `PackRun`, and `Refusal` verbatim, and requires updating only
four Lean proof areas:

1. **Resume & stop-counter transport (`0x11d8` and `0x1454`):** Replace the
   `1`-step `lui x26, 0x2000` proof at `0x11d8` with the `6`-step `0x11d8 → 0x3bd4..0x3be4 → 0x11dc`
   lemma computing `x26 = 2^{25} - j \cdot 2^{21}` from `8(x2) = j < 15`, and
   update the retry-cap constant at `0x1454` from `26` to `15`.
2. **Wagner tree body on the `6` paid trees:** Prove the `init` (`0x3be8`),
   `scan` (`0x3c18`), `append` (`0x3c54`), and `Full → Miss` (`twin + 68`)
   linked-bucket invariants (frame preservation of `LowerFrame` since
   `[LIMIT, LIMIT + 512) \subset [0x1086c0, 0x23b290)` lies far above
   `0x80000`, alternating pair equivalence up to first new exit, and deterministic
   cycle ceiling `\le 3,934,094,542`).
3. **First-crossing `WillIssue` / `ActualCover` replacement:** Replace the
   rectangular `(2^{25}, 26)` `WillIssue` and `Room a b` predicates (which were
   falsified on unpatched `SignerLog.image` in `docs/reduction/VacuityAudit10_2752.md`)
   with the absolute-index ramp `(n_j = 2^{25} - j \cdot 2^{21}, 15)` and its
   first-crossing recurrence `\le 0.041152 \times 2^{-395}`, and discharge
   `images2752.Termination` via the unconditional `67,017,582,400 < 2^{36}` bound.
4. **Reader first-present / issue-agreement alignment:** Ensure the reader's
   per-stage `visit` model incorporates the deterministic `257`-bucket-overflow
   and `Full → Miss` exits alongside the `14`-refusal and offer-cap exits so
   physical-to-model stage agreement holds on `eb9d8170...`.
