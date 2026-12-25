# Field-by-Field Reconstruction of the 2,752-Byte (`22,016`-Bit) Signature Layout

**Status.** A math worker's reconstruction of the 2,752-byte layout from the archived 2,753 layout, the candidate's parameters and the cap modules on main. The arithmetic has been recomputed independently from the table below for all four short-branch cases: low block 20,392 bits exactly, high product at most 256^203, total 22,015.97697 bits, remainder field 94,193,587. What has not been checked by a second reader is the field list itself (that these 180 fields with these radices are what a 2,752 signer and verifier must exchange), and nothing in Lean states a wire at 2,752. Note the difference from the 2,754 wire on main: there each layer's carry is divided out of its leaf sibling; here the four carries are folded into the top remainder and the leaf siblings travel whole, so the packing code differs, not only its constants.

This note reconstructs all `180` fields and radices of the `2,752`-byte candidate signature (`K = 5713`, `T = 75723`, hypertree digit sums `435, 396, 434, 397`, leaf calls `1, 2, 2, 1`, verification plan mask `6`), compares it with the `2,755` / `2,754` wire modules on `main` (`src/Wire131.lean`, `src/Alias29Wire.lean`, `src/Uniform2754ImagesSize.lean`) and the `2,753` frozen layout (`docs/archive/Uniform2753Frozen.md`), and verifies the exact bit count and spare margin.

---

## 1. Direct Answers

1. **Why the `2,755` / `2,754` carry-leaf fields on `main` are `~1` bit short at layers `0` and `3`:**  
   In `src/Alias29Wire.lean:25-30` and `src/Uniform2754ImagesSize.lean:20-26`, all four hypertree layers double their leaf hash (`119` low bits, range $131 \cdot 2^{119}$), and each layer's carry $t_l < \text{CT}_l$ is divided out of that layer's leaf sibling and rounded up to a $2^{104}$ low strip (`79 · 2^104` at even layers, `78 · 2^104` at odd layers):
   $$54398 \cdot 79 \cdot 2^{104} \ge 131 \cdot 2^{119}, \qquad 55304 \cdot 78 \cdot 2^{104} \ge 131 \cdot 2^{119}.$$
   For single-call `120`-bit leaves ($131 \cdot 2^{120}$), those $2^{104}$-aligned caps fall short by **`0.998376` bits** at layer `0` (would need high `158`) and **`0.992925` bits** at layer `3` (would need high `156`).

2. **Does the `2,752` count include `120`-bit leaves at layers `0` and `3`, and which fields carry them?**  
   **Yes.** Every `180`-field `2,752` layout includes full `120`-bit single-call leaf siblings ($131 \cdot 2^{120}$) at layers `0` and `3` and `119`-bit double-call leaf siblings ($131 \cdot 2^{119}$) at layers `1` and `2`:
   - In the **two-tier split low/high packet codec** (`2,549` low bytes + `203` high bytes = `2,752` bytes), the four layer carries $\text{bases} = [54398, 55563, 55713, 55304]$ (`src/Uniform2752SignerTables.lean:67-71`) are **not** divided out of the leaf siblings at $2^{104}$ alignment. Instead, all four carries are folded into the implicit top quotient at **field `139`** (`remaining = 94,193,587`, `low = 1`, `high = 94,193,587`), while the four leaf siblings sit undivided in **fields `140 .. 143`**, each with a `116`-bit low strip (`low = 2^116`) and high radices **`[2096, 1048, 1048, 2096]`**:
     - **Field `140` (`HT0` leaf sibling, 1 call, `120` bits):** full radix $131 \cdot 2^{120}$ (`low = 2^116`, **`high = 2096`** $= 131 \cdot 2^4$).
     - **Field `141` (`HT1` leaf sibling, 2 calls, `119` bits):** full radix $131 \cdot 2^{119}$ (`low = 2^116`, **`high = 1048`** $= 131 \cdot 2^3$).
     - **Field `142` (`HT2` leaf sibling, 2 calls, `119` bits):** full radix $131 \cdot 2^{119}$ (`low = 2^116`, **`high = 1048`** $= 131 \cdot 2^3$).
     - **Field `143` (`HT3` leaf sibling, 1 call, `120` bits):** full radix $131 \cdot 2^{120}$ (`low = 2^116`, **`high = 2096`** $= 131 \cdot 2^4$).
   - Equivalently, in the **flat unaligned carry-quotient product** (matching `docs/archive/Uniform2753Frozen.md`: *"Use full precision for the carried remainders and public top"*), field `139` carries `limit = ⌈131 · 2^101 / (5 · 75723)⌉ = 877,208,925,319,377,476,307,426,383` and fields `140 .. 143` carry full-precision unaligned quotients $\lceil 131 \cdot 2^{w_l} / \text{CT}_l \rceil$ at $w = [120, 119, 119, 120]$.

3. **How many bits spare are there under `2,752` bytes (`22,016` bits)?**
   - At the census carries $\text{CT} = [54398, 55563, 55713, 55304]$ (`src/Uniform2752ScreenCensus.lean`, `src/Uniform2752SignerTables.lean:67-71`):
     - **Split low/high codec (`2,549` + `203` bytes):** **`22,015.9769705438` bits** (**`0.0230294562` bits spare**; low block $= 20{,}392$ bits exact, high block $= 1{,}623.9769705438 \le 1{,}624$ bits).
     - **Flat unaligned carry-quotient product:** **`22,015.9769705386` bits** (**`0.0230294614` bits spare**).
   - *(Optional `< 2^63` carry-product variant: $\prod \text{CT} = 9{,}312{,}830{,}696{,}853{,}261{,}648 \in (2^{63}, 2^{64})$; if $\text{CT}_0$ is lowered to `53,875` so $\prod \text{CT} < 2^{63}$, `remaining = 95,107,986`, total = **`22,015.9909081899` bits**, leaving **`0.0090918101` bits spare**.)*
   - *(Control check at `2,753` bytes [`T = 98791`, `CT_0 = 53125`]: the same formula gives `22,023.9934772885` bits and **`0.0065227115` bits spare** under `22,024`, matching `docs/archive/Uniform2753Frozen.md:16` to all `10` digits.)*

---

## 2. Complete 180-Field `2,752`-Byte Layout Table

A signature integer $k \in [0, 256^{2752})$ encodes $180$ nonnegative integer fields $x_0, \dots, x_{179}$ with $0 \le x_i < r_i = \ell_i \cdot h_i$ as
$$k \;=\; \text{encode}(\ell,\; x \bmod \ell) \;+\; 256^{2549} \cdot \text{encode}(h,\; \lfloor x / \ell \rfloor), \qquad \prod_{i=0}^{179} \ell_i = 2^{20392} = 256^{2549}, \quad \prod_{i=0}^{179} h_i \le 256^{203}.$$

### 2.1 Fields `0 .. 143` (Salt, 133 WOTS/Ring Marks, 5 Nonces, Top Remainder, 4 Leaf Siblings)

| Field Index | Field Description | Count | Low Radix $\ell_i$ | Low Bit Slice (`0 .. 20391`) | Full Radix $r_i = \ell_i h_i$ | High Radix $h_i$ | Source |
|:---|:---|---:|:---|:---|:---|---:|:---|
| `0` | Message salt (`92` bits) | `1` | $2^{92}$ | `0 .. 91` | $2^{92}$ | `1` | `src/HonestSaltWire.lean:16-36` |
| `1` | FTS initial mark (`H1 = 135`) | `1` | $2^{121}$ | `92 .. 212` | $135 \cdot 2^{121}$ | `135` | `src/Alt131.lean:102` |
| `2 .. 47` | `46` FTS row marks | `46` | $2^{121}$ | `213 .. 5778` | $131 \cdot 2^{121}$ | `131` | `docs/archive/Uniform2753Frozen.md:3` |
| `48 .. 68` | `21` `HT0` WOTS tips | `21` | $2^{121}$ | `5779 .. 8319` | $131 \cdot 2^{121}$ | `131` | `docs/archive/Uniform2753Frozen.md:7` |
| `69 .. 90` | `22` `HT1` WOTS tips | `22` | $2^{121}$ | `8320 .. 10981` | $131 \cdot 2^{121}$ | `131` | `docs/archive/Uniform2753Frozen.md:8` |
| `91 .. 111` | `21` `HT2` WOTS tips | `21` | $2^{121}$ | `10982 .. 13522` | $131 \cdot 2^{121}$ | `131` | `docs/archive/Uniform2753Frozen.md:9` |
| `112 .. 132` | First `21` `HT3` WOTS tips | `21` | $2^{121}$ | `13523 .. 16063` | $131 \cdot 2^{121}$ | `131` | `docs/archive/Uniform2753Frozen.md:10` |
| `133` | `22`nd `HT3` WOTS tip (byte-aligns low strip to `2,023` bytes) | `1` | $2^{120}$ | `16064 .. 16183` | $131 \cdot 2^{121}$ | `262` | $92 + 132\cdot 121 + 120 = 8 \cdot 2023$ |
| `134 .. 137` | `HT0 .. HT3` leaf nonces | `4` | $1$ | *(none)* | `[8, 3, 8, 5]` | `[8, 3, 8, 5]` | `docs/archive/Uniform2753Frozen.md:7-10` |
| `138` | FTS ring nonce | `1` | $1$ | *(none)* | `5` | `5` | `src/Uniform2754ImagesSize.lean:21` |
| `139` | Top quotient remainder $\lceil \lceil 131\cdot 2^{101}/(5\cdot 75723)\rceil / \prod \text{CT}\rceil$ | `1` | $1$ | *(none)* | `94,193,587` | `94,193,587` | `K=5713, T=75723`; `src/Uniform2752SignerTables.lean:67` |
| `140` | **`HT0` leaf sibling (`1` call, `120` bits)** | `1` | $2^{116}$ | `16184 .. 16299` | $131 \cdot 2^{120}$ | **`2,096`** | `docs/archive/Uniform2753Frozen.md:14` |
| `141` | `HT1` leaf sibling (`2` calls, `119` bits) | `1` | $2^{116}$ | `16300 .. 16415` | $131 \cdot 2^{119}$ | `1,048` | `docs/archive/Uniform2753Frozen.md:14` |
| `142` | `HT2` leaf sibling (`2` calls, `119` bits) | `1` | $2^{116}$ | `16416 .. 16531` | $131 \cdot 2^{119}$ | `1,048` | `docs/archive/Uniform2753Frozen.md:14` |
| `143` | **`HT3` leaf sibling (`1` call, `120` bits)** | `1` | $2^{116}$ | `16532 .. 16647` | $131 \cdot 2^{120}$ | **`2,096`** | `docs/archive/Uniform2753Frozen.md:14` |

### 2.2 Fields `144 .. 179` (`36` Merkle Path Quotients, Low Strip $2^{104}$ Each)

Let $a \in \{0, 1\}$ (`HT1` short depth-9 leaf, $960 \le \text{lf}_1 < 992$) and $b \in \{0, 1\}$ (`HT3` short depth-8 leaf, $312 \le \text{lf}_3 < 412$). Each path step with matching modulus $m$ has low radix $\ell_i = 2^{104}$ (`36 × 104 = 3,744` bits, `16648 .. 20391`, completing byte `2,548`), high radix $h_i = \lceil 131 \cdot 2^{16} / m \rceil = \lceil 8{,}585{,}216 / m \rceil$, and full radix $r_i = h_i \cdot 2^{104}$:

| Path Group (leaf $\to$ root) | Count | Moduli $m$ (`pathMods_2752 a b`) | High Radices $h_i = \lceil 8{,}585{,}216 / m \rceil$ | Source |
|:---|---:|:---|:---|:---|
| FTS owner sibling + climb | $4 + a + b$ | `[256]` + last $3+a+b$ of `[16, 16, 512, 512, 128]` | `[33536]` + last $3+a+b$ of `[536576, 536576, 16768, 16768, 67072]` | `src/Uniform2754Shortage.lean:45-49` |
| `HT0` climb | `8` | `[16, 16, 32, 128, 128, 512, 512, 124]` | `[536576, 536576, 268288, 67072, 67072, 16768, 16768, 69236]` | `src/Uniform2752CapsHT0.lean:14-37` |
| `HT1` climb | $9 - a$ | `[1]` + last $8-a$ of `[16, 17, 32, 131, 256, 512, 512, 78]` | `[8585216]` + last $8-a$ of `[536576, 505013, 268288, 65536, 33536, 16768, 16768, 110067]` | `src/Uniform2752CapsHT1.lean:14-37` |
| `HT2` climb | `8` | `[8, 32, 32, 120, 128, 512, 512, 90]` | `[1073152, 268288, 268288, 71544, 67072, 16768, 16768, 95392]` | `src/Uniform2752CapsHT2.lean:14-37` |
| `HT3` climb (below $2^{19}$ top join) | $7 - b$ | `[1]` + last $6-b$ of `[16, 16, 32, 56, 128, 256]` | `[8585216]` + last $6-b$ of `[536576, 536576, 268288, 153308, 67072, 33536]` | `docs/archive/Uniform2753Frozen.md:10` |

Flipping $a$ or $b$ moves one modulus `16` (`h = 536,576`) between `HT1`/`HT3` and the FTS climb, so the multiset of all `36` path radices — and hence $\prod_{i=0}^{179} r_i$ and $\prod_{i=0}^{179} h_i$ — is **identical across all four $(a, b) \in \{0, 1\}^2$**. All `180` fields are accounted for with zero unsourced entries.

---

## 3. Summary of Exact Bit Budgets

| Layout / Variant | Low Block Bits | High Block Bits | Total Bits | Target Cap | Spare Bits |
|:---|---:|---:|---:|---:|---:|
| `2,753` control (`T = 98791`, `CT_0 = 53125`) | `20,392.00000000` | `1,631.99347729` | `22,023.99347729` | `22,024` (`2,753` B) | **`+0.00652271`** |
| **`2,752` candidate (`K = 5713, T = 75723, CT_0 = 54398`) — Split Low/High** | **`20,392.00000000`** | **`1,623.97697054`** | **`22,015.97697054`** | **`22,016` (`2,752` B)** | **`+0.02302946`** |
| `2,752` candidate (`CT_0 = 54398`) — Flat unaligned carry quotients | — | — | `22,015.97697054` | `22,016` (`2,752` B) | **`+0.02302946`** |
| `2,752` candidate (`CT_0 = 53875`, keeping $\prod \text{CT} < 2^{63}$) | `20,392.00000000` | `1,623.99090819` | `22,015.99090819` | `22,016` (`2,752` B) | **`+0.00909181`** |

---

## Addendum: the carry source decides between two encodings

The layout above sends the four leaf siblings whole and folds the carries into field 139. A later note ([SignerMap2752.md](SignerMap2752.md), section 3.2) points out what that implies: the search's carry can then no longer be the sibling's remainder by the carry modulus, as in the current signer; it has to be taken from the top quotient, fixed at the start of the attempt. The same note gives a second encoding that keeps the current carry (remainder of the sibling, quotient sent): field 139 whole with a 62-bit low strip and high radix 190,214,365, and the four quotients with low strips of 101, 100, 100, 101 bits and high radices 1263, 1237, 1233, 1242. It keeps the 2,549-byte low block and totals 22,015.97888 bits (0.0211 spare; recomputed independently). Which of the two a 2,752 signer uses is open; the second changes less of the existing code and of the proved search contract's premises.

