# What an accepted 2,752-byte buffer fixes

Paper argument for [the verifier part of 2.2.4](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/docs/CHECKLIST.md#L381-L387).
Unrefereed. The finite arithmetic and selected instruction words are
reproducible below. The machine argument here is by inspection of
the source at `99cd7236450b45383ed40e8c3a66927019e899d1`.
The links to the five `VerifierImage` files use
`a79f9bf3decd5dab07cc7c28ba75c47ad100b571`.
Those five files are byte-identical at both revisions
(§6.1). There is no new Lean build.

## 1. Two statements to use in descent

Use [this image](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImage2752.lean#L13-L39), the same hash
answers throughout the comparison, and the actual little-endian input
`(m, pk, b)`. Write `t = b mod 2^92` and `A = h (msg t m)`. Identify fixed-width
words and byte strings with their unsigned integers in formulas.
Divisions of nonnegative integers below round down.

**Read.** A successful exit forces `Digest.good A`. With the resulting
packet and token and the profile `k` of its place, there is a unique
`s : Sig2752 k` with `Wire.unpack k b = some s` and `Wire.pack s = b`.
On entry to `ring` at PC 6496 the salt is field 0 of `s`.
The fixed and path tables hold fields 1 through 179 of `s`
with their moduli. With the four indices of §2.1, the words
starting at 4320 in increasing address order are

    p, lf0, lf1, lf2, lf3, route, o, d, token, k
    p = lf0 + 2^9 lf1 + 2^19 lf2 + 2^28 lf3,
    d = 4 + [lf1 ≥ 960] + [lf3 ≥ 312].

The route, owner o and 47 bytes at `[5120,5167)` are the
route, physical owner and ring digits of this same digest.
Sections 2–3 prove this from success without a validity
premise on the input bytes.

**Bind.** Suppose a continuation uses those records and the checks
in §4, in the indicated order, without changing their meaning.
From the values below one can recover *all* the bytes.

* The message, its salt and the answer to their query fix the profile.
* Take the full guard, all 46 ring marks and all 86 upper chain marks at
  the disclosed cuts. Take the five nonces, including the ring nonce.
* Take the sibling supplied on each of the 36 ordinary path edges,
  the four leaf siblings and the opposite node of the last HT3 pair,
  in the roles selected by the input position.

Thus an actual issued reply for the same message and salt agrees
byte for byte if it encodes these data in this profile. Neither the
current nodes used as residue sources nor a second execution of the
decoder are needed to recover the wire quotients. The opposite top
node also determines the token. Section 5 gives the precise remaining
link to `Digest.pick` and to a real response.

The distinction matters for the
[issued path](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/IssuedSignatures.lean#L100-L119)
and [budgeted traversal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/VerifierEvidence.lean#L14-L24).
They give acceptance on covered inputs. They do not supply the
accepted log needed to infer equality of the listed values.

## 2. Digest, coordinates and ring digits

The [digest lemma](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImage2752.lean#L56-L82) ends at
`0x1110`. For the input buffer the adjacent salt slices are bits
`[0,64)` and `[64,92)`. For occurrence or memory claims retain the
steps in that lemma's proof. In particular use
[the initial reader](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/SaltReader.lean#L46-L60),
[the call and frame](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/VerifyDigestSteps.lean#L53-L69),
[the write to 4160](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/ShrincsGolf/Riscv.lean#L178-L181)
and [the gate frame](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Alias29DigestGateInit.lean#L44-L50).
The first query is the one-block `msg t m`. The request occupies
`[4096,4160)`, the answer `[4160,4192)`. They spare both the
signature `[80,2832)` and the constant tables. An equality of two
evaluated costs alone would not give that occurrence.

The raw strip is the [low-limb reordering](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Uniform2754DrawDigest.lean#L13-L28).
[Parsed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Alias29DigestGateSteps.lean#L18-L37) sets `x16` to
the flag and `x17` to the token. The next
[branch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageCode.lean#L54-L59) is BNE `x16,x0` in
[entry](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageCode.lean#L71-L75). Falling through executes
the exit with `x5 = x10 = 1`. This fails, and running out of steps
any earlier is unfinished. Faults cannot succeed either, by
[execute](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/ShrincsGolf/Riscv.lean#L203-L223). Thus the flag is
true and the token is stored at 4384. The same reasoning applies to
every `skip` over `reject` below. In particular it applies without a
bound on how long a rejecting suffix might run.

Write `u,v,w,z` for the four little-endian 64-bit limbs of `A`. Put

```
V = v / 2^14                 W = w / 4                Z = z / 2
P = 255^6                    D = 39 · 135 · 255^3
c = (V / D) · 33546 + Z / P
q = c / 75723                token = c mod 75723
raw = u + 2^64 (v mod 2^14) + 2^78 (w mod 4) + 2^80 (z mod 2).
```

The [gate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Uniform2752DigestLayout.lean#L16-L32) tests
`V/D < 12896`, `W/P < 16773`, `Z/P < 33546` and
`c < 5713 · 75723 = 432605499`. The register interpretation follows
from [the limb identities](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Alias29DigestGateWords.lean#L16-L56)
and [the split](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Alias29DigestGateWords.lean#L90-L101).
In particular `q < 5713 = 29 · 197`.

### 2.1 Place and path length

Read [position and box](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageCode.lean#L77-L93)
with `x6 = u`, `x7 = V`, `x15 = q` and `x5 = 4096`. Successive
multiplication and addition in `x9` give

```
X = (u / 2^18 mod 128) + 128 · (V mod 39)
Y = (u / 2^25 mod 16)  +  16 · (V / 39 mod 135)
I = X + 4992 · (Y + 2160 · (q mod 29)).
```

All partial sums and products for this index are below
`4992 · 2160 · 29 = 312698880`, apart from constants used as
bounds. The three unsigned comparisons and the selected box give
[point I](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Alias29Map.lean#L46-L61). Subtract the starting
offset, divide by the multiplicity, then divide by the width to get
column remainder and row quotient. Add the indicated origins.

| k | Start | Width × height | Origin | Multiplicity |
|---|---:|---|---|---:|
| 0 | 0 | 960 × 312 | (0,0) | 745 |
| 1 | 223142400 | 32 × 312 | (960,0) | 820 |
| 2 | 231329280 | 960 × 100 | (0,312) | 820 |
| 3 | 310049280 | 32 × 100 | (960,312) | 828 |

Hence `lf0 = u mod 512`, `lf2 = u / 512 mod 512`, and `lf1,lf3`
are that column and row. With `a = [lf1 ≥ 960]`, `b' = [lf3 ≥ 312]`,
the profile stored at 4392 is `k = a + 2b'`. This is the place of
[layout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Uniform2752DigestLayout.lean#L76-L121). More explicitly, define a function on
[`Place`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Uniform2752DigestLayout.lean#L16-L18) by

    profile(x,c,y,r) = [c.val ≥ 960] + 2 [r.val ≥ 312] ∈ Fin 4.

Each indicator is at most one. The
[`packet` map](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Uniform2752DigestLayout.lean#L104-L121)
puts the two rectangle coordinates in precisely these two slots,
so `profile π.1 = k` for the packet π of this answer. This
definition and identification are on paper.
The remainder within the multiplicity, `q/29` and `W/P` are still
in the packet even though the path lengths do not use them.

### 2.2 The inherited instructions

Use the half-open old PC intervals of
[ringDigits](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageCode.lean#L95-L102).
The arithmetic check below reassembles every inherited word of these
six slices from the operations in `check_digits`. The other seven
words are the four relocated LUIs for the alphabets, two
instructions to form the address of `P` and one LD. The [data prefix](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageData.lean#L81-L101)
starts with the five [alphabet arrays](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Alias29Images.lean#L18),
at byte offsets 0, 510, 1020, 3910, 7960. The product constant is at
`8470 + 46 + 188 = 0x2200` relative to `base`.

1. In `[0x1538,0x15ec)` set x31 to 4320. The first four
   SDs at actual decimal PCs 4748 through 4760 store
   x7,x16,x13,x12, respectively lf0, lf1, lf2, lf3 at
   `4328+8l` for l=0 through 3. Here x7 is u masked by
   511, x13 is `u / 512 mod 512` from `position` and
   x16,x12 are the column and row from the chosen box.
   The shifted ORs leave p in x7 and SD at 4788 writes it
   to 4320. The two comparisons give
   `d = 6 − [lf1 < 960] − [lf3 < 312] = 4 + a + b'`.
   Offsets 40, 48, 56 hold `raw / 2^35`, `raw / 2^29 mod 2^d`
   and `d` respectively. The route concatenates 29, 14, 2 and 1
   bits, so that no bits of the two quotients above the raw strip
   enter the route. The highest of these stores ends at 4384 exclusive.
2. Start at `V / 5265` where `5265 = 39 · 135`. Two divmods by
   255 and a final remainder by 255 read the top, second and guard
   indices, exactly the three base-255 digits of `(V mod D)/5265`.
   The first two use base offsets 0 and 510. The third uses
   `8192 − 232`. Each read is an aligned unsigned halfword.
3. Put `S = (W mod P) + P · (Z mod P)`. At `0x16c8` the two
   remainders, high and low multiplication and carry produce this
   integer. The carry test compares the low sum with the low product.
   Since `S < 255^12 < 2^96`, shifting the high limb left 16 and
   inserting the upper 16 bits of the low limb gives `S / 2^48`.
   The remaining limb holds `S mod 2^48`.
4. The first five middle steps divide the high limb by 1445 and
   prepend its remainder to the 48-bit low limb. The dividend fits
   since `1445 · 2^48 ≤ 2^64`. Division of this dividend gives the
   low limb of the next quotient and the symbol index. After five
   steps the entire quotient is below `2^48`. The sixth step and
   the final three, with base 2025, need only this one limb.
   The initial bound is exactly `1445^6 · 2025^3`. The addresses
   start at 1020 and `4096 − 186` respectively.
5. The byte stores via x5=4096 fill offsets 1024 through
   1070. For a halfword h each ordinary group takes
   `h / 16^j mod 16` at increasing j=0,1,2,3. LHU loads
   the whole word, ANDI by 15 takes the low nibble, and
   each subsequent extraction first shifts right by four.
   This gives D₀–D₃ from top, D₄–D₇ from second, D₈–D₃₁
   from the six middle groups and D₃₂–D₄₃ from the three
   last groups. Guard is read **before** middle and last,
   but goes to D₄₄, D₄₅, D₄₆ at 5164, 5165, 5166.
   The values are `h mod 16, h / 16 mod 16, (h / 256) mod 32`.
   By [`validGuard`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Alias29Alphabet.lean#L6-L13) and
   [`guardOK`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Alias29Alphabet.lean#L31-L36) the bounds
   are 11, **13**, 22, so the final mask preserves the high
   byte. The other [alphabet bounds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Alias29Alphabet.lean#L15-L30)
   give per-digit maxima 7, 6, 8, 7 and group sums 8, 9,
   12, 12 respectively. Including the guard gives
   `8+9+6·12+3·12+22=147`.

Execution thus reaches the unpacker at 5856 with the input
signature, data tables, all ten words at `[4320,4400)` and
the 47 bytes at `[5120,5167)` intact. Section 3.3 accounts
for every store site.

### 2.3 Reading the same packet as the layout

Here is the arithmetic connecting the bytes to the equivalences.
For [`takeLow r n`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Alias29Decode.lean#L6-L7) use
`z ↦ (z mod r, z / r)`. Indeed `finProdFinEquiv.symm` first
gives the quotient and the remainder and `prodComm` swaps them.
Conversely `(a,b) ↦ a+r·b`. All applications below are inside
the indicated finite products.

The [parser](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Uniform2752DigestLayout.lean#L35-L51)
restricts the old
[`forward`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Uniform2754DrawDigest.lean#L33-L40) to the
smaller cutoff. Its trimming changes only the bound on c.
Thus the payload, in order, is

    raw, V mod D, c, W / P, W mod P, Z mod P.

Use only [`lo`, `topPart` and `ranks`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Uniform2754DrawLayout.lean#L20-L32)
from the old layout. The subsequent combination and token
split are those of
[the current `layout`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Uniform2752DigestLayout.lean#L91-L121).

* Splitting raw at 512, 512, 128, 16, 64 gives lf0, lf2,
  the two low parts of X and Y in §2.1, the **six-bit** head
  `raw / 2^29 mod 64` and the route `raw / 2^35`. The
  physical o uses just the low d bits of that head.
* Split `V mod D` at 39 and 135. The low parts complete X
  and Y. The remaining quotient splits at 255 twice, giving
  α, β, γ in low-to-high order. They are the top, second
  and guard indices of §2.2. Splitting c at 75723 gives the
  token and q. The [position map](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Uniform2752DigestLayout.lean#L76-L89)
  uses `q mod 29` in I and retains `q / 29`. Indeed its two
  inverse low splits combine X and Y with factors 128 and
  16, and the final inverse combines X, Y and `q mod 29`
  with factors 4992 and 2160. The rectangle computation
  then agrees with §2.1.
* The permutation `arrange` puts
  `(α,β,W mod P,Z mod P,γ)` into `RankParts`. Applying
  `ranks.symm` yields the rank
  `α + 255·(β + 255·(S + P²·γ))`, where S is the
  integer of §2.2. It lies below `255^15`. After removing
  α and β, the next nine radices have product
  `1445^6 · 2025^3 = P²`. Thus they yield precisely the
  symbols from S and leave γ. This is the order in
  [`Alphabet.positions`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Alias29Decode.lean#L20-L35).
  Each digit in §2.2 is read from the indicated halfword,
  regardless of whether two halfwords coincide.

Finally `packet` uses the column and row from this cell
between and after the two 512-way components. This puts
the four indices in the order stored at 4328 through 4352.

## 3. The unpacker on arbitrary bytes

Let `L = 256^2549`, `lo = b mod L` and `hi = b / L`. The
[descriptor rows](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageData.lean#L48-L79)
give a high radix `r`, starting bit `p`, width `w` and modulus.
For field `i` let `Hᵢ` be the product of high radices of all preceding
fields, including the implicit salt radix 1. We show that its three
stored limbs represent

```
Fᵢ = (lo / 2^p mod 2^w) + 2^w · (hi / Hᵢ mod r).                (1)
```

### 3.1 Registers and storage

This section derives (1) from the instructions. The
[descriptor theorems](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Wire2752Read.lean#L154-L182)
begin with the arithmetic expression `descRead`. They do not prove
the register or memory invariant used to obtain that expression.

[copyHigh](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageCode.lean#L104-L109) copies the 203
bytes at `[2629,2832)` to `0x6000` and supplies a final zero byte.
The 51 little-endian 32-bit limbs represent `hi`. The base `x31`
stays at `0x6000`. At the start of each field the limbs up to and
including `x11` represent `hi / Hᵢ` and every limb above it is zero.
Initial `x11 = x31 + 200`. The active span may include leading zeros.

In [divide](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageCode.lean#L111-L118) the current address
`x16` goes down by four, including the base before the final test fails.
After a prefix of high-to-low limbs has been read, the written prefix
is its quotient by `r` and `x17` its remainder. Indeed for next limb
`v'` the machine divides `x17 · 2^32 + v'`. This is less than
`r · 2^32 ≤ 2^60` by the
[radix bounds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Wire2752HighStride.lean#L56-L62).
Thus the next quotient fits the 32-bit store. Reading a lower limb
cannot touch a replaced higher limb. At the end, `x17` is exactly
the high digit in (1). The new array represents `hi / (Hᵢ · r)` by
composition of floor divisions. The code decreases `x11` by four
only for a zero top limb strictly above the base. This preserves
the invariant even if more zeros remain.

The accumulator `x26` starts at zero **for each field** and ORs the
quotient limbs just written. At the end of that field it vanishes
exactly when the new quotient is zero. It survives the low extraction
and the loop controls until the next division or the final branch.

[extract and combine](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageCode.lean#L120-L137) start
the aligned loads at `80 + 8 · (p / 64)`. For displacement `e = p mod 64`
zero, the first two words already give the window. Otherwise the low
window word is the first shifted right `e` OR the second shifted left
`64−e`. The next is formed from the second and third in the same way.
The negative variable shift count represents `64−e` in its low six
bits. All loads fit within the input. The window can include high
strip bits, but every positive width satisfies `p+w ≤ 20392`.
For width zero the low contribution vanishes independently of `p`.

* Width 0 writes the high digit followed by two zero limbs.
* Width 62 retains the low 62 bits of the first word. The high digit
  splits after its low two bits, with a zero third limb.
* For `100 ≤ w ≤ 121` the second word keeps its low `w−64` bits by
  shifting left and right `128−w`. The low part of `x17` enters
  starting at `w−64` in this word. Its remaining part is the third
  limb. All these shift counts are strictly between 0 and 64.

These disjoint bit ranges give (1) without truncation. The fourth
word records the modulus. The largest fields have 129 bits, so
discarding the third limb of a mark would lose information.

### 3.2 Exactly one canonical read

The two [expansions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageCode.lean#L139-L146)
advance both pointers by 32 on every pass. The first emits 143
records at `0x2000`, ending at `0x31e0` exclusive. At that point
`x12` is at the start of the path descriptors. It advances by
`1152 · k` from that address. The second emits 36 records at
`0x5000`, ending at `0x5480` exclusive. The high array and its
active pointer continue across the change. The two output regions,
the high array and the earlier live regions are pairwise disjoint.
The data layout follows from [before_size](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageData.lean#L93-L115)
and [the image base](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImage2752.lean#L34-L40).
The [products before each field](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Wire2752HighStride.lean#L45-L54)
are exactly `Hᵢ`.

By [layout_radices](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Wire2752Sig.lean#L147-L163) the last
quotient is `hi / highProduct k`. The final `skip 0 26 0 reject`
can pass on success only with this quotient zero. Equivalently

```
hi < highProduct k    ⇔    b < L · highProduct k.                (2)
```

Now apply [unpack_eq_none_iff and unpack_eq_some_iff](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Wire2752Sig.lean#L208-L220).
Equation (2) excludes `none`. For the resulting `some s` the
equivalence supplies `pack s = b`. Uniqueness follows from the same
equivalence or from the single option result. Only **now** substitute
the pack into (1) and apply
[image_read_fixed and image_read_path](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Wire2752Read.lean#L137-L183).
The salt follows from [read_pack](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Wire2752Read.lean#L118-L132)
at index zero with width 92 and radix 1.
This proves Read at PC 6496. By the
[image lengths](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImage2752.lean#L24-L31) the preceding
blocks have 74, 84, 282 and 160 instruction words in the listing.
These are static sizes. They are not a run cost.

There is also a profile-independent cut in (2). Moving to `a = 1`
moves a single 16 from HT1 to the owner, and `b' = 1` does the same
from HT3. Thus the four modulus lists are permutations of each other,
and their high products are identical. In this case `hi / highProduct k`
is always 0 or 1. The check of (2) needs only its being zero.
The path **order** can change. Equality of the product is insufficient
to identify the path records.

### 3.3 Complete write ranges through PC 6496

Here PCs are decimal and intervals are half open. The
first four rows precede the 282-word block of §2.2. The
table partitions all **80 ordinary store sites**, including
alternative branches, in the first 600 words. HASH writes
are shown separately.

| Store PCs or operation | Base and destination bytes | Sites |
|---|---|---:|
| 4168, 4172, 4176, 4184, 4192, 4200, 4208, 4212 | x10=4096, `[4096,4160)` | 8 |
| 4220, HASH | x12=4160, `[4160,4192)` | 1 HASH |
| 4388 | x5+288, `[4384,4392)` | 1 |
| 4572, 4624, 4676, 4724 | x5+296, `[4392,4400)` | 4 |
| 4748, 4752, 4756, 4760, 4788, 4812, 4836, 4888 | x31=4320, `[4320,4384)` | 8 |
| Digit SBs, 4940 to 5852 | x5=4096, `[5120,5167)` | 47 |
| 5892, 5908 | x6, `[0x6000,0x60cc)` | 2 |
| 5972, 6260 | x16, `[0x6000,0x60cc)` | 2 |
| 6164, 6168, 6172, 6176 | x13, `[0x2000,0x31e0)` | 4 |
| 6452, 6456, 6460, 6464 | x13, `[0x5000,0x5480)` | 4 |

For the first two rows use §2. The other ECALLs at 4380
and 6492 are in `reject` with x5=1. The token store follows
LUI setting x5=4096, and only the taken box executes its
profile store, with the same base. In §2.2 x31 is constant
through the eight SDs. The digit stores use displacements
`1024+j`, once each, in order j=0–7, 44–46, 8–43. Their
arithmetic and loads never change x5. No other instruction
in `[4728,5856)` writes memory.

At 5892 the destination increases by one after each of
203 iterations. At 5908 it points to the one extra byte.
At each SW in the divisions, the destination decreases
from x11 through x31 **inclusive** by four. The lowest
store is at x31, before the final decrement. At each
group of four SDs the field pointer is the start of the
current record, with offsets 0, 8, 16, 24. Sections 3.1–3.2
give exactly 143 and 36 advances of this pointer. Hence
through PC 6496 the unpacker preserves the entire metadata
region `[4320,4400)`, the 47 digits, the input bytes and
the data tables.

**Which slots come first.** For `k=a+2b'` the first section
of [`moduli`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageData.lean#L58-L79) starts at
256 and appends the reversal of the first `3+a+b'` members
of `[128,512,512,16,16]`. Thus its first d entries are
256, then `a+b'` copies of 16, then 512, 512, 128.
The zipped indices of `pathRow` and the second expansion
put these at F144 through F_(143+d) in increasing order.
Their use **as owner slots** follows from the cursor starting
at `0x5000` and consuming d records before the first draw,
as proved in [Ring and owner trace §3.2](Uniform2754WorkerThreeRingTrace.md#32-owner-cursor).
It agrees with the signer's reverse write in
[Signer slots §4.3](Uniform2754WorkerThreeSignerSlots.md#43-which-moduli-and-which-slots).

## 4. Inverting the records used by the continuation

The following is local to the specified reads. In applying it to a
whole log one must establish that the ring and layer loops reach
these blocks with the indicated indices, control rows and live
records, that intervening calls preserve them, and that the ordered
operands are the actual operands. The arithmetic below does not
assume an answer function is injective.

Here is the complete field account, using
[the signature type](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Wire2752Sig.lean#L54-L71) and
[its flattening](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Wire2752Sig.lean#L99-L110).
Number fields from zero. The low width and high radix together give
an exclusive bound `2^width · radix`.

| Field | Value to compare | Width | High radix |
|---|---|---:|---:|
| 0 | Salt | 92 | 1 |
| 1 | Guard | 121 | 135 |
| 2–47 | Ring marks in increasing row order | 121 | 131 |
| 48–132 | First 85 upper marks | 121 | 131 |
| 133 | Last HT3 mark | 120 | 262 |
| 134–137 | Leaf nonces in layer order | 0 | 8, 3, 8, 5 |
| 138 | Ring nonce at row 1 | 0 | 5 |
| 139 | Opposite top quotient | 62 | 190214365 |
| 140–143 | Leaf sibling quotients | 101, 100, 100, 101 | 1263, 1237, 1233, 1242 |
| 144–179 | Ordinary path quotients in encounter order | 104 | `pathRadix m` |

The upper mark groups start at 48, 69, 91 and 112, with lengths
21, 22, 21 and 22. See the [control rows](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageData.lean#L30-L44),
[mark loads](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageChains.lean#L39-L47),
[leaf nonce](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageChains.lean#L76-L86) and
[ring nonce](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImagePath.lean#L21-L37). Field 133 has
the same bound as the other marks in these groups, since
`262 · 2^120 = 131 · 2^121`. Its split differs. For a mark at a
zero-length cut use the disclosed value itself, including its high
bit. One cannot read it from a nonexistent first chain call.

### 4.1 The 36 ordinary path slots

Use `B = 2^120` and `N = 131 · B`. The sibling to compare is the
one in the ordered pair opposite the current node. It can be selected
by the low bit of the path index even when both children are equal.
By [parent, climb and owner](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImagePath.lean#L71-L88)
the owner uses `d−1` parents followed by one sibling handed to the
first draw. Each parent shifts the index right once.
By [tree and layers](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageChains.lean#L88-L104)
the start depth is `s = (0,a,0,b')` componentwise. At layer `l`
start with `lf_l − s_l · cut_l/2`, with cuts `512,960,512,312`.
There are `h_l − s_l` parents for `h = (8,9,8,8)`. The first uses
field `140+l`. The others advance the path cursor once each. The
first three layers use one further slot for the pair passed to the
next draw. HT3 goes directly from its last parent to the top block.
Every repeated climb has at least one iteration. By
[the coordinate bounds](#21-place-and-path-length) in §2.1
the final index is below two in each case.

* For the owner shift an index below `2^d` by d−1 places.
  At HT0 and HT2 shift a leaf below 512 by eight places.
* At HT1 a long leaf is below 960 and shifts by nine.
  A short leaf is below 992, so `lf1−480 < 512` before
  eight shifts.
* At HT3 a long leaf is below 312 and shifts by eight.
  On the short path §2.1 gives **lf3 < 412**. Hence
  `lf3−156 ≤ 255` before seven shifts. The last leaf
  reaches this bound.

| k | Owner | HT0 | HT1 | HT2 | HT3 | Total |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 4 | 8 | 9 | 8 | 7 | 36 |
| 1 | 5 | 8 | 8 | 8 | 7 | 36 |
| 2 | 5 | 8 | 9 | 8 | 6 | 36 |
| 3 | 6 | 8 | 8 | 8 | 6 | 36 |

The cursor starts at `0x5000`, advances by 32 on every
[sibling](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImagePath.lean#L55-L69), is saved and
restored across each layer's work, and ends at `0x5480`. In
particular both modulus-one slots are consumed. These counts
partition the [actual list](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageData.lean#L59-L79). The
concatenation signs in that definition have no cursor effect.
HT0 ends on 124 and HT2 on 90. The following 1 in each case
is the first **ordinary** slot of the next layer, after that
layer's separate leaf sibling. Both short paths keep this 1
and omit an adjacent 16. The
[signer's increasing-address list](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/generators/pack_image_2752.py#L22-L33)
has the same grouping. The reverse walk
[forces 1 before the leaf](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/generators/sign_image_2752.py#L487-L496).

Write `Q` for the record, `x` for the current node and `y` for the
recovered sibling. We need the converse of the direction used in
[path_roundtrip](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/VerifierPathDigits.lean#L30-L57). For every
accepted reconstruction,

```
Q = pathQuotient m y.                                           (3)
```

For a power of two including one, `y = mQ + x mod m`. Division
by `m` gives (3) and `m · 2^104 · pathRadix m = N` gives the
range. The mask reads only the low word since `m ≤ 512`.

Otherwise put `D' = Q / 131` and `g = Q mod 131`. The
[split and expansion](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImagePath.lean#L39-L53)
divide the high word first and then the two 32-bit halves of the
low word. Each new dividend after the first is below `131 · 2^32`,
so the last two quotient pieces fit 32 bits each. The remainder
is saved in `x10`. The low residue is `r = (x mod B) mod m`.
To compute it the code masks the high word to 56 bits and uses
`2^64 ≡ (2^32 mod m)^2 (mod m)`. Before the last remainder the
sum is at most `(m−1)^3 + (m−1)`, well within one word.

The tentative low part is `u' = mD' + r`. For every listed non-power
of two, even allowing the entire padded record interval,
`m · ((2^104 · pathRadix m − 1) / 131) + m − 1 < 2B`.
Thus the two-word multiply and add has no wrap. In general
`expandSibling` uses the upper half of the low product, adds the
high product and the carry from the one-word addend. These operations
give the integer result whenever it is below `2^128`.
The test `x7 >> 56 = 0` enforces `u' < B` **before** the OR inserts
`g`. Consequently `y = u' + gB < N`, `y / B = g` and
`(y mod B) / m = D'`. This proves (3) by
[the definition](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/VerifierPathDigits.lean#L12-L22).
The test on `u'` is essential to these two identities.
Use radix 65537 at 131, including the
[last group](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/VerifierPathDigits.lean#L60-L65).

### 4.2 Four leaf siblings

Use [the 2,752 carry data](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Uniform2752ScreenCensus.lean#L24-L41)
`C = (54398,55563,55713,55304)`.
At [check](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImageChains.lean#L29-L38) the field address
is `0x3000 + 352 + 32l`. With the indicated control row the computation
is `y = C_l · Q + (x29 mod C_l)`. Thus

```
F_(140+l) = Q = y / C_l.                                       (4)
```

For each width and radix in the table, `2^width · radix · C_l ≤ 2^128`.
The test on the high word shifted by 56, 55, 55 or 56 respectively
enforces `y < 131 · 2^e` with `e = 120,119,119,120`.
Equation (4) requires only that the addend was a remainder. Identifying
it with the right draw still matters for descent. The residue comes
from the **sibling** in the inverse calculation.

### 4.3 Opposite top node

The [top block](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a79f9bf3decd5dab07cc7c28ba75c47ad100b571/src/VerifierImagePath.lean#L90-L101) uses field
139 at `0x3140`, the saved token `t'` at 4384, and the public key.
The literal instructions at old PCs `[0x2c4c,0x2c88)` load the
public key at 32 and 40. For its limbs `p₀,p₁` and current node
`x = x₀ + 2^64 x₁` the returned `x10` is `r · 2^19`, where

```
r = ((p₀ mod 5) + (p₁ mod 5) + 5
      − ((x₀ / 2^19 + 2 · (x₁ mod 5)) mod 5)) mod 5.
```

Here `2^64 ≡ 1` and `2^45 ≡ 2` modulo five. The inner sum fits
a word and the subtraction is nonnegative. Thus `r` is the residue
of `pk − x / 2^19` modulo five. The two expansions and the shift give

```
y = ((Q · 75723 + t') · 5 + r) · 2^19 + x mod 2^19.
```

The exclusive padded upper bound satisfies
`N < 190214365 · 2^62 · 75723 · 5 · 2^19 ≤ 2^128`.
Thus the arithmetic fits two words, but the padding extends
past N. The comparison with 131 checks `y < N` before
inserting the low 19 bits. Because N is a multiple of 2^19,
the insertion cannot change that test. Since `r < 5` and `t' < 75723`, putting
`z' = (y / 2^19) / 5` gives both

```
F_139 = Q = z' / 75723,        t' = z' mod 75723.              (5)
```

These are identities for the actual opposite operand. They do
not follow from equality of two public-key hash outputs.

## 5. From a bound operand to a terminal statement

**Decoder.** Let `(p,t') = Digest.layout ⟨A,good⟩`. Suppose descent
has identified the opposite top operand `y` with the one assigned to
this packet, and the prescribed mark of that packet is

```
mark p = ((y / 2^19) / 5) mod 75723.
```

Then (5) gives `t' = mark p`. The two tests in
[Digest.pick](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Uniform2752DigestCensus.lean#L17-L25)
therefore give `some p.1`. It suffices to know equality of these
residues for this implication alone. The entry flag by itself proves
only the first test. An argument for the whole log has to supply the
mark correspondence for the actual top operand, or pay for the
exceptional case. The expected mark is the one fixed by the model,
independently of the submitted bytes.

**Equality of replies.** Suppose a sign entry for `m` actually
returned `some (pack s₀)`, with the same salt `t` and the profile
computed for that reply from the digest place as in §2.1. The
message and salt give exactly the same query. Its answer under
this fixed hash is the same A, hence the same place and the
same value of `profile`. Rewrite the issued profile by this equality
before comparing any path field. The mere fact that both buffers
have length 2,752 would not identify their profiles.

Assume that the issued fields
use the marks and nonces of §4 and the quotients (3)–(5) of the
listed siblings. For example this follows from equality, by role,
of the listed operands with a correctly encoded issued trace.
Read gives `s` for the submitted bytes and identifies each record.
The two field zeros agree by salt. The next 138 agree by the
full-value comparisons. The remaining 41 agree by the inverse
identities. Thus every index of the length-180
[`fields` lists](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Wire2752Sig.lean#L105-L110)
agrees. Apply list extensionality, then
[pack_toNat](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Wire2752Sig.lean#L181-L201) twice with this
common layout. Both right sides use the same `Split.refPack`
arguments, so `(pack s).toNat = (pack s₀).toNat`.
[`Bytes` 2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/ShrincsGolf/Parameters.lean#L64-L67)
is `BitVec (8*2752)`. Apply `BitVec.eq_of_toNat_eq`, as in the
[salt proof](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/IssuedSalt2752.lean#L155-L162),
then `pack s = b` from Read. This proves Bind directly for bytes.
For the additional equality `s=s₀` one can now use
[`pack_injective`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Wire2752Sig.lean#L208-L216)
at this k. No injectivity of `fields` or of a codec across
different profiles is needed.

Consequently the entry witnesses
[SigningLog.Contains](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/ShrincsGolf/Security.lean#L61-L72).
The conjunction in
[checkForgery](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/ShrincsGolf/Security.lean#L76-L82) is false.
For the same statement with
[machinePrograms](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Alias29ColumnContest.lean#L46-L65) use
[Submission.run](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/ShrincsGolf/Programs.lean#L70-L77),
which produces `some` precisely on successful exit. A salt recorded
during a scan, an issued label alone, or a failed sign action cannot
stand in for this response.

**One way to use the issued interface.**
[Issued.Wire](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/IssuedSignatures.lean#L12-L19) takes a parser
on bytes before the answer is known. Use
[SplitSalt.Layout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/IssuedSalt2752.lean#L86-L94)
with `(lo,low,hi,high) = (0,64,64,28)` and
[the raw codec](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/IssuedSalt2752.lean#L267-L273).
The [join](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/IssuedSalt2752.lean#L133-L141) and
[read](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/IssuedSalt2752.lean#L169-L178) then give precisely
[the salt reader's function](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/SaltReaderSplit.lean#L17-L18).
The body is a salt and 21,924 payload bits.
[wire](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/IssuedSalt2752.lean#L227-L233) recovers them
unconditionally, [pack_stamp](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/IssuedSalt2752.lean#L242-L251)
replaces just the salt. In `valid body A` use the packed bytes of
that body, require `good A` and run `Wire.unpack` with the profile
of that answer, together with the actual issuance predicates.
This implements the order of information in the interface.
It leaves the signed output and path obligations in
[Issue](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/IssuedSignatures.lean#L26-L33) intact.

**What remains.** For occurrences after PC 6496 and the use
of live records see [Ring and owner trace](Uniform2754WorkerThreeRingTrace.md)
and [Upper trace](Uniform2754WorkerThreeUpperTrace.md).
Descent must identify the
required operands, including zero-length cuts, for a ticket covered
by the actual releases. The signing side must connect that ticket
to a successful, correctly encoded reply in the same log. No cost,
release probability or paid exception follows from the byte argument.

## 6. Reproduction

Run [the integer check](scripts/Uniform2754WorkerThreeBytes.py)
from the public repository root. The optional second command adds the
instruction comparison against [the pinned listing](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/src/Alias29Images.lean#L207).

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeBytes.py
git show 99cd7236450b45383ed40e8c3a66927019e899d1:src/Alias29Images.lean |
  python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeBytes.py --legacy
```

The four rectangles contain 408704 column and row pairs. The
common high product has leading 64 bits `18178932161712405281`
at shift 1560. All 14 distinct path moduli pass the endpoint
checks. For `k = 0,1,2,3` the respective numbers of single-layer
leaf indices checked across the four layers are 2296, 1368, 2084
and 1156. Each profile also checks all owner indices. The extra
comparison matches 275 inherited ring digit words and 15 residue
words with the encodings of the operations above. These checks are
on constants, loop dimensions and selected code words. They do
not run the assembled verifier or count accepting inputs.

### 6.1 Assembled prefix and pin comparison

To check the five source files against the earlier image, use

```sh
git diff --exit-code 99cd7236450b45383ed40e8c3a66927019e899d1 \
  a79f9bf3decd5dab07cc7c28ba75c47ad100b571 -- \
  src/VerifierImage2752.lean src/VerifierImageCode.lean src/VerifierImageData.lean \
  src/VerifierImagePath.lean src/VerifierImageChains.lean
```

For the additional [read check](scripts/Uniform2754WorkerThreeReadFrames.py)
use the [exported verifier](https://github.com/bramcohen/shrincsplus-ring-golf/blob/99cd7236450b45383ed40e8c3a66927019e899d1/docs/VerifierImage2752.md#L68-L82).
Set `out` to the directory containing `code.bin` and `data.bin`.
From the repository root with both commits available, run

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeReadFrames.py "$out" --pins .
```

The check compares mode, type, object ID and path under
`src/` for the revision of §1 and
`a37ff80d8f24f108da3adcf070232593c1848c4c` used in Ring
and owner trace. All 17,520 earlier entries agree. There
are seven additional entries. In particular these Git
objects agree.

| Source in src | Blob in both |
|---|---|
| VerifierImage2752.lean | `0a985c12abeaf40a9a5dc7c49b347c1fa3075ba8` |
| VerifierImageCode.lean | `0d18360d103e73f132c9f8ec3d597a6ba7bfd48f` |
| VerifierImageData.lean | `75080855a632f4a2d0d38e442fb23a817512f8eb` |
| Alias29Images.lean | `57506ad7d5f6966144e52a3f4dfe05d9bb8ac3dd` |

With `--pins` the check also compares the five packed
integers in Alias29Alphabet.lean to all 4,235 halfwords
of the export. Dropping this option skips the Git and
source comparison. Either way it requires the published
digests, checks every symbol's bounds and sum, reconstructs
all 282 digit instructions and matches each store in §3.3.

Starting at 4096 on synthetic inputs, 2,025 paths to
5856 exercise all 15,510 pairs of symbol position and
index. Each compares the twelve actual lookup addresses
as well as the decoded bytes. Four additional replies
meet a cutoff at equality and take the digest rejection.
For each rectangle take the first and last index at its
first and last cell. With `B = L · highProduct k` run each
of these 16 cases on
`0, L−1, L, B−1, B, B+1, 2^22016−1`.
These 112 runs compare every field, the residual and the
preserved coordinates and digits. They reach PC 6496
64 times and the rejection ECALL 48 times. The interpreter
checks 663,942 writes up to this cut, counting each
32-byte HASH reply once. All 80 ordinary store sites
and the reply site occur.

Continue the 64 runs from that very state without replacing
registers or memory. Compare the next 35,200 requests in
total through the first HT0 draw to the independent
[ring recurrence](scripts/Uniform2754WorkerThreeRingImage.py)
applied to the predicted fields, cuts, position and route.
The saved cursor is `0x5000+32d` and the ten metadata words
and 47 digit bytes still agree. These tests establish no
success condition for the remaining verifier.
