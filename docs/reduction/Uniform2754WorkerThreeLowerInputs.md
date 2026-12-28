# Lower marks and repeated visits at one position

Unrefereed paper argument for the [2,752 sign image](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignImage2752.lean#L322-L350)
at `a37ff80d8f24f108da3adcf070232593c1848c4c`. Use
[Signer slots](Uniform2754WorkerThreeSignerSlots.md),
[Selection](Uniform2754WorkerThreeSelection.md) and
[Upper inputs](Uniform2754WorkerThreeUpperInputs.md) for the other
parts of that image. PCs are hexadecimal. In `first..last`
both instruction addresses are included. Intervals written
`[a,b)` exclude b, for both PCs and byte addresses.
[Ring and owner trace](Uniform2754WorkerThreeRingTrace.md) gives
the corresponding verifier calls.

## 1. Statement

Fix the signing key and the whole answer table h. Compare paid
visits at the same packed position p, including visits on different
messages. Use the live inputs of the three signer notes, in
particular the same saved top or its replay, the actual paid
digest fields, intact seed words at 16 and 24 and the
indicated ROM. Take x2=`0x18d0` from the prologue and the
preservation argument in [Signer slots §1.1](Uniform2754WorkerThreeSignerSlots.md#11-when-x2-holds-the-state-address).
Use the [generated routines](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L632-L663)
with enough fuel for the returns under discussion. For claims
about an issue take the successful path through the packer.

1. The calls to produce the lower rows, their endpoints, and the
   stream of owner values and links presented to selection at each
   owner are fixed by p, h and the key. Neither route, requested
   owner nor cut digits affect these data. Ticket-dependent stores
   are identified in §§2–4.
2. On two successful visits the selected **whole owner tree**
   and the examined part of its search are identical, including
   the final accepted draw. So the successful digit vector for
   HT0 is fixed at p. The owner paths for two different requested
   owners are the two indicated paths in that one tree. Nothing
   requires the same issue salt, the same lower fields or the
   same number of ordinary instructions.
3. At a returned signature the 47 lower marks and the nonce
   form precisely the opening in §5 for its ticket in this tree.
   Executing the verifier recurrence on them gives the two
   actual ordered labels of the selected owner root. This is
   forward evaluation. Identifying a submitted opening by descent
   requires separate first-use conditions.
4. For one owner, if t root entries were completed, the exact
   menu charge on this invocation is (2) below. This includes
   every quarter or half first computed for these t entries,
   even if the corresponding root entry was subsequently
   discarded. It excludes parent joins and the HT0 draws.

The proof of these four statements needs no hypothesis on distinct
hash outputs. Section 6 gives an additional **conditional**
identification with columns of the full auxiliary reader. The
auxiliary routing convention is important there.

## 2. Lower rows, independent of the requested opening

### 2.1 Arithmetic of one site

Let `a = [lf1 ≥ 960]`, `b = [lf3 ≥ 312]`, `d=4+a+b`,
`n=2^d`. By Signer slots §3, p determines d and n. Use o, r
and the 47 digits D of the paid visit. Write s for the 128-bit
word at 16, low limb first. Use the ordered request of Ring
and owner trace §2 with the position made explicit.

```
B(j,i) = 256 + j·2^26 + i·2^14
R(j,i,e,x,y,ν) =
    231 + p·2^8 + (B(j,i) + 256e + ν·2^32)·2^64
        + y·2^254 + x·2^383.
```

A missing y or ν is zero. Let C be the map retaining the low
121 bits and the third limb modulo 131 in the next eight bits.
Let W use 135 instead, and M retain the low 120 bits and the
third limb modulo 131 just above those bits. The third limb
means bits 128 through 191 inclusive. Write `C[q]` for `C(h(q))`
and likewise for the other projections.

Let `Aⱼ` for j below 45 be the [ordinary caps](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L72-L77),
starting with four 7s, four 6s, twenty-four 8s, twelve 7s and
one 11. For the **whole signer row** put `A₄₅=35`. For each
j from 45 down to 2 there are `wⱼ=min(2049,2^(d+j+1))` sites.
For `0≤i<wⱼ` define the following array, in descending order
of degree e. Write `E(j,i)=L(j,i,0)`.

```
L(45,i,35) = h(R(45,i,35,s)) mod 2^128
L(j,i,Aⱼ)  = C[R(j,i,Aⱼ,E(j+1,2i mod 2049),E(j+1,(2i+1) mod 2049))]
                                                        for j < 45
L(j,i,e)   = Y[R(j,i,e,L(j,i,e+1))]                    for e < Aⱼ,
             Y = W if (j,e)=(45,34), C otherwise.              (1)
```

The arguments in the middle line are in range. Before saturation
the next width doubles, and after saturation both remainders
are below 2049. This agrees with the [batch inputs](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingBatch.lean#L35-L46),
[initial calls](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingBody.lean#L15-L27) and
[descending chain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingChain.lean#L14-L24) using
[the flagged action](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingDescent.lean#L29-L30).
The existing [batch result](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingComplete.lean#L14-L40)
is on the old image. Here we trace the relocated words directly.

### 2.2 Generated loop and memory

The first 201 words of [the generated ring](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L686-L696)
are the old Sign words `[0x2ecc,0x31f0)`, by
[the slice reader](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L51-L57)
and [the image literal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29Images.lean#L118-L155).
The PC interval is `[69cc,6cf0)`. See the byte comparison in
Ring and owner trace §2.3. All relative transfers within the
slice keep the same displacement.

At `69cc` load p from 4320. The fixed request words at 4096 and
4112 are `231+256p` and zero. The [HASH ports](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L164-L181)
x5,x10,x11,x12 are `0,4096,64,4160`. Load o and r from 4368 and
4360. Write `u₋₁=o`. For j from 0 through 45 put

    bⱼ = (r / 2^j) mod 2,
    uⱼ = (2uⱼ₋₁ + bⱼ) mod 2049,
    vⱼ = (2uⱼ₋₁ + 1−bⱼ) mod 2049.

At `6a18`, x6,x7,x8,x9 are `uⱼ₋₁,r/2^j,5184+8j,j`.
The low bit and shift give the next route bit and remainder.
Flipping bit 0 of the doubled index plus that bit gives the
other child before reduction. Both integers are below 4098,
so one conditional subtraction per index gives the two residues.
At x8 write the two halfwords u and v, then the bit, the ROM
byte at `0xfffd38+j` and the digit at `5120+j` as three bytes.
The ROM byte on row 45 is 13. The eighth byte is unused.
Advance by eight and repeat while the incremented j is below
46. The writes occupy `[5184,5552)`. Induction on the two
possible children gives `uⱼ,vⱼ<wⱼ` also at j=0,1 with the same
width formula. The two residues always differ.

At `6a8c` the row counter x9 starts at 45, x8 at its eight-byte
record and x30 at `8192+32(j+1)`. The output pointer is x20,
the source pointer x19. Initially they are `0xa8000` and
`0xb8020`. Each region has room for 2049 records of 32 bytes
and the exclusive ends are `0xb8020` and `0xc8040`.
The variable shift is by `d+j+1≤52`. The clamp gives x21=`wⱼ`.
Use x22=i from 0 in increasing order. During this row

* x27 is `B(j,0)` and x4 becomes `B(j,i)` at `6afc`,
* x29 is `B(j,vⱼ)+256 Dⱼ`,
* x31 is zero unless `j=45`, when it is
  `B(45,u₄₅)+256(13+D₄₆)`.

The latter two are [capture serials](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingMark.lean#L13-L31).
All serials used in these rows are positive and below `2^32`.
The low degree lane occupies bits 8 to 13, the site lane
14 to 25 and the row lane 26 to 31. Equality to a capture
serial is thus exactly equality of row, site and degree.

At `6b04` the nonzero x31 selects the seed case for **all**
sites of row 45. Load s and a zero high bit, set x28 to
`x4+35·256`, put this serial at 4104 and set the unused second
operand to zero. The first call at `6b54` is exactly the first
line of (1). Take only the first two reply words, set x15=0
and x3=135, jump directly to capture.

In every other row, `6b6c..6b90` forms the two child addresses
from x19 by one subtraction if necessary after doubling, and
again after adding one. This is equivalent to reducing the
two original indices separately. Shift each result by five
and add x19. At `6b94` the six loads receive the two ordered
child triples. Set x28 to `x4+256 Aⱼ`. The request stores
following `6bac` are precisely the limb shifts of Ring and
owner trace §2.2, with x13 the low limb of the first operand.
The call at `6c04` uses the middle line of (1). Load the first
two reply words, keep 57 bits of the second, and divide the
third by the radix in x3, retaining its remainder. The low
seven bits of the remainder are shifted into the second word
at bit 57 and the remaining bit becomes x15. This gives
[the retained triple](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingResult.lean#L36-L44).
Jump to capture.

At `6c94`, x28 is `B(j,i)+256e`, x13 through x15 hold
`L(j,i,e)` and x3 is 135 only on first arrival from the seed,
131 otherwise. Equality to x29 stores the triple at x30,
equality to x31 at 8192. Neither store changes x28, x3 or
the node. Both tests precede the back edge. If `e>0` the
unsigned comparison takes `6c30`, which subtracts 256, sets
the second operand to zero, and runs the call at `6c68`.
Apply the same retention and reset x3 to 131 at `6c90`.
This proves the last line of (1), including the use of W
precisely on the step **to** degree 34.

At `e=0` store the endpoint triple at x20, advance by 32,
and increment i. The endpoint and any captured mark are
separate writes even when their values agree. After `wⱼ`
sites, subtract `32 wⱼ` to recover this output base, make
it the new x19, and take the old x19 for the next x20.
Decrease x30, x8 and j by 32, 8 and 1. The new comparison
at `6cf4` runs the next row exactly down to and including 2.
Every site read by an ordinary row was therefore written by
the immediately preceding row. The largest store of a triple
in a row uses bytes 0 through 23 of the final 32-byte slot.

There is exactly one store at each desired cut. In row 45
the two requested sites are distinct, and the guard cut
`13+D₄₆` may equal 35. No read there takes an extra step
before recording the seed. At the end we have

| Address | Triple |
|---|---|
| 8192 | `L(45,u₄₅,13+D₄₆)` |
| `8192+32(j+1)`, 2≤j≤45 | `L(j,vⱼ,Dⱼ)` |
| `x19+32i`, 0≤i<8n | `E(2,i)` |

The loop writes only to the 96-byte port area, the forward
table, these mark slots and the alternating row buffers.
In particular no captured mark affects (1). The branch on x31
is determined by j alone. The digits and route can change
a capture condition but cannot change a hash input, output
address, iteration count or endpoint.

### 2.3 Transition to the owner bank

Apply [the copies and clear](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L697-L738)
at `6cf8`. By Signer slots §5 the first two lines of the table
go to F1 and F4 through F47, respectively. At `6d50` read d
at `x2−1976=4376` and put n in x26. The copy at `6d64` takes
three words at each stride of 32 for exactly `8n` records.
Thus `0x44000+32i` holds `E(2,i)`. This array ends by
`0x48000`, below the saved top at `0x50000`.

For each owner `0≤z<n` let `V(z)=0x80000+8192z`. At `6d98`
write zero to the word at offset 56 from **every** 64-byte
boundary in `[0x80000,0x80000+8192n)`. The first boundary
after the last such write equals the exclusive end because
8192 is a multiple of 64. The end is at most `0x100000`.
This clear can overlap the old row buffers. Their last live
read is before the clear. It cannot change the row-two copy,
nor the marks now in the fields, the saved top, any saved HT
marks at or above `0x800000` or the count banks of Upper
inputs §4. In particular neither a retry nor a change in d
can leave a valid-looking flag in a bank used on this visit.

### 2.4 The words read on entry to owners

Here are both ends of the write ranges in the entire
`[69cc,6da8)` interval. For the last two rows take the
current n. Write
`f(i)=0x70000+24i`.

| Store PCs or bases | Range containing each write | Static sites |
|---|---|---:|
| x10 at `69dc,69e0` and the three request blocks | `[4096,4160)` | 2+3·6 |
| x12, HASH at `6b54,6c04,6c68` | `[4160,4192)` | 3 HASH |
| x8 at `6a3c..6a5c` | `[5184,5552)` | 5 |
| x30 at `6c98..6ca0` | `[8192+32·3,8192+32·46+24)` | 3 |
| x6 at `6cac..6cb4` | `[8192,8216)` | 3 |
| x20 at `6cbc..6cc4` | `[0xa8000,0xc8040)` | 3 |
| x7 at `6d08..6d18` and `6d2c..6d3c` | `[f(1),f(2))` and `[f(4),f(48))` | 3+3 |
| x8 at `6d68..6d78` | `[0x44000,0x44000+32·8n)` | 3 |
| x6 at `6d98` | `[0x80000,0x80000+8192n)` | 1 |

The 44 ordinary store sites follow by partitioning the
[ring slice and copies](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L685-L738)
as in §§2.2–2.3. In particular x10 is 4096 and x12 is 4160
on the three HASH sites. The forward pointer starts at
5184 and only increases. The descending capture pointer
decreases once per row **after** the last possible store on
that row, with the last store on j=2. The guard path sets
x6 to 8192 at `6ca8`. Both alternating buffers have room
for 2049 full strides. On reaching the copies the mark and
endpoint pointers run forwards. The last clear has offset
56 in the last active 64-byte slot. There are no stores
between the jump at `6da4` and [`owners`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L886-L897).

All rows miss `[4320,4384)` and `[6384,6392)`. In particular
the load of d at `6d50` uses the original height, and x2
remains `0x18d0`. The reset at `7164` writes `[6392,6400)`.
The two LDs at `7168,716c` therefore read the original p and
d into x11 and x8, before the launch tests. No disjointness
between expired buffers and the new menu bank is needed.

An independent count checks the ranges against the executed
fixtures in §7. Let `S=∑_{j=2}^{45} wⱼ` and let R be the
row calls of §3.1. Count the 32-byte HASH reply as one write,
as the local instruction reader does. Each request type writes
six words besides the two words common to the entire fill.
The forward walk writes five times per row. There are S
endpoints, 45 captures and 45 copies, each of three words.
Row two contributes another 8n copied triples. There are
128n clears. This gives

    2 + 5·46 + 7R + 3S + 2·3·45 + (24+128)n.

| d | S | R | Writes including replies |
|---|---:|---:|---:|
| 4 | 83,879 | 780,143 | 5,715,572 |
| 5 | 85,800 | 793,974 | 5,820,584 |
| 6 | 87,593 | 807,293 | 5,924,060 |

This is a write count, independent of the cost model.

## 3. Menus and their price

### 3.1 The exact pairs

At a tip the [owner reader](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/owner_image_2752.py#L97-L130)
passes x8=destination, x13=`END−START=32i` and x14=z. The
TRIPLE word here is the owner index z. The [limit check](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L600-L611)
precedes entry to a tip and its second pass finishes the same
list, as proved in Selection §4. For this z the indices i
are a prefix starting at 0, each requested once. Let the cap
c be 616, 274 or 211 in increasing d, from the
[profile and frames](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/owner_image_2752.py#L14-L94).

Define `P(i)` on `0≤i<625`. With `w=⌊√i⌋` and `j=i−w²`,

    P(i) = (w,j)       for j<w,
           (j−w,w)     for w≤j≤2w.

Indeed [the generator](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L664-L684)
adds w entries using the new left index and then w+1 using
the new right index. The earlier total is w². The same
calculation with two half-steps per index in
[`newp` and `disc`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29PortDisc.lean#L6-L14)
gives precisely this enumeration when the predicate is true.
The restriction to the first k² entries lists every ordered
pair from `0,…,k−1` once. Its inverse at x,y is `x²+y` when
x>y and `y²+y+x` otherwise.

At offset `2i` from `0xffb400` the ROM contains the two bytes
of P(i) for i below 616. For a root i use the two half indices
`P(i)` in order. For half index h use P(h) for its two quarter
nonces. The half indices are strictly below 25, 17 or 15
respectively and all nonces below five, even with the smaller
profiles taking strict prefixes of a square. Thus these are
exactly the indices of
[`rootTickets`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsOwner.lean#L13-L32) and
[`tickets`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsQueue.lean#L12-L24) with
[the corresponding half counts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsDegrees.lean#L39-L47).

For any t between 0 and c set `u=⌊√t⌋`. Define
`l(t)=u+[t>u²]` and `r(t)=u+[t>u²+u]`. The entries occurring
in the two coordinates of the first t pairs are exactly the
initial intervals of lengths l(t), r(t). Indeed there is
one new left coordinate in the first part after u² and
one new right coordinate in the second part. At a square
neither extra entry has been seen. This includes t=0.

For each z, among the first t requests of its menu, put
`L=l(t)` and `R=r(t)`. Section 3.2 proves that each required
quarter and half is computed once for eight calls and each
root takes one additional call. Therefore the exact number
of menu calls for this owner is

    t + 8·(L+R+l(L)+r(L)+l(R)+r(R)).                          (2)

This holds also when calls at other owners intervene. For
all owners add (2) at their individual t. Rows 45 through
2 cost `∑ⱼ wⱼ(Aⱼ+1)` once per completed lower fill. The
following gives separate counts even when there is no
successful offer.

| d | Rows 45–2 | c | L,R at c | Four quarter counts | (2) at c | Rows plus n full menus |
|---|---:|---:|---|---|---:|---:|
| 4 | 780143 | 616 | 25,25 | 5,5,5,5 | 1176 | 798959 |
| 5 | 793974 | 274 | 17,17 | 5,4,5,4 | 690 | 816054 |
| 6 | 807293 | 211 | 15,15 | 4,4,4,4 | 579 | 844349 |

For example at d=5 the first 17 quarter pairs of each half
have reached `(4,0)` but not `(0,4)`. Charging all five nonces
on all four quarters overcounts this menu. Formula (2)
counts occurrences even if some packets or answers agree.

### 3.2 Cache invariant

Each menu call uses [these ports](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L554-L561)
with x5=0, x10=8192, x11=64 and x12=8256. Word 1 at 8200
holds p on entry and return. During the call it is scratch
space. For a cache miss the store at `6e3c` puts `231+256p`
in word 0. The stores at `7050,70dc` put the current serial
x28 in word 1 for the pair and unary requests, respectively.
The root uses a different packet, detailed below.

The [entry](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L741-L777)
at `6da8` saves x1, x3, x4, x6 through x9 and x28 through x31
in `[x2+88,x2+176)`. This is `[0x1928,0x1980)`, past the path
cursor at `x2+56` and below the port. No nested menu is needed.
Set x20 to the destination, x9 to z, x19 to V(z), x25 to
`0xffb400+2i` by shifting x13 right by four, x3 to 131 and
x21 to side 0. The loop uses sides 0 and 1 in order,
incrementing x25 by one on each advance. Here are the cache
indices k, all relative to V(z) in **64-byte** units.

| Record | Indices | k | Site | Link data at offset 48 |
|---|---|---|---|---|
| Quarter | side α, child β, nonce v | `5(2α+β)+v` | `4z+2α+β` | v in low word |
| Half | side α, half index h | `20+25α+h` | `2z+α` | two quarter addresses |

These keys are disjoint, below 70, and unique per indicated
tuple. The addresses are below `0x100000` and fit the LWU
link reads. For a live record the first 24 bytes hold its
degree-zero endpoint, the next 24 its value at D₁ for a
quarter or D₀ for a half. The final eight bytes contain 131.
The link data are written before this flag and do not overlap
the two triples.

At `6e00` take h from the current byte of P(i), form the half
address in x31 and write it into `x20+16+4α`. If this half
is live there is no further work on that side. Otherwise
[the miss branch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L778-L828)
sets word 0 of the request to `231+256p`, word 2 to zero
and x8 to the byte pair P(h).

* For β=0 then β=1 write the quarter address into
  `x31+48+4β` before testing its flag. On a miss store the
  nonce, set `i′=4z+2α+β`, and use pointers
  `0x44000+64i′` and `0x44000+64i′+32`. These are row-two
  endpoints at `2i′` and `2i′+1`. There is no wrap, since
  `i′<4n≤256`. Enter the chain with base `B(1,i′)` and nonce
  the β component of P(h).
* Now both quarter links are live. Reload them, with x22=x31
  as the half destination. The high part `z·2^15+α·2^14`
  plus 256 gives `B(0,2z+α)`. Enter the chain with these
  ordered quarter endpoints and nonce zero.

At [`chain`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L865-L883)
`7028` the two calls have the same behavior given their
base, cut D, ordered endpoints x,y and nonce v. Set x29 to
`base+256D`, x30 to `x22+24` and x28 to
`base+7·256+v·2^32`. The pair stores use the six loads
at `7034` and the same shifts as §2. Thus `70a4` calls
`R(j,i′,7,x,y,v)` at the indicated row and site. Apply C,
then clear the high 32 bits of x28 by the two shifts at
`70cc,70d0`. This removes exactly the nonce from the serial
**before** testing the capture. A cut of seven therefore
works for every nonce.

At `713c` save the current triple if x28=x29. While x28
exceeds the base, subtract 256 and make the unary call at
`7110` with no nonce or second operand. Use C every time.
This induction runs from degree seven through zero, hence
writes the desired mark exactly once. Store the endpoint
and set the live flag at `715c`. The subroutine keeps
x8, x9, x19 through x22, x25 and x31, and returns via x1.
The write of 131 to x3 after a unary step maintains the
radix until the caller restores x3. These are the
[quarter, half and unary requests](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsAddress.lean#L102-L117).

By induction over misses this establishes the cache invariant.
Hits do not change any triple or link of the live record. The
root of each menu request is evaluated even when both halves
were hits. At [the root call](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L829-L864)
reload p from 4320, store `p+z·2^48` at 8200 at PC
`6f6c` and load the half links just stored.
The high bits of the two endpoints go to bits 40 and 41 of
word zero above `5·2^8`. Words 2 through 5 are their low
limbs in order, and words 6 and 7 are zero. Thus `6fbc` uses
[`Root.packet`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsAddress.lean#L64-L81).
At `6fc0` retain M by shifting the second word left and right
by eight and ORing with the reduced third word shifted left
by 56. This fits two words. Write these at x20 and x20+8
and return them in x15,x16. At `6ff0,6ff4` reload p from
4320 and restore it at 8200. Restore all saves before
the return at `7024`. The remaining required registers
x2, x5, x10 through x12, x26 and x27 were not changed.

Only the requested slot, cache, save area and port area have
been written. The subsequent two stores by the tip fill the
residue and TWIN flag. Selection §2 puts all owner frames and
entries at or above `0x100000` and below `0x800000`. Thus
later visits to another owner during the search cannot change
the live cache records or pointers. The [owner launch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L886-L902)
resets the refusal count and enters with p, and Upper inputs
§5 supplies the frame of the draw callback. This proves the
menu premise in Selection as well as (2).

### 3.3 Read ranges in the menu and opening

Here are all 48 load sites in `[6da8,7164)`, grouped by
the effective source of each load. This includes the
reused code in the [root](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L830-L864)
and [`chain`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L865-L883).
In the table a triple is three LDs with offsets 0, 8, 16.
Use the invariant just before each [side](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L750-L829)
and the two cases of §3.2. The LDs and LWUs at a cache
record always start from that record's **base**.

| PCs | Bytes read | Sites |
|---|---|---:|
| `6e00,6e54,6ebc` | Byte of P(i), then bytes of P(h) in ROM | 3 |
| `6e28,6e78,6ee0` | LD at +56 of half, then each quarter | 3 |
| `6e30,6f60,6ff0` | LD at 4320 for p | 3 |
| `6e88,6ef0,6f30` | LBU at 5121 twice and 5120 once for the cuts | 3 |
| `6f24,6f28` | LWU at +48, +52 of the half for the quarter links | 2 |
| `6f78,6f7c` | LWU at +16, +20 of the new tip for the half links | 2 |
| `6f80..6f94` | Triple from each linked half | 6 |
| `6fc0..6fc8,70a8..70b0,7114..711c` | Triple from 8256 for the three possible call sites | 9 |
| `6ff8..7020` | LDs from x2+88 through x2+168 | 11 |
| `7034..7048` | Triple from each row-two or quarter input | 6 |

In the last row the two calls from `6eb8,6f20` pass
row-two pointers separated by 32. The call at `6f4c`
passes the quarter links just loaded from x31. All link
values are below `2^32`, so LWU recovers the addresses
without truncation. For the half loads of the root, x20
is a tip entry in the selector, outside all menu banks.
The two LWUs there follow both writes at `6e24`,
one per side, even on a hit. They recover the two aligned
addresses at V(z) plus a multiple of 64. No load uses
the pointer to a mark.

During a menu call the only writes into a cache record are

* SW at `6e74,6edc` to half offsets 48 and 52 and at
  `6e80,6ee8` to quarter offset 48,
* SD at `7140,7144,7148` through x30 to offsets 24, 32, 40,
* SD at `7150,7154,7158,715c` through x22 to 0, 8, 16, 56.

Changing the ticket can change x23 and hence x29 at
`7028`. The comparison at `713c` then changes which
iteration takes the three mark stores. Both branches
reach `714c` with the same base and current degree. No
request reads those stores. The three HASH inputs are
the 64 bytes at 8192, fully accounted for by the packet
argument of §3.2. The owner search outside the menu
uses only control, frames, entries, pointer lists and
the specified ports and callback inputs of Selection
§§2–5 and Upper inputs §5. In particular the owner
entry list starts at `0x104000`, beyond the active
banks even at d=6. This excludes an intervening read
of a mark by the caller too.

**Change at opening.** In
[`opening`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L902-L921) through
`744c` exclusive, the 13 load sites are two route bytes
at `73c4,7400`, two tip links at `73d8,73dc`, two quarter
links at `7414,7418`, the two triples at `73e8,73f0,73f8`
and `7424,742c,7434`, and the nonce at `743c`. Here the
triples use **24, 32, 40** from the opposite half and
quarter. The opening can depend on the requested ticket.
The successful pair and its examined history are already
fixed at this point.

## 4. Replay at fixed p

Compare two paid visits at the same p. Keep the key and h
fixed. Assume successful returns of the required upper
subroutines and no interruption of the search before the
prefix being compared. Upper inputs §6 and Signer slots §4
fix the HT0 tree number, selected pair and path down to lf0.
They therefore fix the target carry at `x2+32`. In particular
the owner callback has the same p, lf0 and carry, and both
launches start with the refusal count zero.

By §2 the row-two bank is identical, and all active menu
flags are clear. Synchronize on the selector operations of
Selection §§3–6. On the next demand for a tip, the index
z comes from the heap, independently of the ticket's
requested o. Both runs demand the same z,i. In §3.2 the
cache hits, links, ordered operands, all eight requests of
each miss and the resulting endpoints agree by induction.
The only different stores inside a miss can be at offsets
24,32,40 of the record, since its requested D may differ.
The endpoint loads from that record read only offsets
0,8,16. Its other reads are links at 48 or 52 or the flag
at 56. Thus until opening no operation reads a mark.
This gives equal root packets and projected replies.
Each parent join and every duplicate or reuse test now
sees equal data. At a draw Upper inputs §5 gives equal
packets, decisions, refusal counts and, on acceptance, equal
HT0 digits. The induction includes an interrupted first
pass followed by completion. Each offer consumes the same
counter in both runs.

It follows that a returning success fixes one examined
history, with the same recursive selected pointers at every
owner and join on every such visit. This discharges the last
HT0 condition of Upper inputs §6. The operand sequence and
digits are invariant even though the issue path reads a
different index o and possibly different route and cut data.
The argument also gives replay for another table agreeing
on each of the calls **actually used** to reach these states,
including the setup and all preceding calls needed for their
live inputs. It does not impose agreement on a longer menu
or identify the time at which a value became public.

## 5. Exactly what the opening sends

Use the selected pointer at owner o. By Selection it is
an entry at some index i in this owner's actual prefix.
Write `(h₀,h₁)=P(i)`. For side α let `(v_(α,0),v_(α,1))=P(h_α)`.
Write `H(α,e)` for that half's degree-e triple, and
`Q(α,β,e)` for that quarter's degree-e triple with nonce
`v_(α,β)`. These refer to the computations of this visit
and the stored links, even when two values happen to agree.
The choice of o fixes which of the n selected owner entries
to use. It was not used for selecting this tree.

Signer slots §4 leaves x17 at this entry, with x22 at the
field address f(144). At [`opening`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L903-L921)
the equal-address test at `73bc` passes. The two bytes at
5188 and 5196 are still b₀,b₁ by §§2–3. The first pair
of LWUs at `73d8,73dc` follow the selected and opposite
half links with offsets `16+4b₀`, `16+4(1−b₀)`. The second
pair at `7414,7418` follows the selected and opposite
quarter links of the selected half at offsets `48+4b₁`,
`48+4(1−b₁)`. The resulting fields are

```
F1       = L(45,u₄₅,13+D₄₆)
F2       = H(1−b₀,D₀)
F3       = Q(b₀,1−b₁,D₁)
F_(2+j)  = L(j,vⱼ,Dⱼ)           for 2≤j≤45
F138     = v_(b₀,b₁).                                         (3)
```

For the nonce, LWU reads offset 48 in the selected quarter.
The low 64 bits are written to f(138) and on a pack success
the other limbs are zero by Signer slots §6.3. All 47 lower
marks are full triples. The earlier ones at F1 and F4 through
F47 are spared by the menu, selector and callbacks as above.
The [last reveal and pack](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L920-L927)
follow without another attempt. The reveal writes F48 through
F68, leaving (3) intact. Thus (3) holds for the unsigned fields
whose pack is the transmitted string. If output on a separate
path is to be identified with this same issue, that path has
to establish the matching field values.

For a direct check, run the recurrence of Ring and owner
trace §2 on this ticket and these fields. A genuine mark at
degree e followed by exactly e unary calls returns its own
degree-zero endpoint, by induction on e. On row 45 the first
such call uses W when e=35. If e=34 the input is already
a W label, so that first call uses C. All smaller positive
cuts use C, and zero makes no call. In particular no verifier
call asks for the seed. This also handles the row-45 mate,
whose cut is at most 13.

After row j for 45 down to 2, the verifier has
`E(j,uⱼ),E(j,vⱼ)` in that order for bⱼ=0 and the reverse
order for bⱼ=1. Indeed this holds first by the preceding
paragraph and (3). The two sites so ordered are precisely
the children of uⱼ₋₁ in (1). Hence the next selected pair
call followed by its unary calls gives the selected endpoint,
and the next mate comes from its own mark. This argument
allows coincident deeper descendants modulo 2049.

At row 1 the two row-two inputs are those of the selected
quarter. Using F138 reproduces its exact pair with nonce,
then its seven unary calls. F3 gives the opposite quarter.
After ordering by b₁ the next call is the chosen half's
pair, with zero nonce. Complete its seven unary calls and use
F2 on the other side. Ordering by b₀ gives `H(0,0),H(1,0)`.
The owner-root packet is therefore precisely that of i.
By the path writes of Signer slots and the matching residues
of Selection, each subsequent sibling recovers the opposite
selected value, so the verifier reaches the same HT0 draw
operands. This last assertion uses the same p, o, path
fields and h. It is a forward assertion on the opening
values, independent of how any other input is adjudicated.

## 6. Relation to the full auxiliary reader

### 6.1 What holds before assuming a good auxiliary draw

Use [`Wire.owner`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsOwner.lean#L93-L102)
with position p as a value below `2^48` and owner z below
`n≤64`. Let w be the width for n. For half α and quarter β
put `i=4z+2α+β` and use `(E(2,2i),E(2,2i+1))` from (1).
These four pairs in increasing i order give
[the bases](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsOwner.lean#L44-L58)
`x=(l,r)`. There is no wrap in these eight site numbers.
Take k to be the index of the actual completed owner entry,
`b=b₀`, `c=b₁`, `d'=D₁`, `e'=D₀`. In particular the
first of the two cut arguments is the **quarter** cut.

At a menu call let `a₀,a₁,a₂,a₃` be the low-first answer
words, and `q=a₂ mod 131`. The pair result at `70a8..70c8`
and unary result at `7114..7134` both load the first three
words, use REMU with x3=131 and perform the same shifts as
[`nextParts`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingResult.lean#L36-L44)
at `wide=false`. The three resulting registers x13–x15 are

```
t₀ = a₀
t₁ = (a₁ mod 2^57) + 2^57 · (q mod 128)
t₂ = q / 128.
```

Indeed the two shifts by seven remove precisely the high
seven bits of a₁. Shifting q left by 57 in a 64-bit register
inserts the other seven bits without overlap, and shifting q
right by seven leaves at most one bit. Thus
`t₀ + 2^64 t₁ + 2^128 t₂ = (a mod 2^121) + 2^121 q`,
exactly the value of
[`packLabel`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsChain.lean#L17-L25)
on [`Menu.label`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754Menu.lean#L100-L107).
The splits at 64 and 128 recover the triple uniquely.
In [the chain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L865-L883)
the stores at `7140,7144,7148` use x30 at record offset 24
and the stores at `7150,7154,7158` use x22 at offset 0.
Each writes the three words in that order. In
[the opening](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L904-L921)
`73e8..73fc` and `7424..7438` copy offsets 24, 32, 40 of the
opposite records to offsets 0, 8, 16 of their fields. This
identifies the integer retained by the instructions with
`Wire.labelOf`, including the case q at least 128.

Now evaluate on the same packet table h. By §3.1 the indices
are `rootTickets w k` and the corresponding `tickets`.
The pair call of the selected quarter is
[`qSite`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesDirectPath.lean#L9-L13).
Descending induction from seven in
[`walk`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesWalk.lean#L9-L28)
gives its saved value at any cut by §3.2 and the triple
identity. At zero its value is the rebuilt endpoint.
Repeat at `hSite` with the two quarter endpoints in order.
Consequently the nonce, F3 and F2 in (3), in that order,
give [`record h w p z x k b c d' e'`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesDirectPath.lean#L25-L32).
[`verifyAny`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesDirectPath.lean#L34-L42)
says that [`check`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesOwnerOpen.lean#L20-L30)
on the selected row-two pair and this record returns
`actualRoot`. This is the raw root answer, before applying
M. Neither this calculation nor the physical cache argument
in §3.2 requires an injectivity premise.

### 6.2 Agreement with the full menu

For comparison with the full reader use the two hypotheses

```
Opening.valid (menu h w p (sub z 0) l)
Opening.valid (menu h w p (sub z 1) r).
```

Indeed [`valid`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesJoin.lean#L19-L23)
requires [`sound`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesOpen.lean#L16-L18)
of the two quarter columns and the half column at that
side. This is precisely injectivity of `merkleNodeOf` on
the ticket indices separately for each site and degree
0 through 7. Use all indices at that site, including unused
nonces. No cross-site or cross-degree distinctness is needed.

Under these hypotheses the owner result is already available
in Lean, with the following instantiations.

1. [`disclose` and `replay`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesOpen.lean#L20-L40)
   give continuation of a column and rebuilding from its
   pair. [`quarterSaved` and `halfSaved`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesLive.lean#L8-L29)
   identify the saved values. Therefore with arguments
   `h w p z x k b c d' e'`,
   [`matchRecord`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesSameRoot.lean#L10-L22)
   gives equality of the record in §6.1 and
   [`chosen`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesSaved.lean#L40-L41).
2. [`restoreOwner`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesOwnerOpen.lean#L41-L59)
   applied to `l,r` proves that checking this saved record
   against the active row-two pair returns
   `((owner w p z l r).get h).2 k`. Equivalently
   [`agreedRoot`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesSameRoot.lean#L24-L30)
   identifies `actualRoot` with the answer to `finish` on
   the two routed half endpoints. This uses the order of
   `rootTickets w k`. No inversion of the root projection
   is needed.

For equality of the individual requests, apply
[`direct`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsChain.lean#L43-L55)
to each injective column. At a quarter,
[the site requests](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsUniform.lean#L28-L54)
and [the pair and unary identities](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsUniform.lean#L115-L125)
give first its degree-seven call at that nonce and then the
calls through zero by descending induction. For a half the
two ordered inputs agree by
[`ordered_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsFamily.lean#L68-L74)
and [`pair_at`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsQueue.lean#L41-L55).
Repeat the induction. Now [`root_at`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsOwner.lean#L104-L116)
gives the pair for the [root address](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsOwner.lean#L64-L75).
This compares a completed call to its own coordinate.
The full reader can define entries that the physical menu
never computes.

By [`coarsen`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsChain.lean#L27-L39)
these hypotheses imply injectivity of the actual retained
labels at each such column. There is also a local paper
observation. Where only replacement of `route` by
`labelOf ∘ a` is needed, injectivity of `labelOf ∘ a`
is exactly the true branch condition of `route`. The
cited theorem `direct` and the applications of `valid`
above use the stronger `merkleNodeOf` hypotheses.
The physical machine never selects a replacement index
on a repeated intermediate label.

### 6.3 Which law prices the condition

Take p as [a place below `2^40`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsUpper.lean#L10-L12)
and apply `widen` where a position is required. Fix a family
X of row-two bases with `X z=x`. For the auxiliary
[draw g](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsCell.lean#L15-L21) use `h=g ∘ physical`.
Then [`raw`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsCell.lean#L73-L76) reads
exactly that owner by [`via`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsAccess.lean#L29-L33).
At `z.val<w.owners` and `¬exception w p X g`,
[`applies`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesAllGood.lean#L15-L34)
gives the two hypotheses of §6.2.
[`matchesEntry`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesSameRoot.lean#L32-L36)
gives equality with the tape entry for k.

For uniform g with w,p,X fixed,
[`exception_loss`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsPrice.lean#L16-L29)
bounds the exception probability by `Shortage.bill w.owners`.
The [column bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsMiddle.lean#L28-L56)
for degrees 1 through 7 is `7·binom(m,2)/2^126` for a
uniform m-entry column. The degree-zero premises come from
[`sideSound` and `bothSound`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754ImagesSound.lean#L14-L31)
via `injective_of_clean`. These inputs are already used in
the exception argument, so the column price need not be
added to that bill a second time. Applying the price to
a different joint law requires a comparison. For example
if g is uniform conditional on the supplied w,p,X, average
the displayed bound over those inputs. A uniform marginal
for g alone gives no such conditional assertion after a
prefix depending on g.

## 7. Reproduction

From `docs/reduction`, with Python 3.11 or later and assertions
enabled, the first command checks integer recurrences. The
second also runs the specified instruction intervals.

```sh
python3 -IB scripts/Uniform2754WorkerThreeLowerInputs.py
git show a37ff80d8f24f108da3adcf070232593c1848c4c:src/SignImage2752.lean |
  python3 -IB scripts/Uniform2754WorkerThreeLowerInputs.py --image
```

[The check](scripts/Uniform2754WorkerThreeLowerInputs.py)
uses only synthetic integers and the local instruction
reader of Signer slots. It checks every t in (2) against
the sets of indices and cumulative request counts. The
three lower fills use guard cuts 13, 34, 35 respectively,
with legal individual digits summing to 147. They are
local fixtures with no claim of alphabet membership.

For the 544 calls, there are 45 pair calls at rows 0 through
44. Their active unary counts total
`4·7 + 4·6 + 24·8 + 12·7 + 11 = 339`. Add `13+D₄₆` active
unaries at row 45 and the mate unaries `∑_{j=0}^{45} Dⱼ`.
For a decoded ticket use [`sum147`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29Decode.lean#L37-L65),
with the index order proved in Bytes §2.2. For the three
synthetic fixtures the check imposes the same sum directly.
The count is therefore `45+339+13+147=544`. It includes
neither a seed query nor the following owner-root call.

On the emitted image it compares all 2,381,410 lower
requests, the endpoints of every site, all 45 early
marks per visit, the row-two copies, the flag clears
and the boundary just after the active bank. It checks
the write ranges and counts of §2.4 during these runs.
All 17,460,216 writes passed on Python 3.11 and 3.14.
For the last owner at each height it runs the full menu
for **all 64** pairs of first-two cuts. It checks the
70,464 root returns and all their requests against the
same three reference streams, including hit behavior,
saved registers, links and live marks. For four entries
per menu it checks the opening with all four side choices,
3,072 openings in total. Finally the arithmetic check
uses each of the 1,101 possible root indices once with
its height's original ticket and verifies 544 ring calls
and the same ordered endpoints and root packet. These
are tests of the subordinate routines and recurrences.
They do not require a successful global search or supply
a new Lean theorem, a total signing price or an
observed-win bound.

### 7.1 Checking the cache offsets

For the additional [menu reader](scripts/Uniform2754WorkerThreeMenuReads.py)
use the same image and directory.

```sh
git show a37ff80d8f24f108da3adcf070232593c1848c4c:src/SignImage2752.lean |
  python3 -IB scripts/Uniform2754WorkerThreeMenuReads.py
```

The check reassembles every load listed in §3.3 and
the 14 stores with base other than x2 and x10. It then
runs the 64 pairs of cuts on full menus for the three
heights using artificial row-two endpoints. Each cache
read is checked for its owner, offset and size. For one
menu of t entries, let H be `l(t)+r(t)` of §3.1. Expect
two half flag reads and six half endpoint reads per
entry. For each new half there are two quarter flags,
two quarter links and six quarter endpoint reads. The
quarter computations read row two outside the bank.
This gives `8t+10H` cache loads. With t=616,274,211 and
H=50,34,30 respectively, the total across all cut pairs
is 636,672, none intersecting a mark. At 3,072 openings
there are nine cache reads each, including six mark
words, totaling 27,648. Both counts agree with the
executions on Python 3.11 and 3.14.
