# The counted ring and owner prefix at 2,752 bytes

Unrefereed paper argument for
[verifier descent](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/docs/CHECKLIST.md#L381-L387).
Read against `a37ff80d8f24f108da3adcf070232593c1848c4c`.
The [integer check](scripts/Uniform2754WorkerThreeRingTrace.py)
covers the inherited verifier words, a signer slice and finite
counts. No new Lean build.

## 1. Statement

Fix the actual verifier input, a hash table `h` and a successful
exit of [Verifier.image](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImage2752.lean#L13-L31).
Use [Accepted bytes](Uniform2754WorkerThreeBytes.md) §§1–3 up to
PC 6496. Use its `k`, `d = 4 + [lf1 ≥ 960] + [lf3 ≥ 312]`, owner
`o < 2^d`, route `r < 2^46`, digits `D₀,…,D₄₆` and fields `Fᵢ`.
Write `p = lf0 + 2^9 lf1 + 2^19 lf2 + 2^28 lf3`.
Each query below is one little-endian 64-byte block.

The memory facts used at PC 6496 follow from the stores in
[Accepted bytes §§2.2–3.3](Uniform2754WorkerThreeBytes.md#33-complete-write-ranges-through-pc-6496)
and its [field bounds](Uniform2754WorkerThreeBytes.md#4-inverting-the-records-used-by-the-continuation).
The corresponding verifier image sources are unchanged between
that note's `99cd7236` and the revision here. See
[the Git object comparison](Uniform2754WorkerThreeBytes.md#61-assembled-prefix-and-pin-comparison).

| Address | Contents on entry | Later use |
|---|---|---|
| 4320 | p | packet headers and tree quotient |
| `4328+8l`, 0≤l<4 | lf_l | lf0 for the first draw, all four in the continuation |
| 4360, 4368, 4376 | r, o, d | forward walk and owner initialization |
| 4384 | token t′ | opposite top operand |
| 4392 | profile k | used to expand the path row, still intact |
| `5120+j`, 0≤j≤46 | one byte Dⱼ | mates and guard extension |
| `8192+32(i−1)`, 1≤i≤143 | three low-to-high limbs of Fᵢ, then modulus | guard, marks and nonce |
| `0x5000+32j`, 0≤j<36 | three limbs of F_(144+j), then modulus | owner slots first |

The first five rows occupy ten consecutive words from
4320, ending just before 4400. The digit bytes are offsets
1024 through 1070 from 4096. The unpacker starts the two
output arrays at
`0x2000` and `0x5000`, using 32 bytes per record. These
arrays are disjoint from the call ports, the forward table
and the later cursor save at 4400. In particular field 138
is at `8192+32·137 = 0x3120` and is below five.
For owner slots the expansion here gives the first d
moduli. Their consumption is proved in §3.2 below starting
from the cursor, independently of any signer execution.
For D₄₅≤13 and the low-to-high nibble order use
[Accepted bytes §§2.2–2.3](Uniform2754WorkerThreeBytes.md#22-the-inherited-instructions).

The prefix of [Asked.calls](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752AskedReads.lean#L10-L26)
through the first HT0 draw, inclusive, is

```
[message] ++ ringRows ++ [ownerRoot] ++ ownerParents ++ [draw0].
```

Here `ringRows` is the ordered list in §2 of length 544. Its
last two ordered labels are the two inputs of `ownerRoot`.
The next `d−1` calls are the parents in §3. The next pair is
exactly the pair seen by `draw0`. Thus there are `545+d` calls
*before* that draw. The first draw belongs to the next stage.
This proves the two counts 544 and `4+a+b` of
[candidate_stages](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationStages.lean#L18-L34)
on this prefix. Section 4 gives ordinary costs from PC 6496 up to
the layers entry at 8176.

To see why these are occurrences, unfold
[execute](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L203-L223). A successful
run must have enough fuel for every step before its successful
exit and cannot use a fault branch. An ordinary step followed by
the pure charge gives exactly the tail list by `calls_bind`. At a
HASH the list instead starts with the actual input and continues
at `writeHash s (h q)`. Mapping to the output of
[Submission.run](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Programs.lean#L70-L77) and
[machinePrograms](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29ColumnContest.lean#L46-L51)
preserves this list. Thus each appeal below to a register and
memory relation at an ECALL gives that exact occurrence with that
reply. No sorting, deletion of repeats or choice of another input
with the same reply is permitted. If the preceding public prefix
has list `P`, a query at local offset `i` has global offset
`P.length+i`. Its first public stamp is the least equal-query
index up to this offset in the concatenation, including `P`.

## 2. Forty-six rows

### 2.1 Sites, degrees and queries

Start with `u₋₁ = o`. For `j = 0,…,45` put

```
bⱼ = (r / 2^j) mod 2
zⱼ = 2 uⱼ₋₁ + bⱼ
uⱼ = zⱼ mod 2049
vⱼ = (zⱼ XOR 1) mod 2049.
```

The XOR is on the integer **before** reducing. Equivalently
`vⱼ = (uⱼ + 1 − 2bⱼ) mod 2049` with integer subtraction.
The two siblings are distinct. Their ordered children at the next
row are indexed by doubling the site modulo 2049 and then adding
zero or one modulo 2049. In particular at the first two rows there
is no wrap. The two half sites are `2o,2o+1`. Under the selected
half `u₀` the quarter sites are `2u₀,2u₀+1`.

Let `Aⱼ` for `j < 45` be the cap in the following table.

| Rows | Cap | Number |
|---|---:|---:|
| 0–3 | 7 | 4 |
| 4–7 | 6 | 4 |
| 8–31 | 8 | 24 |
| 32–43 | 7 | 12 |
| 44 | 11 | 1 |

Use `nⱼ = Aⱼ` there and `n₄₅ = 13 + D₄₆`. The latter is in
`[13,35]`. The mate cut at every row is `Dⱼ`, including row 45
where it is at most 13. See
[the caps](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingCaps.lean#L25-L33),
[the byte prefix](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageData.lean#L81-L84)
and [the alphabet](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29Alphabet.lean#L6-L36).
The value 35 in [the fixed-work bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsTrace.lean#L73-L80)
is a cap on the whole guarded chain. The verifier uses the actual cut.

Define one ring call at row `j`, site `i`, degree `e` and nonce `ν`
with operands `x,y < 2^129` by the integer

```
S = (e+1) · 2^8 + i · 2^14 + j · 2^26 + ν · 2^32
R = 231 + p · 2^8 + S · 2^64 + y · 2^254 + x · 2^383.         (1)
```

By default `ν = y = 0` for unary calls. From answer `a` retain

```
C_ρ(a) = (a mod 2^121) + ((a / 2^128 mod 2^64) mod ρ) · 2^121.
```

For this verifier use `ρ = 135` precisely on the selected row-45
call at `e = 34`, and `ρ = 131` everywhere else.
Let `U(j,i,n,x)` append the `n` unary queries at degrees
`n−1,…,0`, replacing `x` by the retained answer after each.
In particular `U(j,i,0,x)` appends nothing and returns `x`.

For rows **45 down to 0**, in this order, perform the following.

1. For row 45 take `x = F₁`. For any other row append the pair call
   at `(j,uⱼ,Aⱼ)` with the ordered pair returned by row `j+1`.
   Only at `j = 1` set `ν = F₁₃₈`. Take `x` to be the retained answer.
2. Run `X = U(j,uⱼ,nⱼ,x)`. Then run
   `Y = U(j,vⱼ,Dⱼ,F_(2+j))`.
3. Return `(X,Y)` for bit zero and `(Y,X)` for bit one.

For the first two rows this is literally
[quarter, half and unary](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsAddress.lean#L102-L117).
The position is below `2^37`, both half sites below 128 and both
quarter sites below 256. The Lean structure in [Ring.unique](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsAddress.lean#L12-L55)
has row below 2, site below 256 and degree below 8. Here is
the wider statement on paper. For `j<46`, `i<2049`, `0≤e≤34`,
`ν<5`, `p<2^48` and `x,y<2^129`, equality of (1) determines
the entire tuple.

Write `bits(a,s,n) = (a / 2^s) mod 2^n`. The summands for
`e+1,i,j,ν` use respectively bits 8–13, 14–25, 26–31, 32–34
of S, since `e+1≤35<64`, `i<4096`, `j<64` and `ν<8`. Thus
`S<2^35`. The contribution below y is less than `2^99`,
below x it is less than `2^383`, and the block fits 512 bits.
The inverse is

```
p = bits(R,8,48)         S = bits(R,64,35)
y = bits(R,254,129)      x = bits(R,383,129)
ν = bits(S,32,3)         j = bits(S,26,6)
i = bits(S,14,12)      e+1 = bits(S,8,6).
```

This works even for site 2048 and degree 34. It uses no
hypothesis on how the table answers a request.
For any one row the mate branch cannot supply the selected pair
packet. The pair degree is reached only by that pair call and the
unary degrees on that site are strictly smaller.

### 2.2 Why this is the image's list

Use [forward, ringPair and ring](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L15-L37).
Addresses prefixed by `0x` in this paragraph refer to the old PCs
for the [inherited words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29Images.lean#L207).
The check below reassembles them using the indicated register
operations. The loops are local to the slices except for the relocated
jump and back edge supplied by `ring`. More explicitly, here
are all the copied intervals, half open. For a PC u in a
source interval starting at a and placed at b use `b+(u−a)`.

| Old interval | New interval | Words |
|---|---|---:|
| `1f44–1f84` | 6512–6576 | 16 |
| `1f8c–2034` | 6584–6752 | 42 |
| `2038–2058` | 6756–6788 | 8 |
| `205c–20d4` | 6808–6928 | 30 |
| `20d4–221c` | 6928–7256 | 82 |
| `2220–2234` | 7260–7280 | 5 |
| `2244–225c` | 7284–7308 | 6 |

The left column is hexadecimal and the right addresses are
decimal. To derive the placements start at 6496, add four
words for the nonce load and shift, and insert two words
for the cap address after the first interval. PC 6752 jumps
to 6928, over the 43-word pair code. This includes five
inserted words at 6788 for the conditional nonce and store.
PC 7256 branches to 6756 on signed `x9≥0`. PC 7280 sets
the kind and 7308 starts the inline merge. Thus the walk
starts at 6588, the guard base through wide comparison target
is at 6704–6748 inclusive, the mate skip at 7096, the six
ordering moves at 7220–7240 inclusive and the six argument
moves at 7284–7304 inclusive.

**Forward table.** Load field 138 from `0x3120` into `x30` and
shift left 32. The header occupies `4096`, the fixed zero word 4112.
The call registers `x5,x10,x11,x12` are `0,4096,64,4160`. Load
`o,r` from 4368 and 4360, initialize `x23 = 2049`, and put the
cap pointer at `base+8470`. Just before iteration `j` at `0x1f90`,

```
x6 = uⱼ₋₁     x7 = r / 2^j     x8 = 5184 + 8j     x9 = j.
```

The low bit and a shift form `zⱼ`. `x27` holds its XOR mate.
Both are below 4098, so the two unsigned comparisons use at most
one subtraction each. Halfword stores at 0 and 2 give `uⱼ,vⱼ`.
Byte stores at 4, 5 and 6 give the bit, the table cap and the digit.
The unused byte at 7 is never read. The cap data come from bytes
712 through 757 of [ro](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29Images.lean#L20). The digit
address is `5120+j`. The increment and unsigned comparison give the
invariant or stop at 46. The writes occupy `[5184,5552)`.

**Guard entry.** Back up to row 45. Load the three limbs of `F₁`
into `x13,x14,x15`. Set `x19 = 8192+1472` at the record for `F₄₇`.
Write `B(j,i) = j · 2^26 + i · 2^14 + 256`. At old PCs
`0x2004..0x2030`, `x29 = B(45,u₄₅)`, `x28 = x29 + 256 n₄₅`
and `x24 = x29 + 256 · 34`. The digit `D₄₆` comes from 5166.
The new jump skips the whole pair block on this first row.

**Pair entry on every later row.** The previous row has left an
ordered pair in the triples beginning at `x13` and `x16`.
Set `x29 = B(j,uⱼ)` and `x28 = x29 + 256 Aⱼ`. The extra words
copy `x28` into `x7`, OR `x30` into that copy only for `x9 = 1`,
and store it at 4104. In particular the nonce does not enter `x28`.
The five stores at offsets 24, 32, 40, 48, 56 in the request are

```
y₀ << 62
(y₀ >> 2) OR (y₁ << 62)
(y₁ >> 2) OR (y₂ << 62) OR (x₀ << 63)
(x₀ >> 1) OR (x₁ << 63)
(x₁ >> 1) OR (x₂ << 63).
```

Here a subscript numbers the 64-bit limb, the top limb is a bit and
shifts return 64-bit words. Their bit ranges give (1), equivalently
[the packet words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingPacket.lean#L13-L32).
HASH at `0x20ac` uses that packet. The receive sequence loads the
first two reply words and reduces the third modulo `x3`.
In the three copies the HASH PCs are 6888, 6992 and 7156.
Four words later, at 6904, 7008 and 7172 respectively, the
word `0x02337333` has opcode 51, high seven bits 1, function
7, destination and first source x6 and second source x3.
It is unsigned remainder by a positive divisor. It keeps
57 bits of word one and appends the low seven bits of the remainder.
The rest goes to `x15`. This is `C_ρ` by
[nextParts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingResult.lean#L36-L44).
The radix register is 131 on every pair entry.

**Selected chain.** With `n > 0` steps left, `x28 = x29 + 256 n`
and the triple at `x13` holds the current label. Old PC `0x20d4`
subtracts 256 first. The comparison with `x24` now succeeds at
degree `n−1 = 34` of row 45 on its selected site, possible just
when `D₄₆ = 22`. For every other row, even the row field differs.
The equal case sets `x3 = 135`. Store `x28` at 4104 and set the
second operand to zero, giving the unary instance of (1). After
HASH at `0x2114` and the same projection, `0x213c` restores 131.
The unsigned comparison `x29 < x28` repeats exactly when there is
another step. Since all `nⱼ` are positive the unconditional first
iteration is correct.

**Mate chain and order.** Save the selected result at `x20..x22`.
Load `F_(2+j)` at `x19 = 8192+32(1+j)` into the first triple.
Use `x29 = B(j,vⱼ)` and `x28 = x29 + 256 Dⱼ`.
The equality branch at `0x217c` skips the whole mate chain on
zero, retaining exactly that mark. Otherwise each pass subtracts
256, stores the unary packet, uses HASH at `0x21b8` and projects
with 131. Its back edge compares the base with the degree word
of the last call. Copy the saved selected triple to `x16..x18`.
For bit one the mate is already on the left. For zero perform the
six moves at `0x21f8..0x220c` to put it on the right and restore the
selected result on the left. Decreasing `x19,x8,x9` by 32, 8 and
1 establishes the next row. After row zero `x9 = 2^64−1`, so the
relocated **signed** BGE against zero fails and the loop ends.

All these calls preserve the two fixed words of the request and
the four call registers. Only the request and reply at
`[4096,4192)` and the forward table have been written since PC 6496.
Thus the position, owner, token, profile, signature records and
constant arrays remain readable. The proof uses
[the call convention](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L164-L181)
for each occurrence.

### 2.3 Degree convention on the signing side

In (1) the degree is one less than the six-bit lane. This convention
also gives the following local check on the supplied signer image.
[The generator](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L686-L710)
uses [Sign words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29Images.lean#L118-L155) at old PCs
`[0x2ecc,0x31f0)`. The 201 words occur verbatim at
`[0x69cc,0x6cf0)` of [SignImage2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignImage2752.lean#L19-L33).

At the guard site `x4 = B(45,i)`. The seed word at `0x301c` adds
`8192+768 = 35 · 256` to this base. The answer's low 128 bits
supply the seed value. The code at `0x3064` sets `x3 = 135` and
jumps to capture. With equality to the desired cut, capture saves
the present value. While `x28 > x4` the next call subtracts 256 at
`0x3130`. Thus the first unary reduction uses degree **34** with
the wide radix. The code at `0x3190` resets 131 for the rest.
The verifier starts at the disclosed cut and has no seed call.
This agrees with [the serial](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingMark.lean#L13-L22),
[base](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingBatch.lean#L34-L42),
[Begin.seed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingBody.lean#L15-L27),
[chain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingChain.lean#L19-L24) and
[action](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29RingDescent.lean#L29-L30).
For example at cut 34 the first verifier call is already degree 33
with radix 131. This is a local statement about the copied block.
It does not establish that the current signing program reaches it
with the required state or emits the resulting bytes.

## 3. Through the owner path to the first upper draw

### 3.1 The actual ordered root

Let `(x,y)` be the final ordered pair of §2. Immediately after
the back edge fails, old PCs `[0x2220,0x2234)` form the second
header word `p + o · 2^48`. The OR is exact since `p < 2^37`
and `o < 64`. The new immediate is `5 · 2^8`. The six increasing
moves at `[0x2244,0x225c)` shift both triples one register down,
without overwriting a source before its use. Thus
[PathMerge.Args](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PathMergeCode.lean#L19-L43) holds for
`(5 · 2^8, p + o · 2^48, x, y)`. The actual request is

```
5 · 2^8 + hi(x) · 2^40 + hi(y) · 2^41
+ p · 2^64 + o · 2^112 + lo(x) · 2^128 + lo(y) · 2^256,        (2)
```

where `hi` and `lo` split at bit 128. This is exactly
[Root.packet](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsAddress.lean#L58-L82).
It is distinct from (1) by its low byte. If descent identifies
**this packet** with a selected root packet, then
[Root.unique](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsAddress.lean#L83-L100)
identifies the position, owner and both full labels in order.
Equality of reduced outputs by itself does not give that premise.

A detail about the inline merge matters here and later.
[PathMerge.code](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PathMergeCode.lean#L97-L120) ends in a
return. The verifier inserts only `prepare ++ [0x73] ++ reduce`.
Use the first 17 ordinary instructions as in
[prepare_steps](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PathMergeSteps.lean#L29-L47), the HASH
occurrence, and just the first ten instructions of
[reduce_steps](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PathMergeSteps.lean#L51-L65) before the return.
Both named theorems have a 29-word `CodeAt` premise. They
cannot be applied as stated to the inline version. The
following argument reuses the two straight-line proofs.

Let a be the address of the first word of
[`Verifier.merge`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L28-L37).
Take `CodeAt image a (prepare ++ [0x73] ++ reduce)`,
a state s with PC a, and `Args s pair`. Here a=7308
for the root and a=7768 in the path loop. These offsets
follow from the preceding table and the 11 initialization,
57 sibling, 13 order and six parent-header words after
7420. For the other uses in the upper path only the
placement changes.

1. `CodeAt.sub` at index 0 with length 17 gives `prepare`.
   Apply `symRun_reloc pre` with its trivial obligation.
   As in lines 38–39 of the prepare proof the resulting
   state is `ready s a` at a+68, after 17 steps and 17
   cycles. Index 17 of the **28-word** list is `0x73`.
   `CodeAt.fetch_at` there gives ECALL. The proofs of
   valid hash arguments and the equality to `pair.query`
   use the state and `header_word` alone after that fetch.
2. On answer v the successor `reply s a v` is at a+72
   with x12=4160. Use `CodeAt.sub` at index 18 with
   length 10. The endpoint is 28, so the shortened list
   suffices. The load obligations of `post` hold at
   4160, 4168 and 4176. Apply `symRun_reloc post` and
   the same `bv_reloc_off` equality as in the reduce proof.
   The intermediate `run` now gives ten steps and 13
   cycles ending at `reduced s a v`, PC a+112. Stop
   **before** its last `trans (Steps.of_ret …)`. There
   is no fetch at index 28 in this argument.
3. [`result` and `frame`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PathMergeSteps.lean#L67-L102)
   concern the state `returned`. They have no code premise.
   That state is `reduced` with only its PC changed. Erase
   `setPC` under every register and memory read, retaining
   the PC from step 2. Although x1 is in the listed
   clobbers, neither straight-line part writes it and
   `writeHash` leaves it alone.

In detail the first part writes
the two packed header words, two low limbs of each operand and two
zero words, and installs the same call ports as in §2. The second
loads three reply words and computes

```
M(a) = a mod 2^120 + ((a / 2^128 mod 2^64) mod 131) · 2^120
```

in `x11:x10` and clears `x12`, as in
[parent_value](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PathMergeCode.lean#L74-L82).
Only `x5,x6,x7,x10,x11,x12` can change in addition to the PC and
the 96-byte request and reply area. The PC advances 112 bytes,
without using `x1`. In particular a path merge returns a current
node below `131 · 2^120 < 2^128`.

### 3.2 Owner cursor

Start at 7420 with `x = M(h(ownerRoot))`. The
[owner code](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L71-L88)
initializes the current node `x21:x20`, index `x22 = o`, exclusive
height `x25 = d−1`, kind `x26 = 6 · 2^8`, address `x27 = p`,
height `x28 = 0` and cursor `x24 = 0x5000`. After setting
x5 to 4096 it loads o, d and p at offsets 272, 280 and 224
respectively. The subtraction follows the d load.

For slot `j = 0,…,d−1` take `m` from the beginning of
[moduli](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageData.lean#L59-L79). These are 256, then
`d−4` copies of 16, then 512, 512, 128. At entry the index is
`i = o / 2^j`, height is `j` and the cursor is `0x5000 + 32j`.
Every modulus here is a power of two. By
[sibling](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L39-L69) and the bounds of
[Accepted bytes](Uniform2754WorkerThreeBytes.md) §4.1, the other
operand is `y = m F_(144+j) + x mod m`. Both operands fit 128
bits. The cursor advances by 32. `orderPair` gives `(l,r') = (x,y)`
for even `i` and `(y,x)` for odd `i`. Both high bits are zero.

If `j < d−1`, issue exactly the following parent call and replace
`x` by `M` of its reply.

```
6 · 2^8 + (i / 2) · 2^16 + j · 2^28 + p · 2^64
        + l · 2^128 + r' · 2^256.                               (3)
```

This follows by the shift before forming the header and the inline
merge just proved. The header fields are disjoint since `i/2 < 32`
and `j < 5`. Neither the merge nor the next sibling disturbs the
bound or address registers. Incrementing the height proves the
next invariant. The post-tested loop executes `d−1 ≥ 3` times.
At `j = d−1` only the last sibling and order run. Thus the index
is the remaining bit, the cursor is `0x5000 + 32d` and the
ordered pair is in `x12,x13,x15,x16` on entry to `layers`.

The [layer initialization](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L97-L105)
and [first draw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L18-L25) preserve
these four words until their stores. The cursor is saved at 4400.
With x23=0 the loads at 4320 and 4328 give p and lf0.
Word nine of the control row supplies shift 9.
Using [control row 0](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageData.lean#L30-L44), the
next request is

```
4 + lf0 · 2^12 + (p / 2^9) · 2^64 + l · 2^128 + r' · 2^256.    (4)
```

This gives the actual first offer operands. The following
decoding completes the case split for the whole prefix.

* The [message words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29MessageWords.lean#L11-L20)
  start with 3. Words 1 and 2 give the 92-bit salt and
  words 3 through 6 give the original 256-bit message.
  The low bytes for the message, (1) and (4) are 3, 231
  and 4. Both (2) and (3) have low byte zero. Their next
  bytes are 5 and 6 respectively. Thus equality between
  different classes is impossible.
* In (3) read `bits(q,16,12)` for `⌊i/2⌋`,
  `bits(q,28,12)` for j and `bits(q,64,64)` for p.
  The operands are `bits(q,128,128)` and `bits(q,256,128)`.
  These ranges are disjoint by the bounds above. Equality
  identifies this parent address and both ordered children.
  The bit of i before the shift is supplied by the path,
  not encoded separately in the parent header.
* In (4) take `bits(q,12,9)` for lf0, `bits(q,64,64)`
  for `⌊p/2^9⌋` and the same two operand slices. Here
  `lf0<512`. Combining the quotient with lf0 recovers p.
  This identifies the tuple even when the children coincide.

These are injectivity statements for packets. They do not
assume an inverse for an answer or its projection.

### 3.3 A sufficient descent rule

Three inputs suffice for a pointwise descent.

* **A.** Fix the selected pair for (4), the selected path for
  the index `o` and the selected root packet of owner `o`,
  all from the same reference at this place.
* **B.** The actual draw packet equals that selected packet.
* **C.** At each selected path parent and that owner root
  assume the following implication for the corresponding
  actual query, using its public stamp even on a repeat.

> If its retained reply is the specified output, its request
> equals the specified generating request.

It suffices for this implication to hold locally at the appropriate
kind, address and site. For example, it follows if every matching
reply there is from an examined generating request and there is
just one such examined request with that output. Exclusion of other
origins must include an earlier public use of the same request.
A different rule which charges an exceptional use gives the same
conclusion on the remaining rows of the comparison.

By (4) identify its two operands. The remaining bit of the index
identifies the last sibling and the preceding parent output. Apply
the implication to that actual parent. By (3) obtain both children
of the parent. Undo that edge using the preceding bit of `o`.
Repeat through all `d−1` parents. The final output so identified
is the one from (2). Apply the root implication and `Root.unique`.
This proves correspondence of the two ordered ring endpoints and
all `d` siblings under exactly those local premises. By the path
inverse in Accepted bytes their `d` wire slots also agree.
The bit argument is valid when two numerical children happen to
coincide. A rule that recognizes only (1) has no owner root case
and cannot justify the last application.

### 3.4 One owner history at a fixed place

**Claim on the signer alone.** Fix the key and answer table.
Take a paid visit at p with the live inputs of
[Lower inputs §1](Uniform2754WorkerThreeLowerInputs.md#1-statement),
including the saved top or its replay, correct count banks and
the indicated labels, seeds, indices and memory layout. Require
the relevant calls to finish, with a successful owner return.
Write τ for the remainder of the HT0 leaf sibling modulo 54398.
Record the owner offers in order, including every earlier
decline on either pass. Then

1. Each offer asks (4) on its own ordered children. Exactly
   one answer satisfies `(judgeAll 0 τ).ok`. This is the last
   offer, on the returned pair.
2. On any such visit at p the examined owner entries, offers,
   answers and choices coincide. In particular both τ and the
   accepted HT0 word are independent of the requested owner,
   route and lower cuts.

**Which carry.** By
[Upper inputs §6](Uniform2754WorkerThreeUpperInputs.md#6-repeated-visits)
through the HT0 **tree**, the position fixes each higher suffix,
then the selected HT0 pair and the path at lf0. The offer made
by that tree is for HT1.
[Signer slots §4.2](Uniform2754WorkerThreeSignerSlots.md#42-three-kinds-of-write)
therefore gives τ at `x2+32 = 0x18f0` before any owner offer.
[Upper inputs §5.3](Uniform2754WorkerThreeUpperInputs.md#53-two-memory-intervals-across-the-calls)
preserves this word. No HT0 draw result has been used.

**One invocation.** Use hexadecimal PCs in this table.

| Height | Offer | JALR to 20ec | Resume, pass zero | Resume, pass two | Tree return |
|---|---:|---:|---:|---:|---:|
| 4 | 7b40 | 7b94 | 7798 | 7a54 | 7190 |
| 5 | 8324 | 8378 | 7f7c | 8238 | 7248 |
| 6 | 8b88 | 8bdc | 87e0 | 8a9c | 7300 |

The [launch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L886-L902) clears
the refusal count. The [owner tree](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/owner_image_2752.py#L132-L155)
saves the link and initializes a separate
[offer count](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/owner_image_2752.py#L14-L19) of 722181.
It uses `_batch(a, False)` and
[`_offer`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L853-L904) with the
owner control block. Thus [Selection §5](Uniform2754WorkerThreeSelection.md#5-selecting-at-the-root)
applies here. The budget test precedes the decrement and call.
The two child loads at each of x17 and x18 put the ordered
values into x12,x13 and x15,x16. With p at 4320 and lf0 at 4328,
[Upper inputs §5](Uniform2754WorkerThreeUpperInputs.md)
gives exactly (4) and callback status 1 exactly on a good answer
for τ. The refusal counter starts at zero and the fourteenth
refusal stops the search.

The saved registers include the phase, both pointers and x26.
Of the callback results, 4 propagates, 0 can resume only with
budget left, and 1 leads either to selection or to a miss
when the phase is zero and x26 is nonzero. A veto also ends
this invocation. Consequently every offer with a successor
had status 0. Neither switching passes nor filtering duplicates
can put a further offer after a good answer. The only exit
with tree result 1 reloads the same two children after status 1.
This proves part 1, including existence, on the successful
return. It says nothing about a concatenation of retries.

**Local Lean results.** For comparison, at
`94ce68bda637bea066149b6cd698f8e7364dab71` the sign image
and these generators are unchanged. See the
[PCs](https://github.com/bramcohen/shrincsplus-ring-golf/blob/94ce68bda637bea066149b6cd698f8e7364dab71/src/SignOwnerOfferCode.lean#L16-L31),
[register and entry conditions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/94ce68bda637bea066149b6cd698f8e7364dab71/src/SignOwnerOfferCode.lean#L90-L109),
[packet](https://github.com/bramcohen/shrincsplus-ring-golf/blob/94ce68bda637bea066149b6cd698f8e7364dab71/src/SignOwnerOfferHash.lean#L26-L36),
[`drawn_iff` and `status`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/94ce68bda637bea066149b6cd698f8e7364dab71/src/SignHT0Callback.lean#L19-L46)
and [`Exit` and `Done`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/94ce68bda637bea066149b6cd698f8e7364dab71/src/SignHT0Return.lean#L17-L52).
[`issued_bounded`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/94ce68bda637bea066149b6cd698f8e7364dab71/src/SignOwnerOfferRun.lean#L20-L53)
gives one offer including HASH, screen and restore, with
[`unpaid`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/94ce68bda637bea066149b6cd698f8e7364dab71/src/SignOwnerOfferRun.lean#L63-L69) for zero budget.
At a paid offer x3 is `0x100000`, x2 is `0x18d0` and the saved
link is as in the table. The two 32-byte entries are aligned,
at or above `0x104000` and end by `0x800000` by Selection §2.
These are the pointer bounds for `Pair`. The HT0 count table
is required at entry. These source results concern individual
exits. The induction over the search and visits here is on paper.

**Changing the ticket.** Use
[Lower inputs §§2–4](Uniform2754WorkerThreeLowerInputs.md#4-replay-at-fixed-p).
The position determines d. The row-two endpoints agree because
a different capture on rows 45 down to 2 changes no operand.
All active menu flags are cleared. Induct on the selector
operations. At a tip the same owner and index give the same
two half indices by the enumeration P there. On a miss, the
only changes with the ticket inside a cache record are to the
mark at offsets 24, 32, 40. Until opening, the menu reads
endpoints at 0, 8, 16, links at 48 or 52 and flags at 56.
The same records become live, so hits agree too. Hence the
same requests complete the same entries. All duplicate, reuse
and filtering tests agree. On an offer, part 1's packet and
test use equal data by this induction, with both counters
equal before and after the call. This proves part 2 through
the successful return, including entries later discarded.
The comparison permits different execution times. For replay
on another table require agreement on the calls actually used
to supply this history, including setup and all preceding live
inputs. Agreement just on the final pair would not suffice.

### 3.5 What remains to apply descent

Use a successful verifier exit as in §1. The input to the
argument at PC 6496 is supplied by Accepted bytes §§2–3.
The tests in §5 start at a constructed state. They are
independent checks of instruction intervals.

**A. Source of the selected records.** Suppose a sign entry
really returned a signature on a paid visit at p.
[Signer visit §§2–5](Uniform2754WorkerThreeSignerVisit.md#1-successful-issues)
supply the entry and preservation conditions of §3.4 and
[Signer slots §1](Uniform2754WorkerThreeSignerSlots.md#1-local-claims-and-their-assumptions)
on that invocation. Selection §§4–5 supplies one selected
entry at **every** owner and nonroot join, linked to the
returned pair. In particular its final offer, the selected
path for its own o and the two half links at its tip are
actual data of that execution. The path reads those pointers
in reverse wire order and writes the d quotients at F144
through F_(143+d). By
[Lower inputs §5](Uniform2754WorkerThreeLowerInputs.md#5-exactly-what-the-opening-sends)
the issue contains the guard at degree `13+D₄₆` in F1, the
opposite half and quarter marks in F2 and F3, the row 2
through 45 marks in F4 through F47 and the selected quarter
nonce in F138. Signer slots §§5–6 gives the packed output.

By §3.4 the **same selected tree** gives a reference path
and root packet for a different submitted owner at p. The
corresponding lower marks can be defined at the submitted
turns and degrees by the recurrences of Lower inputs. This
does not say those marks were sent. For actual release or
byte binding, identify a successful entry of the real log,
its ticket, time, reply and the values in question.
[Opening grant §2](Uniform2754WorkerThreeOpeningGrant.md#2-exactly-the-helpers-of-a-processed-prefix)
counts processed lookups, including a present opening with
a failed payload. Such a helper alone is insufficient evidence
of delivery. A verifier success at p alone gives no successful
sign entry there. A comparison using a separate reference
must supply its construction and agreement on the used sites.

**B. Equality at the draw.** The verifier supplies the actual
packet (4), a valid decoding with the submitted leaf carry
and `Coverage.wide` by
[Upper trace §§1–3](Uniform2754WorkerThreeUpperTrace.md#3-draw-sibling-and-coverage).
For HT0 suppose the ordered last three endpoints and the leaf
sibling agree with the reference. Require also the two local
step conditions of [Upper cuts §1](Uniform2754WorkerThreeUpperCuts.md#1-one-leaf).
They identify a matching projected result from step s when
`s+1 ≥ b[c]` and exclude use of the live predecessor at
`s=b[c]−1` for positive b[c]. That note uses b for the
selected chain index. Then its §§3–4 give the selected word
and literals. The word is screened by §3.4 here. Sibling
equality gives its residue τ by Accepted bytes §4.2.
Hence the submitted answer passes the issuer's judge by
[Upper cuts §5](Uniform2754WorkerThreeUpperCuts.md#5-from-rank-to-the-incoming-pair).

Two further conditions are essential. Require agreement of
the compared answer with the recorded answer on examined
draw packets and exclude any **unexamined** packet used
here attaining that word and carry. The submitted packet
must then be examined, and its answer passes the test in
that very history. By §3.4 this identifies the last offer.
For many invocations on the same table, use
[Signer visit §6.3](Uniform2754WorkerThreeSignerVisit.md#63-many-calls-one-selected-packet).
The good packet set is a singleton across all answered
offers at p, even when several occurrences are good.
Take any successful return there as the reference for B
and C. Its history includes every earlier completed entry
at that same site, with the same operands. The occurrence
times and the actual releases remain separate.
Equation (4) now identifies both operands. The argument
cannot invert the draw from its word and carry alone.
Upper cuts §5 counts `2^112 · 128070` compatible answers.

**C. Parent and owner-root origins.** For each nonroot site
use precisely the packets completing entries at this site
in the fixed successful invocation, including discards.
On an examined packet require agreement with that answer.
If its M from §3.1 equals the selected output,
[Selection §6](Uniform2754WorkerThreeSelection.md#6-repeats-and-identification-on-the-examined-part)
identifies its generating entry even across reuse and
filtering. For an owner this uses the one final root call
per completed tip. Exclude a hit on that same selected M
by any other packet used at this site. This proves the
implication of §3.3 for each required call.

For B and C use the **first public occurrence** of each
request, including one before the reference issue. Transfer
to a later occurrence by the fixed table or cache as in
[Lower descent §§1.1–2](Uniform2754WorkerThreeLowerDescent.md#11-first-reads).
A private signer call alone does not set that time. A
comparison that permits failures must cover the excluded
origins and any disagreement at those times, with the
actual law of the history and its available releases.

**Boundary.** Together these implications give the two
ordered ring endpoints and the d siblings of §3.3. To pass
from there to the 46 ring marks, guard and nonce use Lower
descent §§3–5 with its separate menu, public history,
availability and first-read hypotheses. To bind bytes for
a particular log entry one still needs the same message
and salt and all remaining fields of Signer slots §7.
The global log and replay conditions, descent above HT0,
and prices for exceptional uses remain inputs here.

## 4. Counts

Put `g = D₄₆`. The selected unary count is
`4·7 + 4·6 + 24·8 + 12·7 + 11 + 13 + g = 352 + g`.
There are 45 pair calls and `147 − g` mate calls. Thus (1) costs
exactly 544 blocks, independent of the cuts. Equations (2)–(3)
add `1 + (d−1) = d` blocks.

For ordinary cycles count M operations as four and the other
ordinary instructions as one, with HASH separate. See
[instructionCycles](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L148-L154) and
[the block price](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Parameters.lean#L44-L49).
The final back edge at PC 7256 falls through to 7260, the start
of the owner header setup. Define

```
J = Σⱼ ([zⱼ ≥ 2049] + [(zⱼ XOR 1) ≥ 2049])
w = number of set bits of r.
```

| Part | Ordinary cycles | Derivation |
|---|---:|---|
| Entry and guard setup | 44 | 4 nonce words, 16 header, 2 address, 1 loop bound, 20 guard and 1 jump |
| Forward iterations | `46·19 + J` | Each body has 21 words including two optional subtractions |
| Pair calls | `45·44 + 1` | 42 words before optional OR, less HASH plus 3 for REMU. One row takes the OR |
| Selected unaries | `29(352+g) + [g=22]` | 28 words less the optional wide setup and HASH plus 3 for REMU |
| Save, mate setup, order and loop test | `46·30 − 6w` | 15 setup, 14 order and advance, 1 back edge. A set bit skips six moves |
| Mate unaries | `27(147−g)` | 25 words less HASH plus 3 for REMU |

This sums to `18456 + 2g + [g=22] + J − 6w ≤ 18593`.
Only the copied subintervals use old PCs. In the actual image the
ring portion up to this boundary contains 191 static words
starting at 6496. The root header and its inline merge occupy
the last 40 words of the 231-word `ring` listing. Counting the
stages at this boundary keeps the root call with its path budget.

For the owner use 12 header moves and loads plus 30 ordinary cycles
for the inline merge, then 11 for owner initialization. At each of
the `d` power-of-two slots the sibling costs 24. This is six setup,
a branch, a mask and seven expansion instructions with three products.
The order costs eight plus one for an odd index, because the odd
case takes a jump past the even moves. For each of the `d−1` parents
add six header instructions, 30 ordinary merge cycles, three updates
and one back edge. Thus from 7260 up to 8176 the ordinary cost is

```
42 + 11 + 32d + popcount(o) + 40(d−1)
  = 72d + 13 + popcount(o) ≤ 451.
```

Adding `130(544+d)` accounts for the HASH cycles of these two
stages. This omits the earlier digest, position, digits and unpack
work, and stops before layer initialization. It is not a bound for
the whole verifier.

## 5. Reproduction and scope

From the public repository root run

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeRingTrace.py
rev=a37ff80d8f24f108da3adcf070232593c1848c4c
git show "$rev:src/Alias29Images.lean" "$rev:src/SignImage2752.lean" |
  python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeRingTrace.py --images
```

The first command checks the two child cases at each of 2049 sites,
all 23 guard values and the four profiles with all their owner
indices. The second additionally checks the 46 cap bytes, compares
all 189 inherited verifier words with the operations in §2 and the
owner header, and locates the 201 copied signer words with the
degree checks in §2.3. The script imports the
[earlier integer check](scripts/Uniform2754WorkerThreeBytes.py).
The local step proof above uses the public instruction definitions.
These commands do not execute either whole image.

For the relocated instruction and prefix check, use the
[public verifier export](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/docs/VerifierImage2752.md#L68-L82)
at the same revision, then run

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeRingImage.py .build/verify
```

[The check](scripts/Uniform2754WorkerThreeRingImage.py)
requires the published digests of both image files. It
compares all 231 ring words at their **new** addresses and
both inline merges against the operations above. Using the
[local instruction reader](scripts/Uniform2754WorkerThreeSignerSlots.py),
it starts at 6496 with synthetic record values and the
actual alphabet tables. It checks every request in order
through the HASH at 8280, every forward-table row, the
signed loop exit, cursor and link preservation, the regions
written and both ordinary cycle formulas.

The 255 cases visit every guard index, covering all 23
values of g, with four wide cases. Cycling through the
four profiles visits all 144 (profile, owner) combinations.
The cases pair one guard index with one such combination. All 140313 synthetic requests, including
the 255 first draws, agree with a separate evaluation of
(1)–(4) under Python 3.11 and 3.14. The check constructs
states at the cut directly. It does not assert that each
is reached from a valid signature or that any suffix accepts.
A separate [check from verifier entry](Uniform2754WorkerThreeBytes.md#61-assembled-prefix-and-pin-comparison)
continues 64 unpacked states through the first draw. It
also stops short of requiring acceptance of the suffix.

This supplies the occurrence and record facts for the ring and
owner prefix and equation (4). The later verifier occurrences
continue in [Upper trace](Uniform2754WorkerThreeUpperTrace.md).
Sections 3.4–3.5 identify which signer implications apply
and what is still required on the real history. No
assumption about the absence of an exceptional use has been
charged to a probability budget here.
