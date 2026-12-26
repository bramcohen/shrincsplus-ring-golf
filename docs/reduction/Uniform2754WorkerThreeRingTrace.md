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
quarter sites below 256. In all 46 rows `e+1 < 64`, `i < 4096`,
`j < 64` and `ν < 5`. Thus field extraction recovers every input
of (1), including both operands in order. One divides successively
at bit offsets 383, 254, 64 and 8, then within `S` at 32, 26, 14 and
8. This extends [Ring.unique](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2754CallsAddress.lean#L12-L55)
to these wider row and site ranges by the same integer proof.
For any one row the mate branch cannot supply the selected pair
packet. The pair degree is reached only by that pair call and the
unary degrees on that site are strictly smaller.

### 2.2 Why this is the image's list

Use [forward, ringPair and ring](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L15-L37).
Addresses prefixed by `0x` in this paragraph refer to the old PCs
for the [inherited words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29Images.lean#L207).
The check below reassembles them using the indicated register
operations. The loops are local to the slices except for the relocated
jump and back edge supplied by `ring`.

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
first two reply words and reduces the third modulo `x3`. It keeps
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
The 29-word `CodeAt` premise of the subroutine is unnecessary.
Restrict the prepare proof to its 17-word `CodeAt` and the next
ECALL, and use the relocated post proof on the ten-word suffix.
Equivalently, by inspection of the words, the first part writes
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
height `x28 = 0` and cursor `x24 = 0x5000`.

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
Using [control row 0](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageData.lean#L30-L44), the
next request is

```
4 + lf0 · 2^12 + (p / 2^9) · 2^64 + l · 2^128 + r' · 2^256.    (4)
```

This gives the actual first offer operands. The message, (1),
(2), (3) and (4) have distinct low-byte or kind fields when
compared across these classes. The same proof gives injectivity
of (3) on its displayed tuple and of (4) on `(lf0,p/2^9,l,r')`
by disjoint bit extraction.

### 3.3 A sufficient descent rule

Here is a precise way of using the result without imposing
injectivity on the hash table. Suppose the selected release at
this place provides a specified pair for (4), a path for the
index `o`, and a specified root packet of owner `o`. Assume the
actual draw packet equals the specified draw packet. Assume at
each selected output of a path parent on this route and of that
owner root the following implication holds for the corresponding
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

This supplies the occurrence and record facts for the ring and
owner prefix and equation (4). It leaves the later verifier
occurrences, selection and release, the local implications of §3.3,
and the actual signing and payment laws open. In particular no
assumption about the absence of an exceptional use has been charged
to a probability budget here.
