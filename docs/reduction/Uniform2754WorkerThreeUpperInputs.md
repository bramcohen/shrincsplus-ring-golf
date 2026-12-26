# Upper leaves and screened offers at 2,752 bytes

Paper argument for
[the sign image](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignImage2752.lean#L322-L350)
at `a37ff80d8f24f108da3adcf070232593c1848c4c`.
This supplies the HT leaf data and the actual offer callbacks
used in [Selection](Uniform2754WorkerThreeSelection.md). We use
the same physical indices as [Signer slots](Uniform2754WorkerThreeSignerSlots.md)
and [Upper verifier trace](Uniform2754WorkerThreeUpperTrace.md).
PCs are hexadecimal.

## 1. Claims at the call boundaries

Take x2=`0x18d0`, the loaded sign layout, intact data and seed,
and standard one-block HASH replies from a fixed table h.
For calls on a paid visit use its actual p and four leaf
indices from Signer slots §3, and the target supplied by the
previous path. Take the local routines with enough fuel or
on a completed run. The two count banks start in zero memory
when constructed and are preserved while in use. Section 4
identifies this memory and the local frame.

1. For a tree number t at layer l, all source triples are
   the last three ordered endpoints of the full rows on the
   corresponding leaves. In HT3 every mark of every leaf is
   recorded. In the other layers every mark of the named
   leaf is recorded. Changing that name affects only the
   mark writes, with no change in requests, triples or the
   resulting selection given the same callback data.
2. Every offer issues the actual one-block draw of Upper
   verifier trace §3. Given a valid target carry, the callback
   accepts exactly on [`judgeAll`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Judge.lean#L122-L152)
   success. Exactly its bad branch consumes a refusal. On a
   cutoff and carry hit, including a refusal, the stored
   word is the full rank decode for that draw. After acceptance
   these are the digits for `reveal`.
3. On repeated successful visits with the same suffix of the
   place, the corresponding selected subtrees, examined HT
   histories at those trees, and accepted upper digits are
   fixed as detailed in §6. The proof uses the actual calls.
   It does not impose an offer order from another program.

Use the [generated tree and callbacks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L651-L661)
with [these constants](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L20-L42).
Write P for the number of plain columns, m for `⌈P/2⌉` and
`T[c]` for the width minus one at column c. The values follow
[the checked geometry](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752ScreenCensus.lean#L24-L60).

| l | Leaves | P | T[0] | Other T | Target sum | Leaf entry | Group | Multiply-add | Offer |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 512 | 12 | 53 | 53 | 435 | 3e08 | 3e24 | 4134 | 20ec |
| 1 | 992 | 13 | 42 | 42 | 396 | 491c | 4938 | 4c60 | 2648 |
| 2 | 512 | 12 | 53 | 53 | 434 | 5420 | 543c | 5750 | 2c10 |
| 3 | 412 | 13 | 41 | 42 | 397 | 5e04 | 5e20 | 6164 | 316c |

Here is how to recover the four PC columns. In
[the tree wrapper](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L906-L934)
the jump with link x1 is at tree entry plus 12. Its four
PCs `3754,41f8,4d24,5814` jump directly to the respective
leaf entries. The seven initial leaf instructions include
one load of each of `0x2000` and `0x80000` by LUI. They end
at Group. The last branch before the leaf return targets
Group and each of the two JALs with link x31 in the body
targets Multiply-add. The latter routine occupies the
last 46 instructions of each tree.

For the last column use [the caller](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L853-L889).
The three owner variants load the same target `20ec` by
LUI and JALR, with the JALRs at `7b94,8378,8bdc`. The
other three calls at `3d74,4888,538c` give the remaining
three targets. Add the signed low part to the LUI value
before clearing bit zero. Section 7 checks these operations
in the image, including the branch destinations that are
internal to a tree and absent from the outer manifest.

## 2. Source of the starts

### 2.1 Arithmetic of one multiply-add

Let `K=2^121` and [`P_F`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29TreeMul.lean#L9-L16)
be `131K−33`. In [`_madd`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L111-L165)
take `a,d<P_F` in the unsigned triples x13 through x15 and
x16 through x18, `1≤b≤2^32` in x19 and 131 in x26.
The result is the quotient of `V=ab+d` by `P_F` in x25
and its remainder in x13 through x15.

The three product limbs use the high part of each lower
multiplication. The first addition carries by SLTU, and the
two additions to the middle limb carry separately. Adding
the first carry to the high part of the lowest product
cannot wrap since that high part is below b. The top word
after all additions is exact since `V<(2^32+1)P_F<2^162`.
The low 121-bit mask and shift pair thus implement the split
at K. Write

    q = floor(V/(131K)),     V = q·131K + hK + u
    0 ≤ h < 131,             0 ≤ u < K.

The operand for DIVU and REMU is `V/K < 2^41`. The shifted
bits from the middle word and the shifted top word occupy
disjoint fields. After masking, add `33q` to u in two
words. Here `q≤b`, so this addend and its shift by five
used in forming it are within one word. The tentative value
is `R=hK+u+33q = V−qP_F`. Compare `floor((R+33)/K)` to 131
by adding 33 to the low pair and adding the shifted high
part of that sum to h. The test is exactly `R≥P_F`.
Since `u+33(q+1)<2K`, on correction the high part just
tested is exactly 131. Increment q and keep the low 121
bits of `R+33`, giving `R−P_F`. Otherwise the split at
bit 128 repacks R with the possible carry from `u+33q`.
This proves the claim without any distributional claim
about a coefficient. In particular no primality argument
is needed here.

### 2.2 Groups of leaves

[`leaves`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L240-L321) starts
with x4=0. At each group entry x4 is a multiple of 12,
x3=`0x80000+72·x4`, word 1 of the request at 8192 holds t,
and x11=64. Let `f=x4` and `g=min(12, leaves−f)`.
DIVU and REMU by twelve put `f/12` in x6 and zero in x27.
The cap test gives g in x7. Take the two seed words at
16 and 24. With all remaining payload words zero, the g+1
requests have headers

    1 + l·2^12 + (f/12)·2^16 + j·2^28,    j=0,…,g.

The four terms are disjoint, so this is precisely
[`wirePrfHt`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29TreePackets.lean#L14-L32).
The 32-byte answers starting at `0x4000` form the integer
X with the first answer least significant.

Walk that buffer from the end back to the start in unsigned
32-bit pieces. With current remainder a, use §2.1 with
`b=2^32` and the next piece as d. In this application the
quotient is **strictly** below `2^32` because d is below b.
Replacing the piece by the quotient word is therefore exact.
An induction through the limbs gives the new integer `X/P_F`
and the remainder `X mod P_F`. Repeating `2g+1` times yields
[`coefsOf`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29TreeDiv.lean#L22-L27) in increasing
order in 24-byte slots starting at `0x5000`. This leaves x8
pointing just past the last coefficient.

At leaf `f+r`, x27=r. For column c, the
[polynomial loop](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L342-L359)
uses `b=22r+c+1≤264` and the coefficients in descending
order as the successive addends. Applying §2.1 from zero
gives [`polyAt`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29TreePoly.lean#L57-L65).
In particular these indices are distinct within the group,
including when there are only 21 columns per leaf. This
identifies the starts as deterministic functions of the
group replies. It says nothing about their conditional law.

## 3. Making the full rows

### 3.1 Packet order

Use [the chain loop](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L360-L416).
At column c let x29=s start at zero and x23=`T[c]`. The
first column of HT3 loses one by the comparison with one
on the column index. Before each step and at the endpoint,
x13 through x15 hold the current label, low word first.
All labels are below `131·2^121<2^129`. The header starts
with layer, leaf and column

    l·2^12 + (f+r)·2^16 + c·2^28.

For `s<T[c]` add `s·2^33` and `mask·2^40` as follows. In a
plain column the mask is the high bit of the live label,
and words 4 through 7 stay zero from the start of the column.
In a folded column c=P+i, put `j=T[c]−1−s`.
[`_fold`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L168-L237)
incorporates the high bits of two earlier endpoints at
positions 1 and 2 of the mask and their low 128-bit parts
at words 4 through 7 in order.

Here is the index calculation for that step, against
[`schedule`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2753CountScreen.lean#L35-L49).
Let δ be zero for `i<4`, two for `4≤i<6`, three for the rest.
The initial x21 holds j. For `j≥δ` the code has x21=`j−δ`
on entry to `rotate`. The low nibbles of `0x420415320`
and `0x630315420` give, least significant first,

    0 2 3 5 1 4 0 2 4      for m=6
    0 2 4 5 1 3 0 3 6      for m=7.

Thus `p=(j−δ+offset[i]) mod m`. For δ=3 and j=0 the
intermediate subtraction by two gives the word for −2 and
selects `p=m+2`. In the other cases with `j<δ` the word for
`j−δ` has high bit set. Adding i and masking with one gives
the parity of `j−(δ−2)+swap(i)`, since i is odd among these
columns precisely at 5 and 7. Adding m gives the indicated
slot. The test for δ=3 and j=0 is taken before this parity
test.

For `p<m` load columns `2p,2p+1` with zero padding if
`2p+1=P`. For `p≥m` load `P+2(p−m),P+2(p−m)+1`. Indeed
the adjustment to the doubled index at `absorbing` is
`P−2m`. The odd-row test at `pair` checks exactly the last
unpaired plain column and explicitly pads on that turn.
For δ=0 only plain endpoints are used. For δ=2 the extra
endpoints are among P through P+3, and for δ=3 among P
through P+5. All are already in the current leaf's endpoint
array at `0x6000+24·column`.

The live label goes in words 2 and 3. The packed words
are exactly the one-block [circuit form](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29TreePackets.lean#L40-L52)
of [Upper cuts](Uniform2754WorkerThreeUpperCuts.md) §2.
The call writes the answer at 8256. Retain its low 121
bits plus word 2 modulo 131 times `2^121`. The seven-bit
shift and two pieces of the residue give the new x14,x15,
including the high bit. Increment s. This proves the
invariant from the start through `s=T[c]`. Only the last
index has no outgoing request. The result uses the same
direction of counting as the verifier, which starts later
on a nonempty proper suffix.

### 3.2 Saved outputs and frames

The [mark saves](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L321-L395)
precede that last-index test. There are exactly
`1134,946,1134,945` labels per leaf respectively. For HT0
through HT2, x6 is the difference of the named leaf and
x4, zero exactly on that leaf. A nonzero difference skips
only stores and the destination advance. On equality x24
starts at `0x800000+l·0x10000` and advances by 24 per mark.
For HT3 all leaves write. With `a=945·x4` the initial
addresses are `0x830000+16a` and `0xe40000+4a`. Each
mark advances by 16 and 4 respectively, the latter word
holding bit 128. These are precisely the mark addresses
used in Signer slots §5.

At [column completion](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L417-L436)
store the endpoint at `0x6000+24c`. After P+9 columns, the
nine word loads starting at `0x6000+24(P+6)` read the last
three endpoint triples, with high bits as full words.
The nine stores to x3 give these in order at
`0x80000+72·x4`. Advance x3 by 72, x4 and x27 by one.
If x27 is still below g, continue within this group. If
not, either start the next group with x4 a multiple of
12 or finish. These cases prove the group invariant also
for the short last group. Calls to `_madd` use x31 so
the leaf return link in x1 survives.

The maximum occupied ends of the group reply, coefficient
and endpoint buffers are `0x4000+13·32`, `0x5000+25·24`
and `0x6000+22·24`. HASH uses 8192 for the request and
either the group buffer or 8256 for the reply. The triple
bank ends by `0x80000+992·72`. Using
[the mark bounds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L557-L578)
and Selection §2, none of these writes overlaps a still
needed count bank, position, saved top, signature field,
control record or other layer's marks. Control is reloaded
after the leaf call. In particular both stores of the link
and tree number made before that call survive. This
supplies Selection's HT triple premise and separates the
choice of leaf to save from the choice of subtree.

## 4. Building and reading the count tables

### 4.1 Counts

[Startup](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L136-L161) reaches
`10ec` after saving the selected HT3 tree. For each of

    (base, w, V) = (0x10000,43,397), (0x28000,54,435),

write `A(j,s)=base+8192j+512+8s`. Start with zero banks
of size `12·8192`. These fit consecutively in
`[0x10000,0x40000)`. See [the zero lemma](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignInitialZero.lean#L13-L30)
and [sign placement](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignImage2752.lean#L322-L349).
Before the first count store, every startup write is
outside this interval. In detail the
[HT3 entry](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L916-L934)
saves x1 and x11 at `0xb2000` and `0xb2008`. Sections 2–3
bound the leaf writes below `0x7000` or at and above
`0x80000`. In the search, [the ports](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L554-L559)
use `[0x2000,0x2060)`, including the HASH output. The
[frame, control and list arrays](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L456-L478)
of Selection §2 start at `0x92000,0xb2000,0xc0000`.
There is no HT3 callback. This covers the two passes,
including filtering and the stores of the selected links.

On success [the saved copy](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L92-L133)
first writes the two root pointers and then works in
`[0x50040,0x56700)`. Indeed its last possible child
is 823 and the stride is 32. The two divisions write
no memory and the final stores occupy `[4992,5040)`
in decimal. On failure no count routine is reached.
Thus the initial zero values needed here survive the
entire startup prefix.

The two calls at `10fc` and `1110` enter the
[relocated counts routine](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L290-L295)
at `1460`. For `0≤j≤11` and `0≤s≤V` the word at A(j,s)
is the number `c(j,s)` of length j words over `0,…,w−1`
with sum s. For `−w≤s<0` it stays zero.

At j=0 the routine writes one at A(0,0). At each new row j
the two source pointers start at A(j−1,0) and A(j−1,−w).
The cursor bound from `1480..1498` is the multiple of four

    end = 4 · (floor(min(V,j·(w−1))/4) + 1).

At the start of row j, x16=j, x14=w−1, x15=8w,
x17=A(j−1,0) and x29=A(j,0) after the stride addition
at `147c`. MUL at `1480` gives j·(w−1). BLTU and the
possible move of V give the smaller of the two, and
ADDI 4, ANDI −4, SLLI 3 give eight times end. Thus
x31=A(j−1,end). The two loads and one store in each
five-instruction block at `14ac,14c0,14d4,14e8` have
offsets 0,8,16,24 from x28,x30,x10 respectively.
At entry with s a multiple of four these registers hold
A(j−1,s), A(j−1,s−w), A(j,s). After four lanes all
three advance by 32. BLTU at `1508` returns to `14ac`
exactly while x28 is below x31. Move x29 to x17, advance
j and use the inclusive comparison at `1514` against
x11=11. This proves the claimed coverage from initialization
at `1460..1474` through the return at `1518`.

Starting with zero in x7, in each lane add `c(j−1,s)` and subtract
`c(j−1,s−w)`. The running window is exactly `c(j,s)` by
the first digit partition. This holds even on the padded
lanes. In fact for each preceding row the end is either
the same rounded limit based on V or strictly above that
row's maximum possible sum. In the latter case its
unwritten cells through the rounded limit stay zero and
are correct. This proves the induction on this common
range starting with the single 1 in row zero. The entire
window is disjoint from other rows since `512−8w≥0` and
`512+8(V+4)≤4096`.
All relevant counts are below `2^58` by
[`Fits.count58`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752UnrankWords.lean#L69-L106),
so each addition of two such terms fits, and the window
identity gives nonnegativity after subtraction.

The first bank also has the narrow row at `A(11,s)+4096`
for `0≤s≤397`. The loop at `1130` writes exactly

    c(11,s) − c(10,s−42).

This removes first digit 42 and is nonnegative. It uses
the zero padding for negative indices. The narrow row
also fits in its stride. These constructions serve all
four layers since 396≤397 and 434≤435. In particular no
entry of the narrow row is needed when decoding a suffix
of the first half.

### 4.2 Rank order

For a width vector W use [`ways_eq` and `by_digit`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752RankCount.lean#L11-L40)
and [`by_sum`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752RankCount.lean#L96-L108).
Put `n=newNX l`. By [the checked counts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752ScreenCensus.lean#L62-L94)
there are exactly n words of this row, including words
which would fail the screen. At any `0≤r<n` seek the first
bucket containing r in the order of the sum of the **first
eleven digits**. This is [`decode`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Unrank.lean#L115-L140)
since `(length+1)/2=11`. For row sum S, bucket s has size

    left(11,s) · right(length−11,S−s),

where left uses the narrow row only for HT3 and the other
counts use the regular rows. The [signer loop](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L365-L385)
loads the two factors, uses MUL and MULHU and compares the
rank with this exact pair of words, high first. At a skip,
including a zero-sized bucket, it subtracts the product
with borrow and adjusts the two pointers by +8 and −8.
At a hit it still points at both factors. Since the sizes
sum to n, [`seek_spec`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Unrank.lean#L14-L38)
guarantees a hit no later than s=S and both counts there
are positive.

Here are the exact register steps of that inherited
loop. It begins at `2230,278c,2d54,32b0` respectively.
At offset zero x8 is the left pointer at s, x9 the
right pointer at S−s and x12:x11 the remaining rank.
Initially s=0. The loads into x5,x15 and the products
into x28:x7 take four instructions. At offsets 16,20,24
(in bytes, decimal), BLTU on the high words jumps to
offset 56 on a strict hit, BNE goes to the subtraction
at 28 if the rank's high word is larger, and BLTU on
the low words handles equal high words. Equality skips
the entire bucket. SLTU into x29 computes the borrow
before the two limbs and borrow are subtracted. Adding
8 to x8 and −8 to x9 advances to s+1. The JAL at offset
52 has destination offset zero. On a hit, the three
moves at 56,60,64 put x11,x12,x15 in x10,x11,x12 in
that order, retaining the rank and the right count.

Divide the remaining index by the right count, using
Signer slots §2 and `right<2^58`. The quotient is below
the left count, hence fits in the low word. Keep the
remainder in x19. On HT3 the −4096 adjustment to x8
restores the ordinary stride before the first half call.
In the [half routine](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L651-L653)
at `20b0`, x11 points to the current length and sum.
Subtract 8192 before reading a tail count. Each skipped
count subtracts that count from the residual rank and
decreases the pointer by eight. The first fitting count
selects the digit as the pointer difference divided by
eight. By `by_digit` the seek ends before the width, with
nonnegative remaining sum and residual rank strictly
below the chosen count. This also covers the first
narrow digit, since the incoming rank bound uses its
narrow count. No load past the valid digit range occurs.

At `20b0` x7 becomes 8192. At `20b4..20b8` x11 is
reduced by this stride and copied to x28, which stays
fixed while testing digits. The load, comparison,
subtraction, decrement and back edge at `20bc..20cc`
take digit i to i+1 exactly when the rank is at least
the loaded count. BLTU reaches `20d0` on a strict hit.
Then x28−x11=8i. The shift and store put i at x13.
After the output advance x14 counts remaining digits.
The test at `20e4` returns to `20b4` while any remain.
This proves the claim without relying on an old calling
convention for the inherited words.

The next digit starts from exactly that tail pointer.
The routine leaves x9,x19,x31 intact. Thus the second call
can use the remainder and right pointer, continuing the
output at the new x13. This implements the quotient and
remainder order in [`split`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Unrank.lean#L78-L94)
and stores the full vector in words at `0x42000+8c`.

## 5. The callback

### 5.1 One draw

Let `A` be the answer to [`offer`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L304-L364)
at layer l and put `x=A mod 2^144`, `n=newNX l`,
`C=newCT l`. With the ordered pair u,v presented by Selection
§5, the eight stores at `0x4000` put exactly

    4 + l·2^8 + lf_l·2^12 + (p / 2^shift_l)·2^64
      + u·2^128 + v·2^256,

where `shift=(9,19,28,37)`. This is the verifier's draw
packet. The callback uses one HASH, with output at `0x4040`.
The shifts of answer words 2 and 1 give `x/2^80`. MULHU
and the right shift by 31 therefore give

    q₀ = ((x / 2^80) · (2^175 / n)) / 2^95.

The constants are the four [signer counts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752SignerTables.lean#L50-L106).
For immediate loads follow [`li`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L30-L42)
by splitting off the signed low 12 bits. Each recursive
step reconstructs the integer modulo `2^64`. A LUI is
used only for a signed 20-bit high part.

This estimate is [within one from below](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752DrawDiv.lean#L30-L65).
In particular `0≤x−q₀n<2n<2^113`. Subtracting the high
limb product and the high half of the low limb product from
word 1, then propagating the low borrow, gives this residual
modulo `2^128`, hence exactly. The comparison with n uses
both words and includes equality on the correction branch.
Thus at the cutoff x6=`x/n` and x12,x11 hold `x mod n`,
high and low. This is the unsigned arithmetic of
[`divide_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752DrawDiv.lean#L68-L115).

A hit requires

    x / n < 128070 · C     and     (x / n) mod C = mem64[STATE+32].

Here `STATE=0x18d0` and `128070=floor(2^24/131)`. These
are exactly the two conditions outside the screen by
[`hWotsX_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752DrawJudge.lean#L32-L35).
A failed condition returns zero without counting a refusal.
On a hit save x1 in x31 and apply §4.2 with the residual
rank. The count addresses are built from the row constants.
The divide and half subroutines preserve x31. Restore x1
before testing the word.

### 5.2 The screen and count

For the resulting valid word D,
[`starts`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L387-L403)
counts `D[c]<T[c]`. On HT3 alone add one to the loaded
digit on the first iteration, identified by remaining count
equal to length, before comparing to 42. Every comparison
is thus with the true column top. The sum must be at least
length minus two. This tests that at most two starts are
at zero, including the first short column.

For each of the last nine digits, the
[unrolled test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L404-L424)
sets the bit for `schedule(i,j)` at depths

    0 ≤ j < min(D[P+i], δ+m).

Indeed the test for leaving that column is `D[P+i]<j+1`,
and the offsets, delays and exceptional slots are exactly
those of §3.1. For `j≥δ` the schedule has period m, so a
larger digit adds no new bit after this prefix. Equality
with the mask `2^(m+3)−1` is exactly
[`Visits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2753CountScreen.lean#L79-L80).
By [`screened_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752ScreenCensus.lean#L54-L60)
the two tests together are equivalent to `Screened D` on
this valid word.

Therefore by [the two judge equivalences](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Judge.lean#L122-L152)
and [`accept_strict_eq_ok`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752DrawJudge.lean#L62-L70)
the caller observes the following, with no second draw.
Use [the refusal exit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L425-L432)
for the last two rows. At entry the previous count is in
0 through 13. Increment precedes SLTIU by 14, and a true
comparison goes to the same zero exit as a missed gate.

| Condition | x10 | Change to count at STATE+40 |
|---|---:|---|
| No hit | 0 | None |
| Hit and screened | 1 | None |
| Hit and unscreened, previous count below 13 | 0 | Add one |
| Hit and unscreened, previous count 13 | 4 | Add one |

The count is reset to zero before each
[lower HT launch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L632-L648)
and [owner launch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L886-L902).
Selection §5 propagates 4 and does not continue after a
return of 1, even if a duplicate then forces a miss.
Induction thus gives the refusal limit and the first-accept
property for the whole invocation. The cutoff on total
offers is a separate counter.

The only callback stores are to the draw packet and reply
area, the digits and the refusal word. None overlaps the
active search structures. The callback leaves x2 unchanged,
and the tree caller restores the other necessary registers.
On success the digit vector is still present. On the way
to `reveal` the selector performs its loads and return,
then either the path and its divisions or the owner path
and opening of Signer slots §§4–5. These writes spare the
digits. In particular no next offer can replace the selected
digits before this copy. The HT callback for l is made by
tree l−1, and the callback for l=0 is made by the owner
tree. This order matters for deciding which digits are live.

### 5.3 Two memory intervals across the calls

The two live intervals have **different** lifetimes. With
[the state layout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L23-L35)
and x2 fixed at `0x18d0`, the old carry occupies eight bytes
at `0x18f0`, the refusal count starts at `0x18f8` and the
full digit interval is `[0x42000,0x420b0)`. We need the
carry through the accepting offer. We need the newly written
digits from that offer until the corresponding reveal.

**Trees preserve the carry.** Throughout
[the launches](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L632-L661)
the PAD resets at `1c78,1e00,1f64` store at offset 40.
For the owner launch the same store is at `7164`. None
of the code considered below writes register x2. The
following table counts distinct store instructions, including
all branch arms. HASH sites are listed separately. It uses
the tree boundaries of §1 and [Selection §2](Uniform2754WorkerThreeSelection.md#2-layout-and-registers).

| HT | Link and tree | Initialize | Seek through return | Leaves | HASH sites, search + leaves |
|---|---:|---:|---:|---:|---:|
| 0 | 2 | 15 | 46 | 38 | 2+2 |
| 1 | 2 | 15 | 53 | 40 | 3+2 |
| 2 | 2 | 15 | 53 | 38 | 3+2 |
| 3 | 2 | 15 | 33 | 40 | 2+2 |

The bases in the leaf interval have the following meanings
at their stores. The bounds on each index are in §§2–3.

* x10 points to the 64-byte packet at `0x2000`. HASH writes
  32 bytes to a group slot from `0x4000` or to `0x2040`.
* x28 points to the current four-byte limb of the group,
  x8 to a coefficient at or above `0x5000`, and x20 to a
  column endpoint at or above `0x6000`. The latter two
  triples use displacements 0,8,16.
* x3 points to the current leaf's 72 bytes at or above
  `0x80000`. The mark stores through x24 and the HT3 word
  through x6 start at or above `0x800000`. There is no
  store or HASH in Multiply-add.

In [initialization](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L468-L561)
and [search](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L563-L904)
the packet and ordinary reply again lie in `[0x2000,0x2060)`.
At their stores x3 and x4 address control and a frame,
respectively. x8 addresses an entry, x16 an earlier entry
at the twin test, and x9 and x13 a cell of a pointer list.
These uses follow from the append, filter and second pass
invariants of Selection §§3–5. In particular a filter store
uses an available pointer cell, never the numerical value of
a child label as its destination. x3's largest displacement
is 104, the last saved register. All these structures begin
at or above `0x92000`. At [the callback](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L304-L432)
the eight packet stores and HASH use `[0x4000,0x4060)`,
`half` writes the digit interval and the only remaining
store is at x2+40. The divide routine has no stores.
On a return into search, the port and state invariants
therefore suffice again. This proves carry preservation
over an arbitrary number of calls, including a refusal.

For the owner case the intervening ring computation also
preserves the carry. By [Lower inputs §2.4](Uniform2754WorkerThreeLowerInputs.md#24-the-words-read-on-entry-to-owners)
the low writes all lie in `[4096,4192)` or `[5184,5552)`.
All others start at or above 8192. In particular these
writes spare p at 4320, the leaf indices, d at 4376 and
the carry at 6384. The launch uses those same p and d.
The three owner trees have 59,70,81 stores
through initialization and 44 stores and one HASH each
after that. Their packet and search bounds are as above,
except that x9 can also point to an earlier entry for the
tip twin test. The additional [menu](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L741-L884)
writes live records or ports and saves just the words at
x2+88 through x2+168. See [Lower inputs §3.2](Uniform2754WorkerThreeLowerInputs.md#32-cache-invariant)
for the addresses. This proves preservation also from
the HT0 path to its draw.

**Paths preserve the accepted digits.** The accepting
callback returns via the saved registers and the selected
pair, with no later offer in this successful search. The
HT paths write a new carry while the accepted digits
must still be available. In the following table, [the path intervals](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L435-L540)
are half open. The two right columns give the only stores
through x2. The quotient cursor is x22.

| Path | Interval | Stores | New carry | Save cursor |
|---|---|---:|---|---|
| HT3 | `1b48–1c78` | 9 | `1c60` | `1c74` |
| HT2 | `1c9c–1d68` | 7 | `1d50` | `1d64` |
| HT1 | `1e24–1f0c` | 7 | `1ef4` | `1f08` |
| HT0 | `1f88–2054` | 7 | `203c` | `2050` |
| Owner 4 | `71a4–7240` | 3 | none | `723c` |
| Owner 5 | `725c–72f8` | 3 | none | `72f4` |
| Owner 6 | `7314–73b0` | 3 | none | `73ac` |

In every path there are two store sites for the ordinary
quotient, with offsets 0,8 from x22 **after** subtracting 24.
The cursor starts at F180 and visits only F179 down to F144
as proved in [Signer slots §4](Uniform2754WorkerThreeSignerSlots.md#4-opposite-siblings).
At an HT tip the pair of stores through x7 goes to F(140+l)
and the store through x8 goes to F(134+l). The two extra HT3
stores go to F139. Every F field is in `[0x70000,0x710e0)`.
The x2 stores are at offsets 32 and 56. This accounts for
every path store. Reading a node and dividing its value
introduce no further writes. In particular **replacing the
carry** for the next tree cannot affect the current digits.

For a callback of layer l>0 the intervening path is HT(l−1).
For layer zero the owner path is followed by
[the opening](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L901-L921).
Its seven stores have base x6 at F2, F3 or F138.
Finally [`reveal`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L581-L630)
only stores through x4 at the appropriate fields F48 to
F133 across the four layers. Every successful route reads
the accepted vector before reusing its storage. A refusal
can overwrite the digits of a preceding hit.

## 6. Repeated visits

Fix h and the signing key. Compare visits whose relevant
calls execute to successful return. Keep the memory
requirements of §1, including the same saved HT3 setup
or a replay of that setup. Write

    σ₀=p,  σ₁=p / 2^9,  σ₂=p / 2^19,  σ₃=p / 2^28,  σ₄=0.

Here the last zero also equals `p / 2^37`. To check the
range on a paid visit use the [four rectangles](Uniform2754WorkerThreeBytes.md#21-place-and-path-length)
and [the sign indices](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignHistoryReads.lean#L18-L22)
from [Signer slots §3](Uniform2754WorkerThreeSignerSlots.md#3-a-paid-digest-and-its-profile).
There are **two** inherited blocks. The first computes three
of the coordinates before the history tests. The second
stores all four and packs the position.

**The register producers.** The
[call](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L228-L261)
at `1378` enters [`coordinates`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L290-L295)
at `1564`, with x1=`137c`. Use the notation of Accepted
bytes §2. At `1564..159c` the four-byte instructions set
x5=4096, x6=`0xfffc70` and obtain V, W, Z by shifting the
limbs at 4168, 4176, 4184 by 14, 2, 1 respectively. The
eight ROM words starting at x6 in order are

    12896·D, 16773·P, D, P, 33546, 5713·75723, 75723, 33546·P.

Here `D=39·135·255³` and `P=255⁶`. The three limb tests
and the comparison at `15c0` reject on equality or excess.
At `15a0..15b8` x28 receives
`c=(V/D)·33546+Z/P`, below `12896·33546` even before
the comparison. At `15c8,15cc` REMU and DIVU by 75723
leave the token in x11 and q in x28. Thus `q<5713`.

* At `15d0..15e0` take `q mod 29` and multiply by
  `0xa49000−2048=4992·2160`. Load u from 4160 at `15e4`.
  SRLI and ANDI at `15e8,15ec` put `u/512 mod 512`
  into **x13**. This is lf₂.
* Through `15f8` add `u/2^18 mod 128` to x28. Through
  `1608` add `128·(V mod 39)`. At `160c..1634` form
  `16·(V/39 mod 135)+(u/2^25 mod 16)` in x29, multiply
  by 4992 and add to x28. This is exactly the index I
  of Accepted bytes §2.1, below 312698880.
* At `1638..1664` compare with 223142400, 8186880 and
  78720000, subtracting each completed rectangle's size
  before the next test. In rectangle order the entry PCs
  are `16a4,1690,167c,1668`. These set x6 to the multiplicity,
  x7 to the width, **x16,x12** to the column and row origins.
  At `16b8` divide the within-rectangle index by x6. REMU
  at `16bc` and DIVU at `16c0` split this quotient by x7.
  The two ADDs at `16c4,16c8` give lf₁ in x16 and lf₃ in x12.
  Each offset is strictly below the corresponding dimension,
  so `lf₁<960+32=992` and `lf₃<312+100=412`.

**Transfer to memory.** With x10 set to one the return
at `16d0` reaches `137c`. The
[history and paid prefix](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L230-L261)
use x12 and x13 in addressing, but leave all three registers
and the reply words intact. At `13c0` this is the
[`Arguments`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignHistoryPath.lean#L48-L54)
part of [`Paying`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignHistoryPath.lean#L100-L106).
The [14 instructions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignStoreVisit.lean#L13-L16)
ending in the JAL at `13f4` also preserve them. Only now
does the metadata and digit block start, at `16dc`.
LUI and ADDI set x5=4096, x31=4320.
The two LDs at `16e4,16e8` fetch the reply words at
4160 and 4168. ANDI at `16ec` extracts lf₀ into x7. Four
SDs at `16f0..16fc` take x7,x16,x13,x12 to x31 plus
8,16,24,32. The shifts at `1700,1708,1710` place the
last three indices above lf₀ in order. The ORs and
SD at `1718` put p at 4320 using the disjoint fields in
[the metadata](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29FieldMeta.lean#L8-L41).
Here `lf₀,lf₂<512`, lf₁ fits ten bits and lf₃ fits nine.
At `171c..1730` subtract the two unsigned tests for lf₁
below 960 and lf₃ below 312 from six to obtain d at 4376.
Thus

    p = lf₀ + 2^9·lf₁ + 2^19·lf₂ + 2^28·lf₃
      < 412·2^28 < 2^37.

For every l this gives `σ_l = lf_l + 2^b · σ_(l+1)`
with b respectively 9,10,9,9. The quotient is the tree
number. For l=3 startup loads zero. For lower l the
[launch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L632-L648)
reloads p and shifts right by `shift_l`. Dividing and
taking the remainder recovers both numbers from `σ_l`.
The same formulas apply when one of the lower fields
differs between the visits.

**Claim.** With `σ_(l+1)` fixed, the selected tree at l and
its matching-site history, including both requests at
each examined double tip, are fixed. With `σ_l` fixed,
the selected path there, its four kinds of input to the
next comparison (nonce, leaf sibling, remaining siblings
and target carry), and its full column data are fixed.

Start with HT3. Its triples, marks and the entire selection
use only the key, fixed table and tree zero. It has no
offer callback. Taking a specified leaf fixes its path
by the pointer result of Selection, including the side
and saved mark of Signer slots §2. Suppose the claim has
been proved at l+1. Fix `σ_(l+1)`. This fixes the next
higher tree and leaf and thus the incoming carry for
the offers made by tree l. At tree l, §§2–3 give identical
endpoint triples for every leaf. The lower choice of leaf
to save can change mark stores but cannot affect these
values. At every root callback the inputs read by §5
use precisely this fixed higher leaf and tree, the carry,
the common count banks and the current ordered pair.
The refusal counts start equal and the induction over
offers keeps them equal. More precisely, for a callback
made by tree l use the row **l+1** of §5. Its leaf is
the low field of `σ_(l+1)`. Its tree index is the next
quotient `σ_(l+2)`, so the load of the full p followed
by that shift is sufficient even with different low
fields. The [carry store](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L528-L540)
from the higher path has set STATE+32. Follow
[`attached`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L632-L649) in order.
After path(3) go straight to the next reset. After path(2)
and path(1), reveal(3) and reveal(2) respectively run before
the next PAD reset. Likewise reveal(1) follows path(0) before
the jump to the ring. Their only stores use x4 in F48–F133
by §5.3. The intervening reveal, the reset and the lower
tree launch therefore leave this word intact. At the
first callback the examined children are fixed by the
common tree data, h and the identical selection prefix.
The eight packet words therefore agree. The reply on h,
the status, any decoded digits and the updated refusal
counts agree by §5. The [caller](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L859-L887)
decrements the same total counter, restores its saved
registers and takes the same branch. Until another
callback, Selection §6 now supplies the same next steps.
A no-hit may leave different old digits. They are never
read on this branch, and the next hit overwrites them all.
This induction also handles a refusal and a restart into
the second pass. On success it gives identical matching
records and a common selected pair in tree l. Taking the
same choice of its own leaf gives the same path and carry
by Signer slots. This proves the claim by downward
induction.

For `l=1,2,3` this argument also proves that the successful
digit vector D at fixed `σ_l` is the same at each such
issue. Indeed it is the one accepted by the very same
search of tree l−1. For `l=0` the argument needs owner stability at p.
[Lower inputs §4](Uniform2754WorkerThreeLowerInputs.md#4-replay-at-fixed-p)
proves it under that note's entry assumptions. It uses
only the preceding results through the HT0 tree, its path
and the resulting carry, before invoking the owner search.
Thus no equality of HT0 offer histories was used to fix
that carry.

These claims concern successful calls and their data.
They do not require equality of running time or imply
that every observed leaf was issued. A proof using
Upper cuts still has to handle unexamined requests,
agreement of the final endpoints and the release of
the earlier input at the time of its first public use.

## 7. Reproduction

From `docs/reduction`, with Python 3.11 or later and assertions
enabled, the first command runs integer checks. The second
also executes instruction intervals on synthetic fixtures.

```sh
python3 -IB scripts/Uniform2754WorkerThreeUpperInputs.py
git show a37ff80d8f24f108da3adcf070232593c1848c4c:src/SignImage2752.lean |
  python3 -IB scripts/Uniform2754WorkerThreeUpperInputs.py --image
```

For the PC columns use the following additional check.
Set `root` to the absolute path of the repository root at
the pinned commit. Use the same checkout for the generator
and the Lean image. Run from `docs/reduction` as above.

```sh
out=$(mktemp -d)
(cd "$root" && python3 -B generators/sign_image_2752.py --check --out "$out")
python3 -IB scripts/Uniform2754WorkerThreeUpperInputs.py \
  --image --export "$out" < "$root/src/SignImage2752.lean"
```

The Upper inputs command compares both binaries,
the 49 labels of Signer slots
and the 35 labels used here, with overlap. It checks all four
sets of addresses in §1. The instruction check also separately
encodes the 47 words at `1460`, the 15 at `20b0`, all four
17-word bucket loops, both count callers and the narrow loop
with its setup. That covers 130 inherited and 26 startup words.

The [generator](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L8-L17) uses
unqualified imports of three neighboring Python modules.
Run that one command without `-I` so that Python places
the script directory on the import path. `-B` suppresses
bytecode files. The checkers put their own directory on
the path explicitly and can run isolated.

For [the write and register check](scripts/Uniform2754WorkerThreeUpperFrames.py)
reuse this output and the same pinned source root.

```sh
python3 -IB scripts/Uniform2754WorkerThreeUpperFrames.py "$root" "$out"
```

In addition to the reconstruction it compares 525 words
against the original `Sign.code` in
[the alias image](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29Images.lean), little-endian.
The source intervals below are half open. The four leaf
stores in §6 are **inside** the third inherited interval.

| Old signer | Assembled start | Words per copy |
|---|---|---:|
| `2644–268c` | `151c` | 18 |
| `268c–2804` | `1564` | 94 |
| `2804–2c70` | `16dc` | 283 |
| `2c70–2d2c` | `1460` | 47 |
| `2d74–2db8` | `2230,278c,2d54,32b0` | 17 |
| `2e00–2e3c` | `20b0` | 15 |

The static scan covers 7,183 instructions in `1378–142c`,
`151c–621c`, `69cc–74a4` and `74c0–8c70`. For every store
it tests the base register, signed offset and width against
the extent of its object. It counts HASH sites separately
and checks that no instruction writes x2. The proof of what
each base points to on the actual run uses §§5.3 and 6.

In the executed fixtures the checker tests each memory
write, including the HASH stub's, for overlap with the
protected intervals. It checks the count registers at all
6,352 stores and the metadata registers at 2,025 decoder
entries. A further 5,761 runs start at the call at `1378`
and reach `1b48`. Take 48 rectangle boundary cases and one
case per q from 0 to 5712. These give 4,093, 165, 1,447 and
56 visits by profile. The trace checks the three register
producers, inputs to the rectangle split and all four leaf
stores. The 368,704 writes are 64 per run, including eight
metadata words, 47 digit bytes and nine stores in the caller.

The 8,800 offer runs include 8,730 hits. The reader
checks the two pointers, remaining rank and 128-bit product
in the bucket comparison. It counts 1,802,292 bucket skips,
2,889 on equality. It then checks the two inputs to `half`,
3,798,486 digit comparisons and 188,124 digit stores. The
7,048 path fixtures from Signer slots made 150,104 stores,
all to fields or the two state words. These are counts from
synthetic inputs. They do not prove reachability from a
successful signature.

Python 3.11 and 3.14 took 77.87 and 78.02 seconds on arm64,
with respective peaks of 47,611,904 and 50,724,864 bytes.
The output SHA-256 in both runs was
`3f187a0e9e81e5b1e67f3d580adb543bae426512875da4d84f5e5263dca3d1ab`.

[The original check](scripts/Uniform2754WorkerThreeUpperInputs.py)
uses the local instruction reader from Signer slots and the
schedule in Upper cuts. It checks 96 multiply-add inputs
including three corrections. In the notation of §2.1 the
three triples (a,b,d) are (1,1,P_F−1), (1,22,P_F−1)
and (P_F−1,1,1). The branch at offset 132 bytes from
Multiply-add and the increment at 136 check these against
the register values before the final quotient is read.

For each layer it runs the first and last groups,
supplying the two running indices at the corresponding
group boundary. It checks all 77,852
request words of length 512 bits in these eight groups,
all 76 final triples and 21,548 saved marks. The reference
uses integer divmod and a sum of powers for evaluation.
It also compares 11,642 count and padding cells, including
the narrow row and zeros outside the written portion.
Each write, including the HASH stub's write, is checked
against the two count banks. In the count routine and its
startup interval `10ec` to `1154` exclusive all 6,352
stores are to these banks. In the other
samples no store reaches them. The samples include the
initial jump into the HT3 leaves, Selection's first HT3
walk and the 822-node saved copy of Signer slots. These
are separate local runs with their own fixtures.

In every nonempty left-sum bucket it takes the two extreme
ranks and the rank one third of the way into that bucket,
rounded down. It adds 16 carry and cutoff probes per layer.
For each hit it checks every emitted digit against a
separate digit partition. The corrected quotient column
counts the occasions where the estimate was one low,
overlapping the other columns.

| l | Probes | Accepted | Refused and continued | Refused and stopped | No hit | Corrected quotient |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 1324 | 176 | 702 | 436 | 10 | 123 |
| 1 | 1207 | 320 | 480 | 397 | 10 | 119 |
| 2 | 1321 | 178 | 698 | 435 | 10 | 121 |
| 3 | 1210 | 299 | 503 | 398 | 10 | 120 |

Here is how to recover the last two columns. For bucket
index i, start a and size b>0 take ranks
`a, a+floor(b/3), a+b−1`. With `L=128070 C` set
`q=(3571i+rank) mod L` and `x=qn+rank`. Use target
`q mod C`, so all these probes hit the gate. The remaining
eight values of x are

    0, n−1, n, n+1, (L−1)n, Ln−1, Ln, 2^144−1.

Try the correct carry and its successor modulo C on each.
The first six give one no-hit apiece, and the last two give
two apiece, totaling ten. For the corrections, add
`floor(x/n)−q₀` per probe, retaining repetitions. The counts
in the three bucket positions followed by the extra probes
are respectively

    39 + 38 + 38 + 8,    36 + 37 + 38 + 8,
    38 + 37 + 38 + 8,    38 + 37 + 37 + 8.

The instruction trace checks the residual just before the
comparison, the presence or absence of the increment, the
two corrected limbs at the cutoff and the hit, refusal and
zero exits actually entered. In particular a refusal with
status zero also enters the zero exit. It was still a hit.

For layers 1, 2 and 3 the instruction check repeats all
3,738 probes on the same `σ_l` with every lower field
zeroed in p and in the leaf words. It fills the old digit
slots with `2^64−1`. This tests that the query, branch
sequence at the gate and exits, refusal count and any
decoded digits meet the same specifications as before.
These are additional replays, excluded from the table.

The continuation column means the callback returned zero
after counting the refusal. The outer caller may still
be at its offer limit. These are local check counts,
independent of the weights of particular outcomes in
an experiment. No new Lean theorem is claimed.
