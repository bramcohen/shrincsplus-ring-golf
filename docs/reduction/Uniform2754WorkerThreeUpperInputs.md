# Upper leaves and screened offers at 2,752 bytes

Unrefereed paper argument for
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

Use the [generated tree and callbacks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L651-L663)
with [these constants](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L21-L43).
Write P for the number of plain columns, m for `⌈P/2⌉` and
`T[c]` for the width minus one at column c. The values follow
[the checked geometry](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752ScreenCensus.lean#L24-L60).

| l | Leaves | P | T[0] | Other T | Target sum | Leaf entry | Group | Multiply-add | Offer |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 512 | 12 | 53 | 53 | 435 | 3e08 | 3e24 | 4134 | 20ec |
| 1 | 992 | 13 | 42 | 42 | 396 | 491c | 4938 | 4c60 | 2648 |
| 2 | 512 | 12 | 53 | 53 | 434 | 5420 | 543c | 5750 | 2c10 |
| 3 | 412 | 13 | 41 | 42 | 397 | 5e04 | 5e20 | 6164 | 316c |

## 2. Source of the starts

### 2.1 Arithmetic of one multiply-add

Let `K=2^121` and [`P_F`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29TreeMul.lean#L9-L16)
be `131K−33`. In [`_madd`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L111-L166)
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
[polynomial loop](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L341-L366)
uses `b=22r+c+1≤264` and the coefficients in descending
order as the successive addends. Applying §2.1 from zero
gives [`polyAt`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29TreePoly.lean#L57-L65).
In particular these indices are distinct within the group,
including when there are only 21 columns per leaf. This
identifies the starts as deterministic functions of the
group replies. It says nothing about their conditional law.

## 3. Making the full rows

### 3.1 Packet order

Use [the chain loop](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L329-L423).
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
[`_fold`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L168-L238)
incorporates the high bits of two earlier endpoints at
positions 1 and 2 of the mask and their low 128-bit parts
at words 4 through 7 in order.

Here is the index calculation for that step, against
[`schedule`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2753CountScreen.lean#L31-L50).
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
are exactly the one-block [circuit form](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29TreePackets.lean#L40-L54)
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

The [mark saves](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L321-L398)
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

At [column completion](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L417-L437)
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
[the mark bounds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L557-L579)
and Selection §2, none of these writes overlaps a still
needed count bank, position, saved top, signature field,
control record or other layer's marks. Control is reloaded
after the leaf call. In particular both stores of the link
and tree number made before that call survive. This
supplies Selection's HT triple premise and separates the
choice of leaf to save from the choice of subtree.

## 4. Building and reading the count tables

### 4.1 Counts

[Startup](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L136-L163) reaches
`10ec` after saving the selected HT3 tree. For each of

    (base, w, V) = (0x10000,43,397), (0x28000,54,435),

write `A(j,s)=base+8192j+512+8s`. Start with zero banks
of size `12·8192`. These fit consecutively in
`[0x10000,0x40000)`. See [the zero lemma](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignInitialZero.lean#L13-L30)
and [sign placement](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignImage2752.lean#L322-L349).
The HT3 call before construction uses §§2–3 and Selection
§2 without a callback. Neither it nor the saved copy in
Signer slots §2 touches these banks.

The two calls at `10fc` and `1110` enter the
[relocated counts routine](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L290-L295)
at `1460`. For `0≤j≤11` and `0≤s≤V` the word at A(j,s)
is the number `c(j,s)` of length j words over `0,…,w−1`
with sum s. For `−w≤s<0` it stays zero.

At j=0 the routine writes one at A(0,0). At each new row j
the two source pointers start at A(j−1,0) and A(j−1,−w).
The cursor bound from `1480..1498` is the multiple of four

    end = 4 · (floor(min(V,j·(w−1))/4) + 1).

Thus the four-way loop covers exactly `0≤s<end`. Starting
with zero in x7, in each lane add `c(j−1,s)` and subtract
`c(j−1,s−w)`. The running window is exactly `c(j,s)` by
the first digit partition. For the padded lanes beyond
V there is only a word computation. These lanes cannot
feed any result at a smaller index. If `end≤V`, the
unwritten cells through V stay zero and are beyond the
maximum possible sum. The entire window is disjoint from
other rows since `512−8w≥0` and `512+8(V+4)≤4096`.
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

Divide the remaining index by the right count, using
Signer slots §2 and `right<2^58`. The quotient is below
the left count, hence fits in the low word. Keep the
remainder in x19. On HT3 the −4096 adjustment to x8
restores the ordinary stride before the first half call.
In the [half routine](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L651-L654)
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

The next digit starts from exactly that tail pointer.
The routine leaves x9,x19,x31 intact. Thus the second call
can use the remainder and right pointer, continuing the
output at the new x13. This implements the quotient and
remainder order in [`split`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Unrank.lean#L78-L94)
and stores the full vector in words at `0x42000+8c`.

## 5. The callback

### 5.1 One draw

Let `A` be the answer to [`offer`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L298-L364)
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

The constants are the four [signer counts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752SignerTables.lean#L62-L113).
For immediate loads follow [`li`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L29-L47)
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
[`divide_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752DrawDiv.lean#L66-L115).

A hit requires

    x / n < 128070 · C     and     (x / n) mod C = mem64[STATE+32].

Here `STATE=0x18d0` and `128070=floor(2^24/131)`. These
are exactly the two conditions outside the screen by
[`hWotsX_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752DrawJudge.lean#L30-L45).
A failed condition returns zero without counting a refusal.
On a hit save x1 in x31 and apply §4.2 with the residual
rank. The count addresses are built from the row constants.
The divide and half subroutines preserve x31. Restore x1
before testing the word.

### 5.2 The screen and count

For the resulting valid word D,
[`starts`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L386-L403)
counts `D[c]<T[c]`. On HT3 alone add one to the loaded
digit on the first iteration, identified by remaining count
equal to length, before comparing to 42. Every comparison
is thus with the true column top. The sum must be at least
length minus two. This tests that at most two starts are
at zero, including the first short column.

For each of the last nine digits, the
[unrolled test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L401-L432)
sets the bit for `schedule(i,j)` at depths

    0 ≤ j < min(D[P+i], δ+m).

Indeed the test for leaving that column is `D[P+i]<j+1`,
and the offsets, delays and exceptional slots are exactly
those of §3.1. For `j≥δ` the schedule has period m, so a
larger digit adds no new bit after this prefix. Equality
with the mask `2^(m+3)−1` is exactly
[`Visits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2753CountScreen.lean#L79-L85).
By [`screened_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752ScreenCensus.lean#L47-L60)
the two tests together are equivalent to `Screened D` on
this valid word.

Therefore by [the two judge equivalences](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Judge.lean#L122-L152)
and [`accept_strict_eq_ok`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752DrawJudge.lean#L62-L72)
the caller observes the following, with no second draw.

| Condition | x10 | Change to count at STATE+40 |
|---|---:|---|
| No hit | 0 | None |
| Hit and screened | 1 | None |
| Hit and unscreened, previous count below 13 | 0 | Add one |
| Hit and unscreened, previous count 13 | 4 | Add one |

The count is reset to zero before each
[lower HT launch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L632-L650)
and [owner launch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L886-L905).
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

## 6. Repeated visits

Fix h and the signing key. Compare visits whose relevant
calls execute to successful return. Keep the memory
requirements of §1, including the same saved HT3 setup
or a replay of that setup. Write

    σ₀=p,  σ₁=p / 2^9,  σ₂=p / 2^19,  σ₃=p / 2^28,  σ₄=0.

For layer l the tree number is `σ_(l+1)`. The pair
(tree number, leaf) is determined by `σ_l` and conversely
determines it. These are ordinary bit splits of p with
widths 9, 10, 9 and 9.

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
offers keeps them equal. Selection §6 now gives identical
matching-site records and selected pair at tree l, also
through second-pass completion. The same choice of its
own leaf gives the same path and carry by Signer slots.
This proves the claim by downward induction.

For `l=1,2,3` this argument also proves that the successful
digit vector D at fixed `σ_l` is the same at each such
issue. Indeed it is the one accepted by the very same
search of tree l−1. For `l=0` the identical conclusion
follows **if** at fixed p the successful owner search
is invariant under changes of the ticket, in particular
its effective emitted root values and choices. In this
last case the owner and ring need a separate argument.
The result for higher layers does not rely on equal
ticket data lower down.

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

[The check](scripts/Uniform2754WorkerThreeUpperInputs.py)
uses the local instruction reader from Signer slots and the
schedule in Upper cuts. It checks 96 multiply-add inputs
including three corrections. For each layer it runs the
first and last groups, supplying the two running indices
at the corresponding group boundary. It checks all 77,852
request words of length 512 bits in these eight groups,
all 76 final triples and 21,548 saved marks. The reference
uses integer divmod and a sum of powers for evaluation.
It also compares 11,642 count and padding cells, including
the narrow row and zeros outside the written portion.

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

The continuation column means the callback returned zero
after counting the refusal. The outer caller may still
be at its offer limit. These are local check counts,
independent of the weights of particular outcomes in
an experiment. No new Lean theorem is claimed.
