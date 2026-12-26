# The upper calls of the 2,752-byte verifier

Unrefereed paper argument for
[verification and byte binding](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/docs/CHECKLIST.md#L381-L387).
Read against `a37ff80d8f24f108da3adcf070232593c1848c4c`.
The argument uses the public instruction definitions and lemmas
listed below. No new Lean build.

## 1. Statement

Fix the actual input, a hash table `h` and a successful exit of
[`Verifier.image`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImage2752.lean#L13-L39). In
[Accepted bytes](Uniform2754WorkerThreeBytes.md) take the canonical
record `F`, positions `lf_l`, packed position `p`, token `t'`,
profile `k = a+2b` and path lengths. Take the ordered owner pair
at PC 8176 from
[Ring and owner trace](Uniform2754WorkerThreeRingTrace.md) §3.

After the message, 544 ring calls and `4+a+b` owner calls, the
remaining [`Asked.calls`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752AskedReads.lean#L10-L26)
in order are the following one-block requests.

1. For `l=0,1,2,3` take the draw of §3, the column calls of §4
   in increasing column order, the leaf call or calls of §5 and
   the parent calls of §6 in increasing height order.
2. Take the public-key merge and its two repeated calls of §7.

The first draw here is the **same occurrence** as equation (4)
of Ring and owner trace. The four decoded words are valid and
pass `Coverage.wide`. Their actual calls and literals have the
conventions of [Upper cuts](Uniform2754WorkerThreeUpperCuts.md)
§§1–2. The ordered final pair `p*` gives the input of `Pk.merge`,
and `pk = Pk.pkRootOf p* z` for the actual last answer `z`. Hence
the entire successful verifier contributes exactly

```
1 + 544 + (4+a+b) + 445 + (408−a) + 445 + (407−b) + 3 = 2257
```

occurrences, in the order of
[`candidate_stages`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationStages.lean#L15-L41).
These statements allow repeated requests and arbitrary coincidences
between answers. They describe the comparison side of descent.
The selected record still needs to be identified on the signing side.

As in Ring and owner trace §1, use
[`execute`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L202-L224) with the actual
answers. At each HASH the pre-write query heads the list for
that state. The tail starts at `writeHash` and charges preserve
the list. Ordinary moves preserve it as well. This follows by
induction on the remaining executed instructions, keeping the
successful exit as premise. In particular failure, timeout and
reject branches cannot contribute to this trace.

## 2. Loop boundaries and memory

These are the static boundaries from
[`layers`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L98-L105),
[`top` and `compareKey`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L91-L105)
and the [image lengths](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImage2752.lean#L24-L36).
A PC range in the table ends immediately before the next start.

| PC | Static words | Block |
|---:|---:|---|
| 8176 | 3 | Set `x4` to `rows` and `x23` to zero |
| 8188 | 58 | Draw through the quotient test |
| 8420 | 73 | Split decoder |
| 8712 | 52 | Leaf sibling and coverage |
| 8920 | 463 | Plain and folded columns, including pair writes |
| 10772 | 59 | Leaf |
| 11008 | 172 | Parents |
| 11696 | 76 | Optional sibling, ordering, advance and back edge |
| 12000 | 69 | Reconstruct the opposite top node |
| 12276 | 35 | Three root calls |
| 12416 | 34 | Pack the key |
| 12552 | 10 | Compare and halt |

At 8188 use the following invariant.

* `x23=l<4` and `x4=rows+272l`. With
  [`rows`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L66-L69) at `0xfe8700`,
  [`control`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageData.lean#L30-L46) supplies 33
  words and one padding word per layer.
* `x12,x13` and `x15,x16` are the low and high limbs of the
  ordered children, each below `131·2^120`. Register `x24`
  is the pointer to the next ordinary path slot.
* The position at 4320, its leaves at 4328 through 4352, token
  at 4384, key at 32 and 40, canonical records and ROM are intact.
  In particular the split bank is
  [`RankFront.Loaded`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/RankFrontData.lean#L65-L78).
  This last fact holds [initially](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImage2752.lean#L42-L46)
  and is preserved by equality of memory from `0xfeb300` up.

The owner exit gives these data with `x24=0x5000+32(4+a+b)`.
The following are the only areas written during the upper work,
in half-open byte intervals. The instruction lists use aligned
word accesses here.

| Bytes | Purpose |
|---|---|
| `[4096,4192)` | Contiguous request, answer and final key scratch |
| `[4400,4408)` | Saved path pointer |
| `[4416,4432)` | Reconstructed leaf sibling |
| `[0x1610,0x1770)` | At most 22 pairs of endpoint limbs |
| `[0x3600,0x38d0)` | Ten 72-byte pair slots including the mutable words |
| `[0x4000,0x40b0)` | At most 22 decoded digits |

Here stores are to data memory. Instruction fetch uses the separate
[image code](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L155-L160). Thus even
the pair and digit stores preserve the public key, field records
`[0x2000,0x31e0)` and path records `[0x5000,0x5480)`.
The [control, selector and decoder data](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageData.lean#L81-L101)
lie above all the writes. We check the actual writes as we go.
Throughout, [HASH](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L163-L181) has
`x5=0`, length 64, source 4096 or a slot address plus eight,
and destination 4160 or 4112. These satisfy the alignment and
size tests. A write to 4112 happens after the old input was read.

## 3. Draw, sibling and coverage

### 3.1 Quotient test

For the image placement take
[`CodeAt.of_append`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29Rv.lean#L1217-L1225) on
the actual `layers` suffix after 1023 words. Indeed the first six
lengths in [`lengths`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImage2752.lean#L24-L31)
sum to 1020. The next three words install `x4,x23`. The next
183 are `draw ++ check` beginning at 8188. These lengths are far
below the 64-bit PC limit. In that block take the following
[`CodeAt.sub`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29Reloc.lean#L22-L31) slices, with
zero-based word indices and lengths.

| Index | Length | Start PC | Use |
|---:|---:|---:|---|
| 0 | 23 | 8188 | Set up the packet |
| 23 | 1 | 8280 | HASH |
| 24 | 3 | 8284 | Load modulus and reciprocal |
| 27 | 26 | 8296 | DrawArithmetic |
| 53 | 5 | 8400 | Limit, BLTU and reject |
| 58 | 73 | 8420 | SplitDecoder |
| 131 | 29 | 8712 | Sibling and coverage pointers |
| 160 | 19 | 8828 | Coverage prefix |
| 179 | 4 | 8904 | BNE and reject |

Use the same placements on every loop visit. All code fetches
are independent of scratch data.

Read [`draw`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L16-L26) with
`x23=l`. Save `x24` at 4400. Set `x27=tree=p >> shift_l` for
shifts `9,19,28,37` at row offset 72 and `x26=lf_l` from
`4328+8l`. If `u,v` are the ordered children, the stores before
PC 8280 give the little-endian 512-bit integer

```
4 + l·2^8 + lf_l·2^12 + tree·2^64 + u·2^128 + v·2^256.          (1)
```

In particular the layer occupies bits 8–11. The numerator for
the rank and carry is `x = Draw.read A`, the
[low 144 bits](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752DrawDiv.lean#L13-L32) of the
actual answer `A` at 4160.

The last three instructions before 8280 set `x5=0`, `x11=64`,
`x12=4160`. With `x10=4096`, both ranges [4096,4160) and
[4160,4192) are aligned and in bounds. These give
[`hashArgumentsValid`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L163-L171).
[`writeHash`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L178-L181)
changes memory in the latter range and advances PC by four.
All registers, in particular `x12=4160` and `x23=l`, survive.

There are three loads **after** the HASH and before the
[divider](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/DrawArithmeticCode.lean#L19-L30). They put the high
and low limbs of `n=newNX l` into `x13,x14` and the reciprocal
into `x30`. In particular
[`DrawResidual.words`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/DrawResidualWords.lean#L13-L16)
takes the high limb first. To apply
[`DrawArithmetic.run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/DrawArithmetic.lean#L68-L89), let `s`
be the actual state before this HASH. Form `s'` with those three
registers replaced from the immutable row and PC increased by 12.
Then `hashArgumentsValid s'` still holds, since the argument
registers are unchanged. The actual state after the three loads
is exactly `writeHash s' A`. The memory reads are disjoint from
the answer and the PC is now 8296. Both states have the same
registers since these loads use only x4 as a base. The row supplies
⌊n/2⁶⁴⌋, n mod 2⁶⁴ and the reciprocal in that order. Their
widths follow from [`Draw.widths`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752DrawDiv.lean#L28-L36),
so the first pair reconstructs n. Only the arithmetic lemma
uses `s'`. There is no fetch of a HASH at the shifted PC.

It follows that at PC 8400 `x29 = x/n` and `x6:x5 = x mod n`,
with `x4,x23,x26,x27` preserved. The next load and BLTU pass
exactly when `x/n < hits · newCT l`. Failure takes the three-word
[reject](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L53-L59). Success reaches
8420 with both remainder limbs untouched and the
[decoder condition](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Draw.lean#L18-L36) true.

By [`DrawArithmetic.Output`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/DrawArithmetic.lean#L68-L91)
these equalities are for the actual post-division state.
The load at 8400 writes only x7. BLTU at 8404 does not modify
the result registers. It skips the reject words at 8408–8416
on a pass. At 8420 the three
[`InputWords` fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SplitDecoderDraw.lean#L39-L53)
are therefore x23=l from the entry invariant, x29=⌊x/n⌋ and
`words x6 x5=x mod n`. For the other input use
[`Loaded.keep`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/RankFrontData.lean#L65-L78).
Since 8188, stores were to 4400 and [4096,4160), then the
answer write was to [4160,4192). All lie below 0xfeb300.
The divider preserves memory. Thus the split bank is still loaded.

### 3.2 Actual digit words

At 8420 apply [`SplitDecoder.fromDraw`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SplitDecoderDraw.lean#L41-L53).
The layer, quotient and two remainder limbs just established are
its `InputWords`. The bank is intact, and the 73-word
[code](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SplitDecoder.lean#L20-L23) occurs verbatim here.
In particular its internal calls and returns finish at 8712.
By [`rank_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/RankFrontDraw.lean#L17-L26) the 112-bit index
is exactly `x mod n`, in range. In fact 0<n<2¹¹² and
`Nat.mod_lt` gives the bound even on draws whose quotient
would be rejected. By
[`Done` and `Done.total`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SplitDecoder.lean#L40-L66) and
[the clobber list](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/RankFront.lean#L45-L46), `x4,x23,x26,x27,x29`
survive. The only modified memory is the output window at
[`0x4000`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/RankFrontData.lean#L17-L21), of length
[11 plus 10 or 11 words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SuffixBankLayout.lean#L40-L47).
Its full words, read as [naturals](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752UnrankWords.lean#L12-L16),
are the decoded digits `d[c]`. In particular `Done.words` gives
the unranked word. Both components of
[`Row.Valid`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2753CountScreen.lean#L59-L63)
are supplied by `Done.total`, since the
[current layer](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752ScreenCensus.lean#L38-L52)
sets its target to `newV l`. This uses 435 for HT0.

Write `P` for the plain length. At
[`check`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L28-L37), row offset 32
supplies `C=newCT l`. The remainder `x29 mod C` is exactly the
carry of [`observe`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SplitDecoderDraw.lean#L17-L37), hence of
this draw. Accepted bytes §4.2 gives the sibling

```
y = C · F_(140+l) + (x29 mod C),      y < 131 · 2^E,
E = 120,119,119,120 respectively.
```

The seven [`expandSibling` words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L39-L44)
change only x5,x6,x7,x8. They contain no memory operation.
On a pass the code stores the two limbs at 4416 and 4424.
This leaves the digit window and row data intact. The retained remainders
are consequently the ones from (1), including for the short paths.

### 3.3 The inlined coverage block

At 8808 the load from x4+40 gives `x3=P`, word 5 of
[`control`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageData.lean#L30-L46). Shift left
by three, load 0x4000 and add to obtain `x11=0x4000+8P`.
At 8824 set `x10=x4+104`. Index i in `Fin 9` then reads
`x11+8i = 0x4000+8(P+i)`. This is the location of
`Fin.natAdd P i` in [`readback`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SplitDecoder.lean#L40-L45).
Unpacking takes the entire 64-bit word to a natural, hence
packing it back at width 64 recovers that same word. These are
the last nine of P+9 words, all aligned and below 0x40b0.
The control words at offsets 104 and 112 are spread and required
mask. At iteration i the bias address is x4+104+8i+16, at offsets
120 through 184. These word addresses are aligned, lie within
the 272-byte row and end below 0xfeb300. This supplies every
read and validity condition of
[`VerifyCoverage.Input`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageRun.lean#L16-L37).
Only [the first 19 words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageCode.lean#L41-L62)
are inlined, so use the loop up to its flag, with no RET.

The proof of
[`VerifyCoverage.run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageRun.lean#L148-L166)
uses a twentieth word for RET. To reach the inlined branch,
repeat the proof on the following code slices. With base 8828,
[`enter`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageRun.lean#L57-L70) uses only indices 0–3.
[`advance`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageRun.lean#L86-L113) uses 4–14 and
[`branch`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageRun.lean#L71-L85) fetches 15. All
these slices come from the 19-word prefix. The empty-list case
of the loop uses just indices 16–18 as detailed below.

The four setup instructions load the two constants, put nine in
`x7` and clear `x12`. At iteration `i`, the two pointers have
advanced by `8i`. Load the digit there and the bias 16 bytes
past the corresponding constant pointer. Since the digit is
less than 54, [`update`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageCode.lean#L18-L39)
gives the flag word. OR it into `x12`, advance both pointers
and decrement `x7`. The BNE displacement −44 returns to the
first body instruction exactly eight times. This proves by
induction that the accumulator is
[`scan`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageWords.lean#L89-L94) on the first `i`
digits at the head of iteration `i` and on all nine at exit.
AND, XOR and the comparison with one give `x12=1` exactly
for `Coverage.wide`. More explicitly, on loop exit the PC is
8892. Use [the first part of `leave`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageRun.lean#L115-L129)
up to `symRun_reloc outRun` on the three `finish` words.
Keep the resulting state at base+76=8904 with the frame and
[`result_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageCode.lean#L34-L54). Omit
`Steps.of_ret`. The full prefix takes 4+9·12+3=115 instructions
and 4+9·15+3=142 ordinary cycles. Its next instruction is
BNE x12,x0,+16. A one skips the three rejection words to
8920. A zero reaches the failure HALT at 8916. By
[`wide_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageWords.lean#L108-L116) with the
validity proved above, passing gives `Covers d`. The block makes
no stores and does not change `x3,x4,x23,x26,x27`. Thus at
8920 the current digit vector is valid, has sum
`435,396,434,397` respectively and passes the wide test. No
count of zero starts has been performed.

## 4. Every column in order

Use `T[c]` and the step packets in Upper cuts §§1–2. In
[`plain`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L54-L61) save `l` in
`x1` and initialize `x25=0`, `x24=0` and `x9=x4+192`. During
the columns `x24` is a bit mask, unrelated to the saved path
pointer. Maintain the following invariant at the head of each
column `c=x25`.

* The completed endpoints `0,…,c−1` have their two low limbs
  at `0x1610+16u` and the next word, for endpoint index `u`.
  Their bits 128 form the low `c` bits of `x24` in that order.
  Its higher bits are zero.
* `x3` is the exclusive end of the current group, `x1=l`, `x4`
  is the control row and `x26,x27` are still leaf and tree.
  The pointer `x9` addresses the next selector base in the row
  at offset `192+8·max(0,c−P)`.
* For folded columns, the completed pairs for the group are
  stored as specified in §4.2.

### 4.1 Plain step and literal

[`mark`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L39-L47) loads field
`first_l+c` using the row pointer at offset 80, where
`first = (48,69,91,112)`. The three limbs in `x10,x11,x12`
represent that entire field. By Accepted bytes §4 the third limb
is zero or one, also for field 133 with the different split.
The plain loop has loaded `x30` from offset 56. This is the
number of short columns. Thus the comparison with `c` and the
subtraction from the regular top at offset 48 give exactly
`T[c]`, also at column zero of HT3. Load `x16=d[c]` from
`0x4000+8c` and set `x15=T[c]−d[c]`. Validity prevents
underflow. The address in `x13` is
`l·2^12 + lf_l·2^16 + c·2^28` and `x14=tree`.

Follow [`ChainDigit.code`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ChainDigitCode.lean#L113-L134)
through its first 39 words, omitting the RET. The 17 setup
instructions copy the label to `x6,x7,x31`, prepare HASH with
source 4096 and output 4160, store the tree and zero padding,
set `x29=131` and `x30=2^33`, and add `x15·2^33` to the header.
At the BEQ, let the current step be `s`. The header now has step
`s`, the remaining count is `T[c]−s` and the live triple
represents `Y[c,s]`.

A zero count branches straight to the three moves of `finish`.
Otherwise the five packing instructions write the header with
`x31` in bit 40 and the two live words. The resulting input is
[`ChainDigit.Address.words`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ChainDigitCode.lean#L26-L43).
One HASH and the eleven update instructions restore the invariant
at `s+1` by [`limbs`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ChainDigitCode.lean#L66-L80), with
one fewer step. The jump of −72 bytes returns to the BEQ.
The largest step stored even at the last update is 53, so the
step field cannot overlap the mask. This proves the claimed list
on each plain column, including an empty list at digit zero.

[`save`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L48-L52) writes the two
limbs returned by `finish` and ORs the third, shifted by `c`,
into `x24`. Since the old mask is below `2^c` this adds exactly
the desired bit. Increment `x25`. The back edge tests the new
index against `x3`. The first group uses `P≥12` columns.

### 4.2 Pair writes and folded steps

At `c=P` use [`PairWrite.setup`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairWriteCode.lean#L65-L84).
The source cursor `x20` starts at `0x1610`, destination `x21`
at `0x3600` and `x22` is a copy of `x24`. Each full write
takes exactly two endpoint limb pairs and two bits, stores
the fixed words at offsets `0,16,40,48,56,64` within the
72-byte slot, and advances both cursors. The first word is the
two-bit value shifted left by 41. The second fixed word is
`x14=tree`. The remaining four words are the low and high
limbs of the two endpoints. Offsets 40,48 hold the earlier
endpoint in column order and 56,64 the later one. Read this from
[`word`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairWriteCode.lean#L36-L49). After six writes
the odd row alone uses the padded write, taking just one
endpoint and one bit, with a zero right label. In particular
the source now points at column `P`.

The [three groups](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L61-L74)
raise `x3` by 4, then 2, then 3. Between them the two cursors
stay at the end of the last write. For the next two complete
slots reset `x22` to `x24 >> P`, using `x3−4`. For the last
slot reset it to `x24 >> (P+4)`, using `x3−2`. Thus at delay
`t=0,2,3` there are exactly `m+t` templates from the first
`P+2t` endpoints, for `m=⌈P/2⌉`. At the final group the saved
source points to `0x1610+16(P+6)`. The writes can change
`x23`, which explains the saved layer in `x1`.

In each folded column `P+i` use the same `mark` with `x30=0`,
so the short-column subtraction vanishes. Use the same setup,
load `x8` via `x9` and advance `x9` by eight. The
[initialization](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundCursor.lean#L15-L33) now has
`x16=x8+2d[P+i]`. The first BEQ exits exactly at zero steps.
For a positive remaining count `n`, the halfword load at
`x16−2` points `x10` to the selected slot plus eight by
[`Present.address`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairSelectorHalfData.lean#L110-L124)
and the selector calculation of Upper cuts §2. The table here
is the literal little-endian [`Half.data`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairSelectorHalfData.lean#L16-L29)
starting at `base+0x2208` by
[`routines`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageData.lean#L81-L83).
There are 8470 alphabet bytes, 46 cap bytes, 188 zeroes
and one eight-byte word before it. The selected slot exists
by the delay bound and the writes just proved.

[`FoldRound.pack`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundCode.lean#L106-L123)
loads the mask at offset −8, inserts the live bit and header,
and writes only the three mutable slot words at offsets
`8,24,32` from the slot start. The
[actual input](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundPacket.lean#L62-L85) therefore
contains all three labels as in Upper cuts §2. Read its reply
at 4160. [`answer (some 0)`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundCode.lean#L148-L163)
has the same label and header update as the plain case, but
decrements `x16` by two. This preserves the fixed template
words even on revisits, as in
[`Output.preserve`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundStep.lean#L15-L41).
The [back edge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairSelectorHalfLoop.lean#L55-L79) goes to
the load while `x16 ≠ x8`. Both cursors, `x9` and the preceding
endpoint bank survive. End with the same `finish` and `save`.
This proves the column invariant and the ordered list by
induction over the positive group sizes. One block per step
gives exactly `∑ d[c]` calls, with no blocks for writing pairs.

## 5. Leaf and nonce

In [`leaf`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L76-L86) restore `x23=l`
and set `x8=l`. Put `n=F_(134+l)`, loaded from `0x3000+160+32l`.
Its bound from the [field data](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageData.lean#L48-L57)
is respectively 8, 3, 8, 5, exclusive. Let `L,M,R` be the endpoints
of the last three folded columns in that order. Write `hi` for
bit 128 and `low` for the low 128 bits. The request starting at
4096 has words

```
H + 2^40 · (hi(L) + 2 hi(M) + 4 hi(R)), tree,
two limbs of low(L), two of low(M), two of low(R),
H = 256 + l·2^12 + lf_l·2^16 + n·2^33.                          (2)
```

For the high bits we need the stronger mask invariant in §4.
[`PairWrite.Bank`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairWriteCode.lean#L23-L36)
alone permits arbitrary bits above the materialized entries.
Here `plain` clears x24 before any column. Each `save` starts
with x24 below 2ᶜ, ORs a **single** bit at c and increments
x25 from c to c+1. The mask is then below 2^(c+1). The
intervening pair writes copy the mask to x22 and consume bits
from that copy. Neither the column steps nor the pair writes
insert any other bits in x24. Thus x25=P+9 and x24<2^(P+9)
when the leaf starts. The shift at 10824 is by P+6, less than
64, so it leaves exactly the three stated bits.

The six full writes from the initial plain group advance x20 by
12·16, the padded write by 16 on the odd rows, and the final
three full writes by 6·16. No later operation changes the cursor
before the leaf loads. Hence `x20=0x1610+16(P+6)`. For j=0,…,5
the [load and store](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L78-L85)
at 10848+8j and 10852+8j read
`0x1610+16(P+6+⌊j/2⌋)+8(j mod 2)` and write 4096+16+8j.
These are exactly the saved low and middle limbs of L,M,R in
order. None of the writes aliases the source bank.

The first call at 10908 writes
its answer `A₁` at 4112, over words 2 through 5.

Use [`LeafDispatch.code`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationLeafCode.lean#L19-L33).
The [branch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationLeafCode.lean#L44-L65) selects the
second call precisely on HT1 and HT2 by bit `l` of 6. In that case
the two shifts keep just the low 40 bits of the first word. This
retains `n`, since `H < 2^40`. Two additions of 1024 change
kind 1 to kind 9 and leave the other fields intact. Zero words
6 and 7. The input of the call at 10960 is therefore

```
H + 2048, tree, four limbs of A₁, 0, 0.                          (3)
```

Again the answer goes to 4112. These are the formats of
[`Packet.input` and `Packet.again`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationLeafPacket.lean#L31-L55)
**with** the extra `n·2^33` in both headers. The cited
`Packet.head` alone lacks this term. Equations (2)–(3) follow
from the actual instructions even at nonzero nonce.

For the last answer `A'`, the terminal loads and remainder set

```
x21:x20 = (A' mod 2^E) + 2^E · (word₂(A') mod 131).
```

The row offset 96 supplies `E−64`. Negating it and taking the
low six shift bits clears all but `E−64` bits of the second
answer limb by a left shift followed by a right shift. Thus the
two summands have disjoint bits. The result is below `131·2^E`.
The nonce and the last triple can be read back from (2). For
a double, equality of (3) identifies the first answer and nonce
but still requires a proof identifying the first request.

## 6. Parents and the next input

[`tree`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L88-L95) restores `x24`
from 4400 and the sibling from 4416 and 4424. Use

```
cut = (512,960,512,312)        height = (8,9,8,8)
e = [lf_l ≥ cut_l]             r = height_l − e
i = lf_l − e · (cut_l/2).
```

Offset 64 supplies the cut, offset 88 the exclusive height.
The unsigned branch and following three instructions give
`x22=i` and `x28=e`. Here `x26` changes from a leaf index to
`512+l·2^12`. For `j=0,…,r−1`, let `i_j = i / 2^j`. The
current node is in `x21:x20`. The first sibling is already
loaded. Every later sibling comes from the current ordinary path
record by [`sibling`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L55-L69)
and Accepted bytes §4.1. That calculation produces a value below
`131·2^120` on the passing branch, tests the low part on each
non-power of two and advances the path pointer by 32 even for
modulus one.

At [`orderPair`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L71-L77) put the
current node left if `i_j` is even and right otherwise. Set
`x14=x17=0`. Write `u,v` for the ordered pair. The six address
instructions of [`parent`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L77-L83)
shift the index first and give this request

```
512 + l·2^12 + i_(j+1)·2^16 + (e+j)·2^28, tree,
two limbs of u, two of v, 0, 0.                                 (4)
```

Here `i_(j+1)<512` and `e+j < 9`. The argument in Ring and owner
trace §3 applies verbatim to the [inline merge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L28-L29).
It uses [`prepare` and `reduce`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PathMergeCode.lean#L98-L111)
without the final RET. By [`parent_value`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PathMergeCode.lean#L74-L96)
the new node is the projection in §5 with `E=120`, including
above a double leaf. The last three instructions install this
node in `x21:x20` and increment `x28`. They preserve the shifted
index, the saved tree, layer, control row and path cursor.

The first parent is outside the repeated climb. Since `r≥7`,
there are exactly `r−1` further iterations. The exit index
`i_r` is zero or one by the leaf bounds. For layers 0, 1, 2
the [handoff branch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L100-L105) then
consumes one more sibling and orders it with this index, without
a further shift or merge. For layer 3 the handoff skips those
instructions and preserves the current node and index. These are
exactly the slots tabulated in Accepted bytes §4.1. The updated
`x4` and `x23` give the next layer's invariant when `l+1<4`.
Otherwise PC 12000 begins the top block. The ordinary cursor
has used 4+a+b slots in the owner, then r−1 at each layer for
the repeated parents, and three handoff slots. Here lf₀ and
lf₂ are both below 512 by the digest split in Accepted bytes
§2. Their e values are zero. Thus in layer order the ordinary
slot counts including handoff are 8, 9−a, 8, 7−b.
The total is 36 for every profile, matching
[`profiles`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageData.lean#L89-L99), and
`x24=0x5000+36·32=0x5480`.

For HT3 specifically, when `lf3 < 312` the index at the top
is `lf3 / 256`. Otherwise it is `(lf3−156)/128`, which is one
for `312 ≤ lf3 < 412`. Thus the final side is `[lf3 ≥ 256]`.
The short-path indicator remains `[lf3 ≥ 312]`. They serve
different purposes.

## 7. Root and exit

For the final current node `x` use
[`top`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L91-L102).
Accepted bytes §4.3 gives exactly the passing opposite operand

```
y = ((F_139 · 75723 + t') · 5 + ρ) · 2^19 + x mod 2^19,
ρ = (pk − x / 2^19) mod 5.
```

The [inherited words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29Images.lean#L207)
at old PCs [0x2c4c,0x2c88) appear at [12068,12128).
For pk=p₀+2⁶⁴p₁ and x=x₀+2⁶⁴x₁ set x17 to five, then load
the two public key limbs at 32 and 40 and reduce each modulo five. Add the results in x10.
The shift at 12092 and the next four instructions form
`(⌊x₀/2¹⁹⌋ + 2(x₁ mod 5)) mod 5` in x11. The unreduced
sum is below 2⁴⁵+8. Add five to x10, subtract x11, reduce
modulo five and shift left 19. There is no borrow. Since
2⁶⁴≡1 and 2⁴⁵≡2 modulo five, this gives ρ·2¹⁹ and the
shift at 12128 recovers ρ. The
[image check](scripts/Uniform2754WorkerThreeVerifierPrice.py)
re-encodes all fifteen words. Both nodes are below `131·2^120`.
Order them by the
side in §6, giving `p*`. Thus
[`RootPackets.Nodes`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeygenRootPackets.lean#L62-L71)
holds at PC 12276 with the full ordered pair. For the last three
calls it matters which words are still in memory at the moment
of each request.

| PC | Request | Answer address |
|---:|---|---:|
| 12376 | `Pk.merge p*`, header `0x80003200` | 4112 |
| 12392 | `Pk.repeatQ 0 A`, header `0x80003a00` | 4112 |
| 12412 | `Pk.repeatQ 1 B`, header `0x80003a00 + 2^33` | 4160 |

Here `A,B,z` are the successive answers. Use
[the three packet definitions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29PkQueries.lean#L19-L42).
In the [actual block](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeygenRootPackets.lean#L20-L56),
the first call has the two ordered nodes in words 2 through 5
and zero words 1, 6, 7. The first two replies replace all four
of those payload words. Only the header stores intervene before
the next calls, and all three zero words persist. Thus the
[merge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeygenRootPackets.lean#L196-L216),
[first repeat](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeygenRootPackets.lean#L242-L262) and
[second repeat](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeygenRootPackets.lean#L264-L288)
are precisely the listed occurrences. This also follows by
following the three binds in [`run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeygenRootPackets.lean#L339-L359).

At 12416 [`PackInput`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeygenRootPackets.lean#L182-L194)
gives the four limbs at 4160, `x12=4160`, `x21=5` and
`x20=pkSumOf p*.1 p*.2`. Apply
[`RootPack.run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/RootPackSteps.lean#L103-L114) and
[`Packed.of_output`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeyExitWords.lean#L47-L53). The
supplied key is intact by §2. Hence
[`KeyExit.run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeyExitSteps.lean#L86-L96) reaches HALT
at 12588 with status zero exactly on equality by
[`Done.execute`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeyExitPaths.lean#L29-L35).
For `M=⌊2^128/5⌋` we have

```
pk = pkSumOf p*.1 p*.2 + 5 · (z mod M).                         (5)
```

There is no wrap, since the right side is at most
`4 + 5(M−1) < 2^128`. The fixed projection is `z mod M`.
Several values of `z` can have this projection. Establishing equality
of two ordered pairs requires further information.

## 8. Count and use in descent

For each layer add one draw, the target sum, one leaf call
with one more on layers 1 and 2, and `r` parents. The four
counts are those in §1. The equality for HT0 and HT2 uses
`e=0` proved in §6 from the leaf ranges and the
[controls at offset 64](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageData.lean#L30-L40).
Allowing arbitrary x₀,x₂ would give only
[`raw_bound`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationBlockCount.lean#L74-L85).
The last three calls are the only
ones after the layers. This proves the claimed total and
the chronological list, with no second verification appended.

The following consequences are deterministic.

* Identifying the actual top merge input with a designated one
  recovers both ordered nodes by reading its four payload words.
  The side is already fixed. Recover the opposite quotient and
  token by Accepted bytes (5), even when the nodes coincide.
* At an identified parent input, ordering and direction recover
  the two children. Every opposite ordinary slot then has its
  unique quotient by Accepted bytes (3). At a lowest parent the
  opposite value recovers the leaf quotient and the incoming
  draw carry by Accepted bytes (4).
* Identifying a first leaf request recovers the whole ordered
  last triple and its nonce by (2). Apply Upper cuts with this
  triple and its local hypotheses. Identifying the incoming
  draw packet gives both children by (1). At layer zero these
  are exactly the children required for the owner descent.

For a proof from a successful exit to a particular signing reply
one must still establish those identifications or charge the
associated events. In particular the three-call comparison in
§7 and the double leaves in §5 require their intermediate links.
This argument supplies the actual verifier record for that proof.
It applies without an issuance premise. Selection and the relation
to the signing history remain separate.
