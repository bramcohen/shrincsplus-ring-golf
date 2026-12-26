# From the last three upper endpoints to all the disclosed marks

Unrefereed paper lemma for the [2,752-byte verifier descent](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/docs/CHECKLIST.md#L381-L387).
The [finite check](scripts/Uniform2754WorkerThreeUpperCuts.py) covers all
four row layouts. References below are at
`a37ff80d8f24f108da3adcf070232593c1848c4c`. No new Lean build.

## 1. One leaf

Work at one fixed layer `l`, tree and leaf. Compare a submitted row
with one selected signing row there. The conclusion will identify
**all** the disclosed cuts and their 129-bit values. The proof needs
one possible earlier step per column, even if the submitted suffix
would have many extra steps.

Use [`CountScreen.layer` and `geometry`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752ScreenCensus.lean#L38-L59)
with the [column widths and schedule](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2753CountScreen.lean#L16-L69).
Let `P` be the number of plain columns and `m = ⌈P/2⌉`. There
are nine more columns, numbered `P+i` for `0 ≤ i < 9`.
Let `T[c]` be the width of column `c` minus one.

| Layer | P | m | T[0] | Other T | Sum of digits | Carry count |
|---|---:|---:|---:|---:|---:|---:|
| HT0 | 12 | 6 | 53 | 53 | 435 | 54,398 |
| HT1 | 13 | 7 | 42 | 42 | 396 | 55,563 |
| HT2 | 12 | 6 | 53 | 53 | 434 | 55,713 |
| HT3 | 13 | 7 | 41 | 42 | 397 | 55,304 |

The [four targets and carry counts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752ScreenCensus.lean#L24-L41)
belong to this instance. In particular use 435 in HT0 and the
short first plain column in HT3. The old geometry alone would
not give both.

Let `D` be the digit vector decoded from the selected offer and
`d` the vector for the submission.
In this argument “submitted” means decoded from the response to
the incoming draw using [`Draw.decode`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Draw.lean#L12-L26).
The signature supplies the label at each cut. Put

```
a[c] = T[c] − d[c]           b[c] = T[c] − D[c].
```

Write `X[c,s]` for the selected chain label at index `s` from the
start of the full chain, `0 ≤ s ≤ T[c]`. Its issued mark is
`X[c,b[c]]`. Write `Y[c,s]` for the submitted chain from the literal
`Y[c,a[c]]` through its endpoint. The literal is the **whole** mark
read in [Accepted bytes](Uniform2754WorkerThreeBytes.md) §4. Use this
notation also for digit zero, where that mark is the endpoint.
Both computations use the step and pair conventions in §2.

Suppose the following hold.

1. The submitted draw decodes and passes `Coverage.wide`. The
   selected word is `Screened`. Both computations use the same
   physical address for a given column. The chain values in the
   selected record include each needed predecessor. Whenever the
   proof uses an issued mark, that record describes the actual issue.
2. The last three endpoints agree, in order, at `P+6,P+7,P+8`.
3. For each column and each submitted step `s` with
   `s+1 ≥ b[c]`, if the submitted **projected** result of that
   step is `X[c,s+1]`, its request equals the selected request at
   `(c,s)`. This is a local implication on the given trace.
4. If `b[c] > 0`, the submitted computation does not use a step at
   `s = b[c]−1` with live input `X[c,b[c]−1]`.

Then `d = D`, every submitted literal is the issued mark, and the
rank in the submitted draw is the selected rank. If its carry also
agrees, the draw passes the *signer's* judge. Section 5 gives the
additional premise for identifying the selected draw packet itself.

Equivalently, on the shape and endpoint hypotheses, a failed cut or
mark equality produces either a differing request giving the
indicated projected result or the specified earlier live input.
Neither implication requires injectivity of the hash. Sections 3–4
prove these statements. Section 6 separates the residual events
from any bound on their probabilities.

## 2. Step coordinates and arguments

For `s` from the cut to `T[c]−1` in increasing order, the live
input is the current label. The answer produces the next label by

```
low121(answer) + 2^121 · (word₂(answer) mod 131).
```

Here word indices start at zero. This is
[`ChainDigit.advance`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ChainDigitCode.lean#L66-L76) and
[`FoldRound.result`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundCode.lean#L39-L47). In
particular, different requests agreeing just on this projection
must be included in hypothesis 3.

For a plain step there is one input. For a folded step let `i = c−P`,
`j = T[c]−1−s` and `p = schedule i j`. There are three inputs,
in order the live label and the two members of slot `p`.
Use [the address with this direction of counting](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundChain.lean#L124-L136).
Slot members are column endpoints on the corresponding side of
the comparison.

| Slot | Left and right endpoint indices |
|---|---|
| `0 ≤ p < m` | `2p, 2p+1`, with a literal zero for the missing right endpoint if `2p+1=P` |
| `m+r`, `0 ≤ r < 3` | `P+2r, P+2r+1` |

This is the [padding and source index](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairWriteSpan.lean#L63-L71)
in [`Filled`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairWriteSpan.lean#L87-L89), with
[`right`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairWriteCode.lean#L61-L64).
Padding consumes just the last plain endpoint. In particular slot
`m` still begins at `P` on an odd row. At delay `t` the available
endpoints are the first `P+2t` and the available slots are the
first `m+t` by [`need`, `slots` and `active`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairWriteTier.lean#L20-L42).
For `j ≥ t` the schedule is a residue modulo `m`. For `j < t`
the extra index is zero or one at delays two and three, or two
only at delay three. Thus the given endpoint prefixes suffice
with the actual [three groups of sizes 4, 2 and 3](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L67-L74).

The [selector lookup](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairSelectorTable.lean#L16-L43) gives
`9p` at `row + j`. The [halfword](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairSelectorHalfData.lean#L16-L28)
is `0x3608 + 8·9p`, eight bytes after the start of the selected
[template](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundCode.lean#L106-L123). With `n` steps left,
the [cursor](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundCursor.lean#L29-L35) points at the row
base plus `2n`. When `n > 0`,
[`dispatch`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairSelectorHalfLoop.lean#L82-L99) loads from
two bytes before that pointer. Thus the visited depths in order
are `d[c]−1,…,0`, including depth zero for any positive digit.
There is no load when the digit is zero.

In the [plain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ChainDigitCode.lean#L18-L43) and
[folded](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundCode.lean#L61-L90) requests the first word is

```
(l << 12) + (leaf << 16) + (c << 28) + (s << 33) + (mask << 40).
```

The tree is word 1. Each input contributes its low two words to
the payload starting at word 2, and bit 128 to the mask, live
first. Plain steps have zero padding in words 4–7. The fields
are disjoint since `l<4`, `leaf<4096`, `c<22`, `s<53`, `mask<8`
and the tree fits in a word.
In either case equality of requests recovers the full live label,
and on folded steps both ordered endpoints, including their high
bits. The fixed digit index tells which form is in use, even for
zero payload words. No deduction of an operand from a truncated
label is used.

## 3. Backwards at one known endpoint

Fix a column with equal endpoints. Omit `c` in the indices. Work
down from `T` to `max(a,b)`. At each step `s` of this common
suffix, equality at `s+1` and hypothesis 3 identify the packet.
Section 2 then gives `Y[s]=X[s]` and, for a folded column, equality
of **both** slot members at that step. This works also at equal
cuts. A conclusion just about a strictly longer chain, such as
[`fold_chain_dominance`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752FoldDominance.lean#L62-L85),
would leave the equal-cut operand claim to prove.

If `a < b`, equality has reached index `b`. The submitted step
`b−1` exists and gives `X[b]`. Hypothesis 3 applies once more, so
the live input there is `X[b−1]`, contrary to hypothesis 4.
This also covers `b=T`, with empty common suffix. If `b=0` the
case `a<b` is impossible.

Thus `d ≤ D`, the submitted literal equals `X[a]`, and **every**
submitted folded step in this column has equal operands on the two
sides. For `d=0` this says the literal equals the endpoint. At
this point the literal need not yet equal `X[b]`.

## 4. Which endpoints become known

[`Draw.readback`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Draw.lean#L83-L99) gives validity,
the carry and rank bounds and `rank d` equal to the decoded index.
By [`wide_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageWords.lean#L108-L117) validity and
the wide test give `Covers d`. The [first-visit proof](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2753CountScreen.lean#L83-L105)
only uses the widths, offsets and delays. In particular `FirstVisits`
is definitionally unchanged upon updating the target in
[`row`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752ScreenCensus.lean#L43-L44). Apply
`covers_iff_visits` at this updated target. Every slot has some
witness `(i,j)` with

```
0 ≤ j < d[P+i]          schedule i j = p.
```

By §2 this is an actual step in the submitted column. The
[delay rule](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2753CountScreen.lean#L37-L50) puts every
possible such witness in the following groups. Apply §3 to all
newly known endpoints before using any of their steps.

| Slot to recover | Possible witness offsets i | Newly known endpoints |
|---|---|---|
| `m+2` | 6–8, at `j=0` | `P+4,P+5` |
| `m,m+1` | 4–8 | `P,…,P+3` |
| `0,…,m−1` | 0–8 | `0,…,P−1` |

The first line uses precisely the three endpoints in hypothesis 2.
In the next two lines all possible witness columns have already
been reached. The last line consumes one actual endpoint at the
padded pair. No reachability argument through unknown endpoints
is needed.

Now apply §3 to the plain columns as well. Every `D[c]−d[c]` is
nonnegative, and these differences sum to zero by validity of the
two words for the same row. So every difference is zero. In
particular `a[c]=b[c]`, turning the literal equality from §3 into
equality of issued marks, including all zero-digit columns.
This proves the cut and mark claims. Agreement of ordered last
triples at four selected leaves therefore suffices under the
remaining local hypotheses for all `21+22+21+22=86` upper marks
in [Accepted bytes](Uniform2754WorkerThreeBytes.md).

## 5. From rank to the incoming pair

Let `A` be the answer to the submitted draw. By §4 and
[rank inversion](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752ScreenCensus.lean#L81-L97)
its index is `rank D`. Let `h` be the selected carry for this
leaf. Equality of the leaf sibling gives the required carry
agreement when the selected sibling has residue `h`, by
[Accepted bytes](Uniform2754WorkerThreeBytes.md) §4.2.
Now [`Draw.accept`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Draw.lean#L101-L105) is true
on `A` at `h` with [`CarryPath.strict`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752CarryPath.lean#L31-L37),
because `D` is screened. Apply
[`accept_strict_eq_ok`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752DrawJudge.lean#L61-L70).
This proves `(judgeAll l h).ok A = true`. The two-start
restriction came solely from the selected word.
[`Coverage.strict_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageDraw.lean#L25-L56) counts the
short column at its own maximum.

For a fixed address, `h` and `D`, the number of 256-bit answers
with this carry and word is exactly `2^112 · 128070`.
Apply [`accept_card`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752DrawCount.lean#L53-L64)
to the test “word equals `D`”. The filter on valid words is the
singleton by validity of `D`. Equivalently, on the low 144 bits
[packing](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Draw.lean#L56-L68) and readback give

```
rank D + (h + k · newCT l) · newNX l,       0 ≤ k < hits.
```

Here [`hits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2753ScreenRates.lean#L45) is
`⌊2^24 / 131⌋ = 128070`. Thus several low parts and every high
part are possible. Equality of rank and carry alone cannot
identify a raw response or a request.

Now suppose the selected offer history at this address is one
successful invocation with this judge, including all its offers
in order. On any examined packet the compared answer is the
same as in that history. Suppose also that no unexamined packet
used here attained this particular target word and carry.
Then the submitted draw packet is exactly the selected packet.

Indeed, the packet must have been examined. In
[`offP`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29SrSpec.lean#L298-L304) the first good answer
terminates the offer list before either stopping test.
[`tryP` and `restUP`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29SrSpec.lean#L308-L332) either
return that success or fail after a good answer. They never
continue to a later offer after it. This proves the claimed fact
on the successful [`fullUP2752`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Loop2752.lean#L23-L33)
history with this judge, also across the change of phase.

For HT0 use the actual owner search instead.
[Ring and owner trace §3.4](Uniform2754WorkerThreeRingTrace.md#34-one-owner-history-at-a-fixed-place)
proves the chronological first-good property with this judge
and its invariance on successful visits at fixed p. That lemma
uses only signer data. Here, in either history, an examined
occurrence of the submitted packet has the same answer and
therefore passes the judge. Hence it is the selected offer.
Agreement and exclusion of unexamined hits are still required.

Use [the physical draw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L16-L24)
with 128-bit ordered children `u,v`. The eight words are

```
4 + (l << 8) + (leaf << 12), tree,
lo64(u), hi64(u), lo64(v), hi64(v), 0, 0.
```

Thus equal packets recover the ordered pair. The layer is in
bits 8–11 here. The layer of a chain step is in bits 12–15.
For HT0 this is exactly the packet at the end of
[Ring and owner trace](Uniform2754WorkerThreeRingTrace.md),
equation (4). A successful invocation describing a different
draw, a history with a different carry, or a union of several
independent search histories would not justify this step.

## 6. Scope and reproduction

The proof starts with a row trace in the indicated conventions.
For the full image one must connect the instructions to that
trace, recover the ordered last triple from the selected leaf
call or calls, and recover the sibling. On layers with a repeated
leaf call this needs the link through the first answer as well.
A correct selected history at the actual address and agreement
across issues at that address are separate obligations.

For application on a public log, keep the earliest public stamp
of a packet across the boundary between the player and the
verifier. The differing-request case concerns its projected
output, and the earlier-input case requires an unreleased
argument at first use. Prove the release and pricing assertions
against the actual log, including other issues, copies of the
same operand and any intervening grants. The following cases need separate treatment.

* When `b[c]−1 = 0` the earlier input is a field start. Here
  `D[c]=T[c]−1` and `d[c]=T[c]`. A screened selected word exposes
  at most two zero starts per leaf by
  [`screened_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752ScreenCensus.lean#L54-L61).
  With the same word on repeats and no additional openings,
  at most `2g` distinct indices arise from these issued starts
  in a group of `g` leaves. The evaluation law given those
  openings and the absence of other releases must still be shown.
* For `b[c]−1 > 0` the predecessor is an ordinary chain label.
  A folded step may use more than one unavailable argument.
  A public ordering of the required inputs can place the live
  one first. A padding zero is always available. The conditional
  law, including all uses of a shared label, still needs proof.
* The rank count yields probability `128070 / 2^144` for a
  single prescribed target under a uniform fresh answer. That
  use requires uniqueness of the target at the given packet
  and uniformity after the relevant conditioning. The integer
  count does not supply these hypotheses or pay a second event
  on the same tick.

From the public repository root run

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeUpperCuts.py
```

The check generates both selector banks. For each of the 36
folded columns and every permitted digit it walks the halfwords
backwards, checks the available prefix, and compares the visited
slot mask with both the first-visit thresholds and the clipped
[64-bit coverage calculation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageCode.lean#L18-L39).
The lane tests combine by OR, so the one-column checks cover
their contribution for arbitrary neighbors. It also checks the
three successive endpoint sets in §4 against all possible
witnesses and the cut arithmetic of §3 at every column.

| Layer | Halfword loads over all digits | Ordered cut pairs over all columns |
|---|---:|---:|
| HT0 | 12,879 | 61,236 |
| HT1 | 8,127 | 40,678 |
| HT2 | 12,879 | 61,236 |
| HT3 | 8,127 | 40,593 |

These are check sizes. The count of chain calls in a single
successful row is its target sum in §1. The check makes no hash
queries and establishes no probability or execution premise.
