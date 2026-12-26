# Shared leaf reads in a fresh signing attempt

Paper argument, 26 December. This supplies a choice of coordinates and a
collision budget for [the scan form](../../src/Uniform2752FreshScan.lean).
It assumes bottom-up stopping and the address and data dependencies below.
It does not choose a wire or prove the signer implements them.

## Which words have to be fresh

Rank `owner, first, second, third` by 0, 1, 2, 3. Give each search its node
and offer words, keyed respectively by the whole place `p`, `p.2`, `p.2.2`
and `p.2.2.2`. Include in each lower tree's scan the final leaf randomness
used **at that tree**. These families require distinct layer, kind and
position tags and separation from the base, seed and message words. Keep
the top key tree in the base. The foot of a failure includes the calls
through its failed stage and no later scan.

For a [selected unused place](../../src/Uniform2752DigestRates.lean),
`p.2` differs from that of every failed place. A second-stage failure
excludes equality of the last two indices. A third-stage failure excludes
equality of the last index, hence also of the last two. Thus the scans at
all ranks through each failure have different positions. Higher ranks are
absent from its foot. These are the two cases in
[FreshScanRank](../../src/Uniform2752FreshScanRank.lean).

If the [top quotient supplies the carries](SignerMap2752.md), defer the
upper siblings to their own trees. If an earlier stage reads a sibling
for its carry, the raw final leaf word can already be locked. Use the
following representation in the probability proof.

## Reveal the carry first

Give each distinct lower final leaf query two independent uniform 256-bit
words `a,b`, reused on every occurrence. The second words live in disjoint
auxiliary coordinates. For [leaf width](../../src/HypertreeLeafAnswer.lean)
`w`, set `x = a mod 2^w`, `C = CT` for that leaf's carry, and write
`x = r + C k`, with `0 ≤ r < C`. Keep all higher bits of `a` and replace
its low field by

```text
m = 1 + floor((2^w - 1 - r) / C)
x' = r + C ((k + b) mod m).
```

For fixed second words these translations permute each residue class,
hence the entire oracle table. The effective table is exactly uniform,
including for adaptive calls. The packed leaf adds the unchanged digit
`(word₂ mod 131) 2^w`, so its residue modulo `C` is unchanged.

Run the comparison visit on these coordinates. A pre-read may lock `a`,
the chain and the coefficient buffer. It needs no `b` if only the carry
affects decisions through failure. Defer the full value, including any
cached quotient, until its tree or successful output needs it. Put `b`
in that tree's scan. A repeated address gets the same effective answer.
This preserves retry decisions pointwise against the effective table.
It charges no extra physical hashes. The argument concerns this equivalent
visit on an enlarged table. It gives no fresh bit to a raw word already
fixed by [the original frame](../../src/Uniform2752FreshScan.lean).

## Cost per lower tree

Condition on the non-scan inputs that determine the distinct final leaf
addresses and on all their `a` words. Do not select leaf pairs using their
`b` words. At a bottom join take every unordered pair of slots. Conditional
on one word, the other's low field has atom at most
`ceil(2^256 / m) / 2^256`. The [carry counts](../../src/Uniform2752ScreenCensus.lean)
are at most 55,713 and widths at least 119. With `N = 2^119` this atom is
at most `55714 / N`. [The shapes](../../src/Uniform2752Trees.lean) give
256 groups of 16 for HT0 and HT2, and 496 groups of 6 for HT1. At all
other joins retain the original independent node draws and even allow
the full [sum of squared widths](../../src/Uniform2752CoverOtherLow.lean).
The resulting union bound fits [Cover.other](../../src/Uniform2752JoinTails.lean)
separately at each visit to each tree.

```python
from math import comb
N, T = 2**119, 2**256
m = N // 55713
assert N * ((T + m - 1) // m) <= 55714 * T
pairs = max(256 * comb(16, 2), 496 * comb(6, 2))
ordinary = 21976**2 + 254 * 4964**2 + 1023 * 18**2
assert ordinary + pairs * 55714 == 8453699292 < 2**33  # divided by N gives < 2**-86
```

The bottom joins have modulus one. Only the twin check there needs this
replacement. Use the remaining node and offer bounds conditional on the
prefix they allow. An implementation still has to exhibit the coordinate
split, justify the deferred dependency and address separation, and show
that every retry is covered by the row failures. In particular the biased
conditional leaf field cannot be passed to a lemma requiring a uniform
low word.
