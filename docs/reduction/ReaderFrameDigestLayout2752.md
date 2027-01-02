# Agreement of the message layouts at 2,752 bytes

RL-12 compares the signing frame with the fitted posterior frame at the same
observed word. The two definitions use distinct implementations of the parser.
On this point their acceptance tests and their decoded fields agree. The
remaining comparison concerns the permitted set of places.

Let `P0` be `Interval.point2752` and let `w : BitVec 256`. The first
statement for transcription is

```lean
theorem good_iff (w : BitVec 256) :
    Uniform2752.Digest.good w ↔
      DigestP.good P0 (DigestP.limbs w.toFin)
```

In both parsers, split the input at 64, 78, 128, 130, 192, and 193
bits. The first two fields and the two gap fields form the 81-bit raw
coordinate. The remaining fields give the same three limbs. Both accept
exactly when the three quotient bounds hold and the combined quotient
is less than `5713 * 75723`, because `P0.h = 197` and `P0.T = 75723`.
The ambient cutoff in `Alias29.U2754.Digest.accepted` disappears in the
restricted parser. Its bound is used only to construct a subtype proof.

For a successful signing parse `a : Uniform2752.Digest.Accepted`, put
`b := ⟨a.val.toFin, (good_iff a.val).mp a.property⟩`. Define
`repack : Uniform2752.Digest.Packet × Uniform2752.Digest.Token →
DigestP.Physical P0` by
`((s,q,z,r,k,j),m) ↦ (s,(q,z),r,k,m,j)`. The packet and the target
physical value are dependent pairs at their place `s`. The exact
statement is

```lean
theorem layout_eq (a : Uniform2752.Digest.Accepted) :
    DigestP.layout P0 ⟨a.val.toFin, (good_iff a.val).mp a.property⟩ =
      repack (Uniform2752.Digest.layout a)
```

Both parse maps yield raw, the first remainder, the combined quotient,
the middle quotient and the last two remainders. Their remaining splits
use the same radices for the low fields, top fields and ranks. The mark
is the combined quotient modulo 75723, and its quotient by 75723 is the
joined carry coordinate. For a joined input, write `A = a + 128*c`,
`B = b + 16*d` and `i = 29*q + e` with `e < 29`. In the signing
parser the two inverse low splits build the rectangle index
`A + 4992*B + 10782720*e`. The fitted parser's `MapP.flatten`
gives the same index and `q`. Both use `Alias29.point` to expand that
index and keep the same multiplicity rank. Equality of index values
lifts to equality of indices by `Fin.ext`. Proof irrelevance handles
the different subtype bounds. The rest of the composition just moves
the mark after the ranks. One implementation can prove the generic
repacking lemma adjacent to the signing layout, where its private
equivalences are in scope, and specialize it to `P0` in the reader.

Write `pairCarry pair` for the fitted carry taking `Top.markFor pair`
at the last component of the place and ignoring the other four
arguments. The fitted check at any mask `m` and this carry satisfies

```lean
theorem check_iff_pick (pair : Node × Node)
    (m : Mask (Fin 512)) (w : BitVec 256) :
    Draw2754P.check P0 m (pairCarry pair) w.toFin = true ↔
      ∃ s, Uniform2752.Digest.pick (TopTokens.mark pair) w = some s ∧
        s ∈ m.allowed
```

Split on `good_iff`. In the accepted branch, rewrite the layout above.
Both equalities of tokens compare the parsed mark with the same
`Top.markFor` value. When the fitted check succeeds, `Draw2754P.read`
also has first projection `s`. Thus the rare branch has the identical
characterization with the permitted set
`Search.bare.allowed ∩ (Wide.data z).s`. Inactive frames have empty
permitted set. These statements hold for an arbitrary pair and word.

Combining this with the observed-word and carry arguments requires only
agreement of the signing acceptance predicate with the selected permitted
set at any place returned by `pick`. On a frame where `pick` succeeds
at `s`, the signing guard holds exactly when `r.accepted s`; the fitted
guard holds exactly when `s` lies in the permitted set. When `pick`
fails, both outputs are empty regardless of the permitted set. Equality
of either masks or acceptance predicates outside the selected place is
therefore unnecessary. The retained-reach interpretation of
`Source.Wins` still needs a separate argument at that place.
