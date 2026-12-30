# Conditional input laws at 2,752

This supplies the local counting argument for
[the live step comparison](ReaderStepFees2752.md). It works on usable
exteriors. For each index partition by the frozen data for that test,
the bid row and its active bit. No bid target is part of this key.
The input rate depends only on the last two components. A group
containing no charged hit contributes zero on the left. In any
other group the following are sufficient conditions.

## Uniform inputs

Write G for a group, X for the observed finite value, and Gₓ for
the samples with X = x. Suppose replacing x by y maps Gₓ into Gᵧ
and replacing y by x restores the original sample. The first map
is injective on Gₓ. Summing |Gₓ| ≤ |Gᵧ| over y gives the uniform
bound. For a fixed submitted operand, the tested values and rates are

| Input | Tested value | Rate |
| --- | --- | --- |
| Ordinary deep or quarter | low 121 bits and limb modulo 131 | m |
| Deep output at (45,33) | low 121 bits and limb modulo 135 | rateV |
| Deep output at (45,34) | low 128 bits | floorQ |
| Upper interior | low 121 bits and limb modulo 131 | rateC |
| Upper start | one encoded field element | rateP0 |

Here the limb is bits 128 through 191. The missing operand at a
unary deep step is one degree higher on the same row. A pair step
comes from a row below 45 and reads degree zero. These alternatives
explain why the two exceptional prices are indexed by output
degree. The quarter observer chooses the left zero if unavailable
and the right zero otherwise. At a start, an injective encoding gives
at most one accepted field value, including when no value is accepted.

## Middle inputs

Fix the exclusion sets Eᵢ in the group, each of size at most 24.
For every allowed tuple x the unnormalized count must factor as

    (∏ᵢ mass(xᵢ)) · ∑_{b satisfying P(x,b)} wt(b).

If P is invariant under one allowed coordinate replacement, the
second factor is constant on the box. On a nonempty group the
normalization theorem in Uniform2754TransportJoint gives the product
of conditional label laws. The blind query theorem in
Uniform2754TransportBottomDriverProbe bounds the hit fraction by
m / (1 − 24m). Its hypothesis requires that changing just the tested
coordinate from a hit leaves the chosen coordinate and candidate
unchanged. An empty group requires no division.

## Remaining application

These bounds require a choice of frozen data for each family. For
the actual sampled reader it remains to verify preservation of the
group under the changes, the input representations, and the middle
factorization and blindness conditions. Merely showing that one bid
has a particular row price does not establish its conditional law.

[The exact checks](scripts/reader_input_laws_2752.py) verify the two
projection ceilings and enumerate smaller examples with two excluded
labels and one previously opened affine evaluation. The examples
check the normalization and reversible change of value.
