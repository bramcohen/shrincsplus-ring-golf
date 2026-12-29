# Recovering the 2,752-byte reader mask from the row decisions

The four predicates in `RowsPremise` determine the **whole mask** at
the witness `W2752`. This resolves the completion objection in the last
section of [UsableRecord2752](UsableRecord2752.md) for this witness.
The separate restriction on access to the raw table remains important.

## Why the existential disappears

Fix a key (ρ, sk, x) and evaluate the four rows at ρ, sk. At an upper
address a the field tests whether there exists y agreeing with x on
F(a) and satisfying W(a,y). The row congruence gives W(a,x) from
such a y. Conversely choose y = x. The three instances are
`mem_field_top`, `mem_field_suffix` and `mem_field_branch` in
[MaskUpperWitness](../../src/Uniform2752MaskUpperWitness.lean).
The same reasoning applies to the owner predicate by `OwnerRow.W_congr`.
[MaskOwnerWitness](../../src/Uniform2752MaskOwnerWitness.lean)
combines it with the upper clear tests in `mem_leafField`.

Consequently at b = record(ρ, sk, x) the three upper sets have
membership predicates bt(b), bs(b) and bb(b). Leaf membership at p is

    (¬bb(b,p.2) ∧ ¬bs(b,p.2.2) ∧ ¬bt(b,p.2.2.2)) ∧ bo(b,p).

This is a definition of four finite sets for every b, including values
outside the range of record. [Reconstruct](../../src/Uniform2752ReaderReconstruct.lean)
uses extensionality of those sets to prove the formula at every key.
No first-pass probability estimates enter the identity.

## What can be exposed

On the supported joint draw, `rec_keep` identifies b with the projection
of the exposed data. Thus equal exposed data imply equal masks, strong
tests and usable tests. In particular adjoining usability as an extra
coordinate does not refine any supported fibre. The decision bit need
not be separately conditioned on. [Exposed](../../src/Uniform2752ReaderExposed.lean)
also gives the expectation identity for a statistic of the **key and
mask** by first using `joint_fst` and then replacing the mask on support.

The representation alone does not constrain what record contains.
For example an identity record can determine the mask and also reveal
the entire raw table. The intended physical application still needs
the specified coarse record and its joint law. The private map in
[ReaderRecord](../../src/Uniform2752ReaderRecord.lean) retains the key
record and the restriction to readCells. Equality of any valid private
records implies equality of these data. They are unnecessary in the
exposed representation above.
