# A single shared service tape at 2,752

This is the source counterpart of the [destination match](ReaderDestination2752.md).
The reader fixes one tape d in the exterior for all pairs of halves.
At a fixed pair the tag and the table of starts and options are drawn
before d. The source atom must count d exactly once.

## The source calculation

Fix an exterior i without the tape, and a pair j. Let L(i,j) be the
finite completion space used to draw the tag and the two tables.
The actual completion space C((i,d),j) can use a different representation
for each d. Supply an equivalence from it to L(i,j) that preserves the
tag and the two tables. The observed tape must equal d.

For any selected atom (r,H,d₀), reindex the inner mean over C by the
equivalence. For d different from d₀ the entire term is zero. At d₀
it is exactly the original mean over L. The outer uniform average thus
multiplies by the reciprocal of the tape cardinality. This works with
arbitrary variation in the completion sizes across i and j. In
particular it imposes no uniformity across different placements.

If the tag b identifies its key, the atom at any different key is
empty. At the matching key it suffices to bound the probability of
(b,r,H) by the tag mass times the starts and options probabilities.
The atom law samples these two tables and an independent uniform tape.
Multiplying both sides by the tape factor yields the one-pair bound
used by the [source count](../../src/ReaderCompletedAtoms2752.lean).

## The destination calculation

For each i,j the completion can be indexed by a placement and an
assignment of its free words. Each assignment has the same weight
in this presentation. More general weights can use repeated placement
indices when an exact finite representation is available. For each
placement independently, hold the first four tape words fixed and
permute the suffix and free words together. A common readout applied
to the original and exchanged tables therefore gives equal means.
The denominator is the size of the entire dependent sum. Normalizing
inside each placement would in general change the answer.

The [joint mean](../../src/Uniform2752ReaderJointMean.lean) and
[installed law](../../src/Uniform2752ReaderJointLaw.lean) implement
this comparison. [PreparedLeaf.installed_match](../../src/Uniform2752ReaderInstalledPlan.lean)
uses the actual suffix schedule. It still requires a completion
indexing and the pointwise identifications of both readouts.
