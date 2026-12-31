# One leaf mass for the reader applications

Review of 1.1.1.11 and its six inputs at ReaderJointAssembly2752
§1, 93e7061c0. The physical construction of the normalized conditional
draws is an input. The argument checks the tag and projection steps
given those draws.

## Key and live tag laws

Use the domain Dm throughout. At the source stage retain the raw
ticket, secret and entire original table. Keep the private ticket
and later decorations through the salt highs in the finite index.
The support subtype Z is finite by the finite dependent products.
Put the actual rational path weight on Z. Its key uses the raw
value, secret and original table. The indicator of this key is
constant under extension by any later decoration.

Fix k. Summing out the final decoration multiplies the prefix
weight times its key indicator by one, by normalization at that
prefix. This includes a deterministic default on an unsuccessful
branch. Repeating backwards removes all later choices. Restriction
to positive support deletes only zero terms by nonnegativity.
For the raw component sum the tickets representing the chosen
raw value. If L is the layout count and n the fibre size of that
value, its probability is 1/(L n). For S secrets and d elements
of Dm, independence of the original secret and table gives

    mass k = 1 / (L n S (2^256)^d).

The n factor is essential when raw values have unequal layout
fibres. This is atom in Uniform2752ReaderTagLaw. Rewrite
ReaderMeasureRep2752.sampler_point by this equality to obtain
the pointwise equality in Leaves.Represents. This works for the
refined index directly, without identifying its type with that of
the particular leaves used by ReaderMeasureRep2752.represents.

Set F = LogRows.failure hb C with the focused owner and the same
upper records. ReaderMeasureMask2752 unfolds it to productFail
on L2752 Dm and W2752 with Ut₀, Us₀, Ub₀ and Uo₀ for hb and C.
The at_key equality applies to the original table. A posterior
replacement does not change the definition of this source event.

Apply Leaves.tags with u k = usable (F k) and the normalized SF
draw on each live leaf. Uniform2752ReaderTagSupport defines active
as the conjunction of u and positive key mass, giving hu by first
projection and full by pairing. For a live key k every leaf with
that key belongs to LiveLeaf. Sum over its selector indices to
recover its leaf mass. All other terms of the key filter vanish.
This proves tag_mass, including when a key has several leaves.
The underlying Leaves of tags is unchanged. Use this same Tags
value in the failure and physical comparisons. Excluding a dead
leaf from the selector sum never removes it from Represents.

## Middle marginals at 9.5.2.2.4–7

Use ReaderMiddleProbe2752 at ec6fcb778 and the interfaces at
fea73fa26. Remove the selected index before mapping other examined
indices to labels. A finite image has cardinality at most the
domain size. This gives at most 4 and 24 excluded labels from
slot bounds 5 and 25, respectively, assuming the selected index
is among those examined. Removing only a guessed label without
that membership proof would not give the decrement.

For a probe equal to some pair, probe_iff gives its graph.
The adjacent-label replay premise gives Request.Same at the
selected coordinate, so transport restores that probe on the
second assignment. These are exactly the quantifiers of StableAt.
For the weighted sum at a fixed step, a hit covered by an active
request gives wins using val and Request.hit. Conversely a nonempty
probe gives active by probe_iff, and hence its indicator is bounded
by the live contribution. Multiply by the nonnegative weight,
sum on the box, and multiply by the nonnegative class scale.
Use the destination identity on the hit for cover and separately
on the live contribution for charge. The two inequalities point
in opposite directions relative to their corresponding grid sums.
This is the comparison in ReaderMenuMarginal2752. For the weaker
partial_eM input only these two projections are needed. The
inactive case is checked in [IssuedRecords2752](IssuedRecords2752.md).
