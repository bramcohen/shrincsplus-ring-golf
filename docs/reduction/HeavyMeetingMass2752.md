# Exact mass in a fixed physical block

Use the positions and enumeration of HeavyStarts. For target word b
and actual indexed draws x let tracks(x,y) require equal starts
and equal helper rank indices, with y agreeing on the read intervals
of x. Define lift(x,p) to keep the starts and ranks and substitute
the tuple p of four-bit words. This is injective in p by projecting
each draw onto its word. Its image on the product of the completion
sets is exactly the set of tracked y. This remains true when the
ambient set of y is restricted to feasible draws at the given h and
actual mask by completed_mem. The converse just takes p from y.

Charge a draw y the factor 2 raised to the sum of its read lengths.
On the image this equals the factor for x by stop_eq and read_length.
Dividing this factor by 16 raised to the number of positions gives
the product of paddingWeight. Thus its sum on the restricted tracked
fibre is one by family_unit. Include an arbitrary coefficient depending
on the common mask. All terms in this fibre have the same mask, so
this coefficient passes through the identity exactly.

Fix a reference ordering for the ordinary arrivals. Precompose by
every permutation of the ordinary slots, keeping the initial and
forced orders fixed. The named ordinary labels recover this permutation
by injectivity of the reference ordering. The preceding identity for
each permutation gives the same coefficient. Divide by the factorial
and sum by order_average, retaining separate terms for equal draws.
No ordering of entering labels or mask multiplicity is introduced.
After also multiplying by the reciprocal target and helper index
volume, the per-term scalar is precisely the block factor in (2)
of RetainedContact multiplied by the read factor. The projection
of the physical uniform rank average is a separate step.
