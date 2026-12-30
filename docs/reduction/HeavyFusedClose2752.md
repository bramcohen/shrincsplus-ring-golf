# Bypassing the largest prefix frontier

The shared H3 replay emits most often at phase two. On phase
two when t is strictly below the final date, keep the cut on
the input, but use neither collect on the output nor a cut at
t+1. Send each emitted edge directly to the closing pool for
t+1, which is necessarily a closing date. The deleted cut is
not a relaxation of a numerical premise. Use the original
rational loss proof on this new replay and compare its final
ticks to the same installed caps individually.

For an unfused description, store the flat edge list at t+1,
put its dropped weight equal to zero and apply the pooled close
to that entire list. step_bound and value_edges already give
the one-step inequality before value_collect. AllCounts follows
elementwise from edges_ok. Hence both steps satisfy the same
dual inequalities, and the carried error still gets the growth
factor and, if nonzero, the same rounding allowance at t+1.
The only zero-drop dates are phase three. The phase-two rule
also applies to a phase-two last date if desired since the
terminal census is linear in its input, but the experiment
keeps collect at a final date.

For streaming, use a tree indexed by an arbitrary natural hash
of the five non-mask fields with a list of parcels at each key.
Merge into the head only on full state equality as in
HeavyCloseCollect, otherwise prepend. Maintain a separate list
of occupied keys, prepending on first use. The invariant is
that this list is nodup and a key occurs exactly when the
corresponding list is nonempty. The tree value is the sum
of total on the listed buckets. Insertion adds exactly one
linear value by merge_eq, since all other keys read unchanged.
A collision neither loses weight nor identifies unequal states.
The validity invariant follows by inspection of the merged head.
Fold over the emitted parcels, then flatten the listed buckets
and use output_bound and collect as before. No sorting of
the phase-two edges or phase-three parcels is needed.

The same stream can be formed from nested folds, by folding
the parcel insertion over the edge list of each retained entry.
The flatMap and append identities prove equality to the flat
description. This is an optimization for kernel space. A
separate numerical replay is needed, since removing a cut can
lower the final loss charge enough to save ticks. The accounting
still charges each entire installed cap and the installed sum
114961936 is unchanged.
