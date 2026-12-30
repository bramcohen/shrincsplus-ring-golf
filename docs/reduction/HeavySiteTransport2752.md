# Matching increments as physical transport

Fix the common BandSites layout L and target y. Index the two lists
of ordinary roots, concatenated, by a duplicate-free list of slots
omitting L.first. At slot t the offering function vanishes off
L.model.sitesOf t. On that set bound it by L.donor and bound the
edge times 2048 by excess on the indicated pair of physical sites.
The latter is the rate before the direct and outer relaxations.

Distribute the factor 2048 into the finite sum and restrict to the
owner set using the support equation. Monotonicity and rate_bound
give the corresponding inner term of L.transport. Induct on the
slot list, inserting each slot into the sum over the tail's finset.
Erasure of L.first leaves this finset unchanged. Splitting the list
map and sum at the first-root boundary therefore bounds both passes
by one transport. Apply fast_transport once to those same sites and
the actual donor vector. This preserves the common head and path
through the joint lag comparison. No independent maximum is used.
