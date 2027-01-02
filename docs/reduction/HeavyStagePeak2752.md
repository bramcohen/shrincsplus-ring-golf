# Labelled entries and the physical peak

Implement the label of [HeavyMiddlePaths](HeavyMiddlePaths2752.md)
as an incoming state, an outgoing state, and a member of Fin 15.
The states are count in Fin 34 and flag in Fin 8. A matrix entry
is zero unless the two state indices equal the label indices.
The plain price is the X price for this arrival count. The changed
price is Y plus normal times X in block floor((j+1)/4) and Y elsewhere.
For a split of the chronological list into prefix, head and suffix,
starting with (v,normal·v) or with (v,0) leaves the same first
coordinate at every cut. The second coordinate of the former exceeds
the latter before the head by normal times the current first vector
(as an equality of sums, also at zero). At the head inserting the
extra term makes both pairs equal. This follows by distributing
the state sums over addition and multiplication by normal. The suffix
therefore gives identical final pairs. This statement concerns the
unrounded path product.

For z<9 put the test at C+m−h with the same saturation as
MiddleBand.adjusted. In later blocks put it at zero. For any finite
list of stages, maximum ≤ e iff all the individual tests are ≤ e,
by induction on the length and max_le_iff. For a path whose incoming,
arrival and survivor fields agree with the three physical counts on
the first nine blocks, the test on those blocks is definitionally
MiddleBand.adjusted. Restrict or extend the bound on all tests by the
inclusion Fin 9 into Fin 11. Then peak_le gives equality of maximum
and the physical peak by antisymmetry, so atPeak proves exactly the
filter test on that path. No condition on either flag is needed
for this equality.
