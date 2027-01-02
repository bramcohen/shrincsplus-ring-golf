# The installed source law also survives the actual quarter rebase

Keep the raw ticket, column key, and the seed words fixed. The deployed
quarter rebase is `QuarterShift.phiShiftEquiv`, using the deep zeros
computed at its own input. It is a permutation of the ordinary table
space: the deep mask is unchanged by the quarter swaps, so evaluating
the rebase twice uses the same swaps.

Every coefficient request lies outside the quarter addresses.
`Reader.PM.request_ne_ring` proves disjointness from every ring
address, which is stronger than disjointness from quarter rings.
Apply `phiShift_off_quarter` to each coefficient coordinate and
then gather. The quarter rebase thus preserves each installed
raw fibre, including when applied after actual chain placement.

Use the installed-table and overwritten-placeholder splitting of
`ReaderInstalledChainMarginal2752` for the composite permutation:
first finite chain placement, then the quarter rebase at that
placed table. Its component permutations both preserve the same
raw fibre. The lift preserves the uniform mean of every physical
table observable, at each fixed raw ticket, column and seed. The
same conclusion follows for the other composition order, with the
same seed held fixed. That conclusion is about the table law, not
equality of the two resulting physical tables.

The independent seed/salt/rank book samples its seed before decoding
the posterior at any particular ordinary table, so this fixed-seed
identity can be averaged over its seed. It cannot instead be applied
after choosing a seed as an arbitrary function of the ordinary table:
a table-selected permutation need not retain the table's original
law even if each fixed-seed permutation does.
