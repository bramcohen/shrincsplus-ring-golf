# Permissions for the physical lower leaf builder

Use `SignerLog.Leaf.build_prefix` for the builder instead of dropping its
stopped trace. It returns the same `Leaf.Trace`, block count, cycle bound,
and `Built` witness needed to construct the fixed prefix and its exact timed
raw calls. Its additional `TracePrefix` is on that same list and endpoint.

Apply `LowerLeaf.installedQueries` to this stopped trace twice, taking the
same builder entry, tree word, seed words, and certified step count both
times. The comparison premises are reflexive, and the trace length is
`LowerLeaf.All.blocks l` by `build_prefix`. The permission conclusion
holds for every packet on the same physical builder list, with any supplied
row address `a`. No relation between distinct runs is needed for this use.

The four-instruction launch is ordinary and contributes the empty list, so
the timed lift leaves the builder permission proof valid unchanged. In
particular, its first-word inequality excludes every query of the form
`SaltWire.message entry salt`, whose first word equals 3. A report carrying
the builder and search lists separately can now keep this permission for
its whole builder part, without comparing two independently chosen traces.
