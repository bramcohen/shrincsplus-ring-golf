# Port the CachedCheck memory split

The integration base is `752b4c1cab`. It still puts all 41 cache
tables and proofs in Alias29CachedRows. The existing port in
`906c04f8b9` places the cache definitions and each table check in
separate modules. Use only that cache family and its later fixes.
The 16-way check split is `cf24129fa4`, with Check00 added at
`d859695222`. The entry-case fix in `1189fec310` is included.

For each four-level fork checked by the donor, the 16 private
theorems cover one left/right path each. Each proof of a boolean
result yields the corresponding subtree's validity by
`Cache.valid_of_validB`. Use `Cache.valid_of_halves` at each
parent, bottom up. For a fork those two certificates give the
conjunction required by `Cache.valid`. For a leaf the children
return the leaf itself, so either certificate suffices. Four
iterations give the original `tabNok : tabN.valid`. The donor
leaves Check01–06 and Check17–25 in their existing per-table form.
The statement of `readRows` and the assembly of `known` and
`validRows` are unchanged as source text.

Register the modules in the existing Lake library. Probe
Alias29CachedCheck07 through Alias29CachedCheck16 individually
and Alias29CachedRows for the combined import. The individual
peaks and complete combined build are VM measurements. The
reported local peak from the donor does not price the Linux
gate or comparator replay.
