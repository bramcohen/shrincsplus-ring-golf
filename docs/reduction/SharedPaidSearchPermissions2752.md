# Message exclusion for the deterministic HT search list

The message exclusion property of the deterministic search is independent of
the tree number. The first word of every packet in `Traverse.queries` has
low byte zero.

For either branch of `LowerFrames.header`, every variable field is shifted
left by at least 16. The lower 16 bits are consequently the constant
`4096 * layer + 256 * kind`, with kind 1 for a tip header and 2 for a pair
header. This argument holds for any frame index, even without a physical
realization. A tip adds shifted fields at bits 33, 40, 41, and 42, so its
first word inherits the low byte of the frame header. Its possible second
request truncates the header to the low 40 bits, then adds 2048. Both
operations preserve the low byte. A matched pair uses the frame header
itself. All other configurations contribute an empty query list. Reading
word zero from the encoded packet preserves these computed values.

Induct on the length of the deterministic search `trail`, splitting list
membership across the first configuration and the remaining trail. Every
query in that trail therefore has low byte zero, while a message request
has first word 3. This proves exclusion for every deterministic tree-search
trace with no count, distance, shape, or address hypothesis.

At the physical search boundary the exact trace returned by
`search_det_frame` is the deterministic trail. The ordinary jump to the
offer interface contributes no new requests, and a callback adds at most
its one non-message packet. Retaining these facts during the actual
offer-loop concatenation will give the exclusion for the search part of
the HT body. The independent builder permission covers the earlier part.
