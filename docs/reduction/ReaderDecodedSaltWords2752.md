# Use the decoded full salt words at measured genuine salt sites

The installed signing row carries the entire early salt-word
function, not just its low-bit starts. At fixed raw ticket and
original ordinary table, the actual early decoder makes this
function independent of the seed and uniform, by its seed/salt
slot decomposition. This gives a physical construction using the
full salt words themselves.

At the injected genuine salt sites replace the old word function
by a fresh full word function and return the old word function as
the second component. This is a swap of two equal word-array
coordinates and is an involution. It preserves the uniform product
mean and leaves the coefficient fibre unchanged, since the two
site sets are disjoint. Apply this replacement after finite chain
placement and quarter placement at the independently drawn early
seed. At fixed seed, average over the independent salt words as
part of the physical table test. The chain-and-quarter marginal
allows the chain and quarter maps to be removed from this mean.
The full-word swap then recovers the ordinary installed source
law. This calculation uses all 256 fresh bits at each salt site;
restoring only the start would preserve the old high bits and
need not produce the decoded full word at that same leaf.

For the measured service, the ordinary completion can explicitly
perform this replacement on the actual salt coordinates before
coefficient installation. At each salt query it returns the
decoded word. Coefficient installation leaves that query unchanged
and the book's genuine field copies it into the measured physical
table. Therefore the resulting starts at those sites agree with the
actual installed row's early starts. The construction requires the
salt queries of each column to belong to the measured finite domain.
It leaves the non-salt genuine completion as a separate input.
