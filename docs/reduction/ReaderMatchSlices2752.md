# Indexing the exchange by groups at 2,752

## Approach

Keep the original replica index inside the local completion space.
Conditioning on this index could fix the very free words needed by
[the exchange](ReaderSharedTape2752.md). Group the completions at
a fixed key by any finite label that still allows the necessary words
to vary. Include idle groups. For a live group use a prepared trial
indexed by its placement and free words.

## Estimate

The intended identities are exact. A group of size $n$ in a population
of size $N$ contributes $n/N$ times its local mean. Group sizes need
not agree. A second index set can be included to make two populations
of arbitrary positive sizes comparable, at no probability cost.

## Proof

The pre-exchange sample is independent of the tape. Give each idle
completion its own placement with no free cells. The unique assignment
on the empty set recovers the completion, and the readout ignores the
table and tape. For the other groups retain their given exchange
plans. A placement of the combined plan consists of a group and a
placement within the group. Its free cells, schedule, background and
readout are inherited. The indexing sends a completion to its group,
its placement and its free assignment. This is a bijection by the
local indexing on each group. Therefore the joint exchange applies
without introducing a uniform choice of group.

For a group whose original population $W$ and prepared trials $V$
have different sizes, let $x$ and $z$ be their joint readouts.
Include in the readout every coordinate that must agree across the
reindexing, in particular the installed sample and any required
source information. Assume equality of the two readout laws.
On $W × V$ the functions $x(w)$ and $z(v)$ then have equal counts
at every value. Match these fibres by a permutation. Repeat the
trial exchange once for each $w$, then pull it back by this permutation.
Its initial sample is the projection of $x(w)$ and its final sample
is the trial observation at the matched index. The permutation is
chosen before the tape. This preserves all specified readout equalities.

When different groups require different extra populations, use one
product containing a copy for each group and read only the selected
coordinate, as in [the product construction](ReaderProductDraw2752.md).
Equality of the joint laws on the live groups remains an input. Equality
of just the installed marginal cannot ensure agreement on the source
record or its fresh choices.
