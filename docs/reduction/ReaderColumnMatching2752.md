# Column alignment from an exact joint law

Let (M) be the measured row carrier and (I) the installed carrier,
both finite and nonempty. The cardinalities of these carriers need
not agree. For each column (j) use labels (m_j:M\to K) and
(i_j:I\to K) of the data that must agree. In the physical
application the label can contain the complete ordinary and raw
table data, signing coins, tape and usability. A test depending on
only one projection gives no equality for this joint label.

Suppose every rational test of the column label has the same
uniform expectation on the two carriers. Test with the indicator
of one label (k). Writing (M_{j,k}) and (I_{j,k}) for its
two fibres gives
[
 |M_{j,k}|\,|I|=|I_{j,k}|\,|M|.
]
Use (M\times I) as the uniformly replicated measured carrier,
reading only its first component, and (I\times M) for the
installed carrier. At any column and label, the two fibres are
(M_{j,k}\times I) and (I_{j,k}\times M). Their cardinalities
agree by the displayed identity, including when both are zero.
Take a finite bijection between these fibres. To obtain the column
bijection, send a measured pair to its label and its point in
that fibre, apply that fibre's bijection, and forget the now
redundant label. The inverse makes the same three steps backwards.
By construction the column bijection preserves every component
actually included in the label. To require a common exterior map,
include the same fixed exterior projections in the labels at
each column.

The extra carrier factor is only replication: a test that ignores
it has the same uniform mean as on the original carrier. Thus
replication permits a bijection without altering the original
row means. This establishes a precise sufficient hypothesis for a
replicated column comparison. It does not establish equality of the
required physical labels. In particular the equality already proved
for the original raw/table/private-coin/posterior tuple cannot be
applied to an installed gate or tape label until that label is
shown to descend from the compared tuple or has its own joint law.
