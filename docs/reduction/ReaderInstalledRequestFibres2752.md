# Request fibres on the installed draw (R.13.6.2.u9)

The finite argument is in `ReaderRequestPartitions2752`. The installed reader application
is separate work on the integration branch.

## Approach

For each step, group usable rows by equality of their pre-comparison
requests. The key is the predicate of possible requests, so no choice
of a winning witness enters the partition. The key can include an extra
observation, chosen separately in each family, to allow refinement.

## Estimate

Measured by inspection of ReaderInstalledTransfers2752, the transfer
interface asks for three partitions. The exact upper bound on nonempty
parts per family per step is the number of usable rows, since each part
is indexed by an attained key. This bound is independent of the size
of the function space of possible request predicates.

## Worked argument

Use the image of the key on the finite set of usable rows. Map each
attained key to its equality fibre. This is injective on the image,
since a row attaining either key in an equal pair of fibres also
attains the other. The finite sum over fibres thus counts each row
exactly once. The same calculation allows an empty usable set.

For the combined deep and quarter test, keep both request predicates.
Each records the fresh ask, its history, the decoded cell or ring,
the selected location and the submitted operand. A hit provides one
of those requests. Evaluation of the equal predicates at its arguments
supplies the same request throughout the fibre. The operand is compared
to the stored label only in the conditional count. The middle predicate
uses the filtered source and operand. The upper predicate uses the fresh
chain cell, unavailability and live operand. Neither predicate contains
the final live-label comparison. A fibre without hits needs no count.

Apply the installed transfer theorem to these partitions. The remaining
gaps are label bounds and histograms on the displayed fibres and the
physical desk and copy matches for payment. Equality of observations
inside a fibre gives no independence statement about a changed label.
A proof by resampling would still need to show that it stays in the
fibre or count the changed fibres directly.
