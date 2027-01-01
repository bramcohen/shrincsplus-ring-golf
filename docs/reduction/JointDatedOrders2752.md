# Dated orders versus one block order (extraction)

Fix finite sets E i of extra labels for the four dates. Let
X = Σ i, E i, m = card X. An ordering e : Fin m ≃ X induces
a date string d j = (e j).1. For fixed d the fibre of e is
equivalent to the product of equivalences

    ∀ i, {j // d j = i} ≃ E i.

To assemble, split the domain by d and use the equivalence
at each date. To recover, restrict e to each date fibre and
read its label. The inverse checks use the equality of the
date components before transporting the dependent labels.
Alternatively use the projection X → Fin 4 and both of its
fibre equivalences, as in JointHistogram.

Hence a string with the required counts has precisely
∏ i (card E i)! preimages. All other strings have none.
For any rational function F of date strings,

    (∑ e, F (date e)) / m! =
      (∑ d, if correct d then F d else 0) *
        (∏ i (card E i)!) / m!.

For a function on full orders rather than just dates retain
the inner sum over fibre equivalences. This latter identity
does not require invariance under relabeling. It is the one
to use before eliminating physical labels. The normalized
ordered allocation has a factor 1/m! after converting dated
orders to all strings, since each fixed tuple of per-day
orders admits m!/∏ i (card E i)! interleavings, each uniquely
read in stable tie order. The compulsory label is outside X.
