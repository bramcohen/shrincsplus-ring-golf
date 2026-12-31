# Replay of the conditioned record sum (6.2.2.10–12)

At one fixed tag index the records by Σ b, Ω b with b the outer
choices shared by a replay model. The inner record may contain
normalized plan and label keys. Include an unused outer case if
a total encoding needs it, and give it zero charge. By recordImage
and sum_sigma the roster sum of startMean equals the sum over b
of the sums over x : Ω b of startMean of the grouped draw.

For a fixed b write these means as A x. Suppose they vanish
outside the replay set W. For records in W require

    A x ≤ common * (∏ t ∈ I, κ t (terms x t)) *
                     ∏ y ∈ present x, p x y.

The positive coefficient and order prices in recordMean are
grouped in this inequality. Sum it, factor out the nonnegative
common, and apply Histories.paid to the resulting mass. This
gives common * cap with the existing Geometry, root hypothesis,
local transition prices and total budget. No normalization
factor belongs here since recordMean has already canceled it.

Thus any bound on the sum of these costs over b controls the
forced roster sum for this tag. Sum over exactly the tags with
accepts = 1 to obtain the pinnedTotal inequality of PinnedTests.
The summed cost still needs the supplied outer bound. This
argument changes neither its guard factor nor the row prices.
