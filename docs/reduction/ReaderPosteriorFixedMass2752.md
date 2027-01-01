# Posterior mass for a fixed spliced tag and observation

Use the exact posterior kernel on the signing input at 819187013.
Fix a raw table, a target tag table, a dummy secret key, a salt-word
table, a fiber table, and an option observation. Suppose the target
table is usable. Let dec be the decoder at the raw and target table,
and let u be the reciprocal of the product of the four auxiliary
cardinalities in posteriorProductWt.

Sum over the seed tables S and the pairs (dummy, h) of dummy
message words and original ordinary tables. For each tuple retain

    posteriorKernel raw h (S, salt, sk, dummy, some fib)

exactly when both

    spliceMsg (phiShift D book S h) dummy = target
    (fun rm => dec (msgWords present h rm)) = obs.

Then the entire rational sum equals

    card PosteriorSeed * (u * (sfWeight dec fib *
      ∏ rm, card {w | dec w = obs rm})).

For a single seed S, reindex the pair by
`Equiv.prodCongr (Equiv.refl _) (phiShiftEquiv D book S)`.
At the new ordinary table g the first test is `spliceMsg g dummy =
target`. The message words are preserved by `msgWords_phiShift`.
For a summand with true tests, the decision tuple at g equals the
one at target by `paidDecisions_spliceMsg`. Its scan input equals
the one at target by `posteriorScan_spliceMsg`. Thus the live
branch of `posteriorProductWt` is selected and its decoder is dec.
Unfolding this branch at `some fib` gives u times posteriorWt on
the actual words. The equality of summands uses the identical
constant u for every seed and table.

Now `spliceMsg_sum_words` collapses the sum over pairs to the sum
over actual message tables with the observation test. Pull out u
and apply `posteriorWt_observation_mass`. The resulting sum is
independent of S, so multiplying by the seed cardinality finishes.
The proof includes zero-mass observations, since it never divides
by an observed fiber size.

The tag, start and observation count uses this identity after
fixing the raw and coin tickets and the tag's dummy secret key and
fiber. Sum the salt-word fiber over the required starts and divide
by the number of ordinary tables. This stage does not require a
statement about the installed physical panel.
