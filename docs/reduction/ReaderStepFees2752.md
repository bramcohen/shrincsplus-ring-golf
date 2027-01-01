# Live fee sums for the 2,752 reader

This expands [ReaderPath2752 §3](ReaderPath2752.md) at the three
expectation comparisons in (3). The account in
[ReaderAccounts](../../src/Uniform2752ReaderAccounts.lean) counts hits
at suffix positions. Two hits in the same part contribute two, even
if the event used to bound the installed run is existential.

## Step comparison

Let W be the finite sample space, with live subset U. For one of the
three parts and each step i write Eᵢ for the live samples where the
test hits in that part. Let rᵢ be the corresponding live fee, zero
off U. The low and high rates are the two bid fees. For the middle
part use γ on middle bids and zero elsewhere. The inflated γ′ occurs
later in the budget.

Partition W separately at each i. In each group G it suffices to
exhibit a price p with

    |Eᵢ ∩ G| ≤ |G| p,     p ≤ rᵢ(w) for all w in G.

A bijection from a finite space V onto G reduces the first inequality
to covering the preimage of Eᵢ by at most |V| p points. This works
also for empty groups. Sum over G and then i, and commute the two
finite sums. The result bounds the total count by the total fee.
There is no condition on correlations between successive hits.
The specific frozen data and conditional estimates still have to be
supplied for each of the three parts as described in ReaderPath2752.

## Applying the comparison

For the common walk take W to be the subtype of usable exteriors
and U to be all of W. The account on an unusable exterior is blank.
For each component f with f(blank) = 0 we have

    ∑ₒ ∑ᵣ ∑ₛ f(account(o)) = |R| |S| ∑_{o usable} f(account(o)).

This follows by splitting off the zero terms and summing constants
over R and S. Multiplication by the nonnegative cardinality product
preserves all three comparisons. If the account varies with either
half, apply the step comparison directly to the whole product instead.

## Finite check

[The exact check](scripts/reader_step_fees_2752.py) varies the alphabet,
walk length, number of copies and usability over 96 examples. Each
step hides one coordinate and fixes the others. The final coordinate
has one excluded value on usable samples. The all-zero walk hits at
every step. These examples exercise both repeated charges and the
change in conditional denominator, with equality at each group.
