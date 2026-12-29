# A uniform finite index for a probability tree

## Approach

Use the finite probability trees of [ReaderPreparation](ReaderPreparation2752.md)
and the induction in [RootEarlySample](../../src/RootEarlySample.lean).
Give every branch an independent index even when the query will skip it.
This yields the equal-weight population required by [ReaderPath](ReaderPath2752.md).

## Estimate

The number of copies is one at a leaf. At an n-way query it is n times
the product of the child counts. Every factor is finite and positive.
The index is a mathematical witness. The argument never enumerates it.

## Proof

For a pure output take a singleton. At a query take the product of the
uniform branch and a dependent tuple of independently uniform child
indices. Read just the entry of the selected branch. At a fixed branch,
split off its coordinate by an equivalence. The unused coordinates
average a constant, so the conditional mean is exactly the child mean.
The outer uniform mean agrees with the query law. Induction proves
equality for every nonnegative rational observable. Apply it to each
singleton indicator to recover the law of the entire output, including
a tape even when the ambient tape type is infinite.

## Lean

[ReaderReplica2752](../../src/ReaderReplica2752.lean) gives this
representation for any ProbComp. The structure of the copies needed
for a particular physical service remains a separate obligation.
