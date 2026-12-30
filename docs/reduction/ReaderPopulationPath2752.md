# Population averages in the 2,752 path estimate

## Approach

Use [ReaderPath2752 §§3–5](ReaderPath2752.md) with two different
orders of summation. In the seed estimate, each usable exterior fixes a
single service walk while the two secret halves vary. In the residual
estimate, the finite population includes the exterior as well. In
particular the linked-output argument averages over suffix tape entries
and the inactive-issue argument can average over omitted replies.

## Size check

Let H = 2^128, f = 1/H and W = |Ω| H². For a single fixed exterior,
the proposed link allowance on the pair grid is H² · 6 N f² = 6 N.
A link event determined by that exterior can occur on all H² pairs.
For instance, take N = 1 and H² exteriors with one distinguished
exterior carrying a link on every pair. The fixed-exterior estimate
fails there, but the total link count H² is within the population
allowance 6 H². This finite example illustrates the quantifiers.

## Proof

Use the usable-copy split and the coupled walk payment just as in
[ReaderPath2752](../../src/ReaderPath2752.lean). Write Σ for a sum over
the entire grid Ω × Fin H × Fin H. The three residual inputs are

    Σ 1[I] ≤ W / 2^1500 + 119808 f Σ K,
    119808 Σ K ≤ Σ D⋆ + 119808 Σ M + 3115008 · 2^40 ε W,
    Σ 1[L] ≤ W · 6 N f².

These are exactly the inputs of
[residual_sum](../../src/Uniform2752PlayerResidual.lean) on the product.
The first two inequalities and the link bound together give

    Σ 1[R] ≤ f Σ D⋆ + 119808 f Σ M
             + W (2^−1500 + 3115008 · 2^40 f ε) + W · 6 N f².

The usable sum extends by nonnegativity. The seed term H times the
sum of exterior opportunity counts is paid by summing f times the
same count over the H² secret pairs. The middle term including the
residual increment is bounded by (1 + 119808 f) γ Σ Z ≤ γ′ Σ Z.
The other two input estimates and the pointwise budget now give
the same final bound as in ReaderPath2752. The unusable count remains
explicit. An application must choose ε consistently with the estimate
used for the second residual input.

## Counting projected places

Take K to be the number of places whose projected destination has a
witness. On usability, assign each one either to a middle hit slot or
to a pair of a sign marker and a position among 26. Both assignments
together are injective. An injection of the markers times 3,115,008
padding positions into the star slots therefore gives

    119808 K ≤ 119808 · #middle + 119808 · 26 · #markers
             ≤ 119808 · #middle + #star.

On unusable samples the cap of 26 · 2^40 on K suffices. Summing these
pointwise comparisons gives the second residual input with ε equal
to the unusable fraction.

For the first input, cover the inactive issue by the common exception
and one hit event per place. At each place sum the conditional hit
bound on its own projection classes. The witness indicator is constant
on those classes by construction. Sum again over places and charge
the exception once. No common refinement of the projections is needed.

[Exact checks](scripts/reader_population_path_2752.py) cover the
quantifier example at N = 1 and N = 2^127, the padding identity,
and a small grid with two different projections and a shared exception.

## Link groups

In a group of size G with N suffix positions, let Fᵢ be the specified
intermediate-word exceptions. For each ordered pair of times i < j let
Dᵢⱼ cover the unordered double, and Tᵢⱼₖ cover one of the three
unordered triple cases in ReaderPath §4. The interval estimates needed
on the group are

    |Fᵢ| ≤ G f²,    |Dᵢⱼ| ≤ G f² · 4m,
    |Tᵢⱼₖ| ≤ G f² · (5f + 6f²).

Write C for the number of ordered pairs with i < j. Reversing or
keeping each pair gives an injection from two copies into all N²
pairs. Summing the event bounds gives at most

    G (N f² + C f² (4m + 3(5f + 6f²)))
      ≤ G (N f² + 10 N² f³) ≤ G · 6 N f².

The last steps use 4m + 3(5f + 6f²) ≤ 20f and N f ≤ 1/2.
This calculation uses only a cover. The component events can overlap.

## A first read in an interval

For a uniform tape t and an independent word a, exchange position i
with a. This is an involution even when the original word already
equals a. Consequently a bound on the number of a giving a hit
after the exchange yields a sum bound over t itself.

The sufficient condition at time i is a gate gᵢ(t) and a set of at
most 2^256 r target words when the gate holds. If the modified tape
gives a hit at i, the original tape must have gᵢ(t) and a must be
a target. Summing over a bounds the contribution by r times the
indicator of gᵢ. Now sum over the possible times. The gate represents
the first read of a specified address in the relevant interval, so
at most one gate holds. If every gate implies an earlier event E,
the whole contribution is at most r times the count of E.

A singleton target costs f². Applying the argument twice gives the
factor f² times the terminal rate in either chronological order. In
the application the reader still has to supply the first-read gates,
the relevant terminal target sets, and the cover by the listed stage
orders. The lemmas allow the later address to depend on earlier words.
