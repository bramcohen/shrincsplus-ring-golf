# Joint-product handoff for the four stage prices

Audit of [StageJointProduct2752](StageJointProduct2752.md) at
`aec708af4` against the stage consumers at
`b3a4551ff4f645728c7d498c24fd7bba2b659f4f`.
The finite-product averaging argument is sound.
The installed exchange decoder and the physical prefix comparisons
are separate open inputs.

For a finite physical sample space X, write E for one entry
fiber, S for physical success, C for its charged blocks,
and R for the fixed block rate. The two moments to pass
to the stage consumer are

    E_X[1_(E ∧ S) R^C]  ≤ A * Pr_X(E)
    E_X[1_(E ∧ ¬S) R^C] ≤ F * Pr_X(E).

For stage 0 the constants are
`A = zWidth w * ownerCoeffA0Q` and
`F = zWidth w * ownerCoeffF0Q`, interpreted over the reals.
For stages 1–3 use `stageA s` and `stageF s`.
Multiplying the two inequalities by the nonnegative pass
and failure continuations and adding gives the exact stage
price. The left-side equality follows pointwise by cases on
E and S. For HT2 retain the later enlargement of the mass
to the physical selector event, using `hsub` and
nonnegativity of the full price. No auxiliary coordinate
need be present in any subsequent stage transcript.

To obtain the success inequality on one cylinder, let U
be the product of auxiliary coordinates, including the
intermediate degrees and spares. The physical charge and
success are evaluated on the first projection of X × U.
The good and exceptional success portions are disjoint on
this product. The good portion is bounded by the ordinary
price using the correct uniform tape marginal. The
exceptional portion is bounded by the hard price times its
joint mass. Summing those two pieces and averaging out U
gives the physical success moment. Summing across disjoint
entry cylinders uses the same coefficient in every cylinder.
In particular applying the numerical owner price before
summing permits its acceptance test to use the carry of each
cylinder. Any widths combined by the parent theorem are
still priced separately as in the original statement.

The failure input also needs a weighted bound. If the
producer has the existing `hfail` mass bound, retain the
pointwise hard cap for that branch and multiply by it before
averaging. The success surcharge pays exceptional successes
only, and the failure cap pays unsuccessful outcomes with
their own continuation. For stages 0 and 1 these failure
caps use `stageFailQ`. For stages 2 and 3 they use
`stageBadQ + stageVetoQ`. An old-budget miss is only a
success defect and is not evidence of physical failure.

The owner loss allowance can use `expanded_loss` and the
checked repeat allowance on the same product. The width-16
maximal repeat count of 173,341,810 is less than 2^28,
and in particular less than 2^40, so the additional term
173,341,810 / 2^119 is less than 2^−79.
Thus the shortage upper bound 39 / 2^36 and the repeat
bound fit their existing owner loss allocation. This
arithmetic is conditional on identifying the physical
repeat event with the checked pair family. The full
failure law still needs the new-limit comparison and its
additional exceptional term.

The relevant installed observation is
[OwnerStageUnusedSlots2752](OwnerStageUnusedSlots2752.md)
at `6dbb9d3b5`: on a successful run, the two unvisited
ordinals at a quarter tip can be initialized to equal
values. The product split charges the resulting
`Goodn` failure as joint exceptional mass. It never
deduces `Goodn` for every auxiliary completion from
physical observed-prefix goodness. The separate
deterministic completion argument in that note is an
option when the physical domain contains enough
unread coordinates.

[RoomLiveCompletion2752](RoomLiveCompletion2752.md)
uses a different sampler for the reader. Its injection
and completion are not needed in the owner stage
consumer. Both use finite permutations, but their
sample spaces and required preservation laws differ.

Census 7.8.5.5.1–4. No Lean or certified value change.
