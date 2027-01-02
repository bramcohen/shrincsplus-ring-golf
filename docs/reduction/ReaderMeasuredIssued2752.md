# Common discarded mass for measured and issued reader populations (RL-12)

The measured and issued heads c4d804516f and 4bd0292a0b are already
the two parents of merge 933f9ac3a. On bundle e 33f042b0a,
ReaderPopulation2752 is byte-identical to that merge: its existing
gridBounds_of_place_pop is the conditional constructor. The
current paid consumer has its own installed grid, with
WalkGates.installedGridData and the concrete winner evidence.
Another copy of the merge cannot provide the remaining hypotheses.

## The common count

For a leaf/tag family T representing a probability law mu, fix the
key predicate bad(k) := ¬ usable (F k). The expectation of its
indicator under mu equals the finite sum over T's leaves. Each
leaf contributes its weight exactly when its key is bad. Thus
castQ (lostMass F T) is Pr[bad | mu]. This is the event identity
currently proved locally inside lost_small, without its Laws
premise. Extract it as a reusable theorem.

If two families represent the same mu, their rational lostMass
values agree for the same F. Both values are nonnegative, so use
the order reflection of ENNReal.ofReal on nonnegative reals and
of the rational cast in each direction.

For a measured Factory on D = domain a Q, choose its selector and
assume its normalized calls equal paidBase (bank a Q) input.
Factory.popgate_count gives representation of avgKeys nu
(Experiment.original D) and the discarded count on its
Book.space.Rows n. The paid family of ConcretePopulationSpec has
representation of the same law from tagInputs2752.rep_tags.
ReaderMeasureMask2752.failure and ConcretePopulationSpec.F reduce
to the same productFail after rewriting the normalized calls.
The book-cover proofs are proof-irrelevant. Apply the event
identity to identify the two lostMass values.

Write M and I for the measured and issued carriers. Their
discarded cardinalities satisfy

    countBad(M) * card(I) = countBad(I) * card(M).

Substitute the count from each side (Factory.popgate_count and
ConcretePopulationSpec.count), replace the lostMass values by
their common value, and commute multiplication. This relates the
two normalized counts without asserting a row bijection or
equal cardinalities.

## Remaining installed premises

The measured population law supplies the column, exterior-mask
and free-word/tape identities on the Factory's carrier. Using
those identities for the installed population requires transport
on the exact cells and the (omega,a,s) fibre of the installed
experiment, not merely agreement of discarded proportions.
There is no identification of arbitrary Factory.norm with the
paid calls here. The explicit policy equality is needed.

Likewise the issued evidence contains fixed step and readout
agreements, while the path builder still needs the R.13.6.2
deep/middle/upper hit fibres, R.13.3 suffix fee and hit bounds,
R.13.5.1 release-machine witness, and R.13.7 target-event cover
and tape counts. For example, the measured count and issued
evidence do not mention the free fee argument of
gridBounds_of_place_pop. On any nonempty finite grid keep those
data fixed and take a constant fee larger than the finite source
bound. The mean fee bound then fails. A construction of the paid
fee and its local bounds is a separate proof.
