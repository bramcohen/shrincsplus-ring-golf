# Joint estimates after the four audits

All four census rows 6.2.2.10–13 remain paper estimates. No new
Lean was submitted during the estimates. The cost forecast stays
at 273000 raw bytes centrally. There is no evidence for adding any
local rounding loss. No design change is indicated.

| Input | Evidence | Remaining integration |
|---|---|---|
| Extraction | JointTermSize, JointIntervals give two injections and an interval partition | instantiate the finite record sum and prove actual tape separation |
| Prefix | JointPrefix supplies the common exclusions, 11273 frame cases | bind role coordinates, ties, predecessor and exit budgets to the same record |
| Prices | JointDonorAudit, JointRateAudit, staging below | realize catalog, transport and caps at the actual flag and rate |
| Rows | JointWordLaw, JointWideRows, JointMixAudit | assemble the physical rows, prune dead edges, prove continuation and kernel evaluation |

The highest-risk check passed 61440 maximum-load comparisons, with
92 positive exact ties. This adds to the earlier 38406 comparisons.
The full reference grid covers all 19425 first-price coordinates.
Two shortcuts fail. A positive mixed price need not have an available
operation, and endpoint prices alone miss 19 coordinates for menus
chosen independently. Both have one-sided fixes in the cited notes.

## Triple payment and staging

Fix one near class and one supported catalog. For a triple order
the possibilities as in BandTriples. The first list has earliest
age 0 and near age 1, the second earliest 0 and near 0, the last
earliest 1 and near 1. All cost exactly

    X = R (R∸1) (R∸2) / 2048^3

at integer first rate R with monomial coefficient one and no small
tuple. Since 2048³ divides 2^224, the integral numerator is exact.
With earliest supported age a this gives at most one copy of X at
near 0 if a=0, and 2∸a copies at near 1. There is no endpoint-free
case. Thus upperRef true pays the entire sum in triple_payment.
Use triple_sub for early, per-set distinct arc tags for Represents,
and Family.destinations for every nonhead. For nontriples apply
JointRateAudit once per near class, before summing the first mixture.

Here is the interface to RankedFee.sweep. Start from Hyp with dummy
first donor one, then Hyp.discount at ordinary roots. Put Q=P on
first markers and guards and Q=(P−d)₊ elsewhere. Prune incoming
edges when the site is unsupported or d≥q. Both exclusions are
necessary for the physical records only. Put b=0 there and localBase
elsewhere. Apply payment_cut with this same live predicate. The cut
direct quote is zero outside offsets 10…19. For each live destination,
live_budget with the undeducted numerical transport gives

    b + Δ(A) + cutQuote + Δ(D) ≤ P−d ≤ Q.

On a suppressed destination the left side vanishes by prune_delta.
At a live first marker discard the two nonnegative terms cutQuote
and Δ(D), then use first_price with chronological rank and the
first-block early and late maxima. This gives the cap (R−rank)₊
also valid for suppressed sites. FirstLists.rank restricted to a
monomial enumerates its cardinality, with large ties sorted by
localRank and small ties by ByDate.order. Thus RankedFee.sweep
applies and gives the staged product. The only transport required
here is from ordinary roots A∪D, never the dummy first donor.

This is a conditional proof plan. The next useful check is that the
ordinary transfer and flags really supply live_budget on every role,
including the final guard. After that, the largest uncertainty is
the size and evaluation cost of the concrete ledger.
