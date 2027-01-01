# Bounded mask cuts for the paid draw (R.13.4.2 and R.13.4.3)

Use the notation of NonceOfferIssuedEvidence2752. For a trial w,
root pair pair, message m and failures f, define BoundedFailures by

    ∀ i < 2^25, ∀ p stage,
      pick (mark pair) (answer (tailEntry w.sk m) w.h i) = some p →
      evalWithAnswerFn w.h
        (visit w.sk m (saltAt (tailEntry w.sk m) w.h i)
          (answer (tailEntry w.sk m) w.h i) p) = Sum.inl stage →
      cutAt f p stage.

The last predicate is precisely stage membership in the four failure
sets. This condition concerns only the finite salt scan.

## From a physical failure to an evaluated visit

For x : Paid, bank : TopBank x.old and bad : FailedAt x row t,

    evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) =
      Sum.inl (failedStage row).

Use physicalLaunchGoal x bank and the reached component of launchVisit
to rewrite the startup via x.started.result after compose and
Stages.compose_eval. The remaining equality is the final conjunct of
bad. This is the evaluation step of paidSplit applied to the supplied
failure. Running paidSplit a second time would introduce a new failure
witness with no immediate equality of rows.

BoundedFailures w pair m f therefore implies DispatchCuts w m pair y f
for every output y. For the supplied paid witness x, use x.i, x.p,
failedStage row. The live scan bounds x.i, selectPhys_some applied
to x.selected proves the pick, and the preceding argument proves the
visit equation. Rewrite the key, hash, message and pair by the four
equalities in DispatchCuts.

## Application

For each usable z and its member t require

    r.accepted = BankHistory.acceptedAt mask
    ∀ p, s.menu.active p → r.accepted p
    ∀ m y, s.Reached D w m y → BoundedFailures w r.pair m mask.

Call this conjunction quantified over z and ok OfferFailureAtDraw.
Given a reached output, reach.fit identifies w.kept with s.menu.active.
Thus reach.kept and the second condition put w.place m y in r.accepted.
Rewrite by the first condition. Membership in the filtered keep set
negates the disjunction of the four exclusions' complements, giving
each exclusion individually. The third condition supplies the cuts
by the previous paragraph. This proves OfferMaskAtDraw, hence
issuedEvidence_of_offer applies. All three input conditions remain
open. There is no premise about the contents of a routed catalog.
