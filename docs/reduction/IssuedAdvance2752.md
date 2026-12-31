# One reached sign on the priced service

This audits NoncePanelPrior2752 at 82f9d3cd9 and specifies the
dependencies of sections 8.4–8.5 and 9.4.4 of the census. It
uses ReaderLookupSupport2752 at 36b31c4b1, ReaderMaskPlan2752,
and the installed writer at 0254befc1. The older selected
writer is a separate conditional lemma.

## One physical witness

Fix the successful output z of the active sign, its halt T,
and the buffer proof at T. Use the successful scan to supply
the top pair and keep this sign's initial bank and message.
Use the pointwise version of PaymentsB at T throughout.
For a paying step x, R9aPaymentSplit2752.paidSplit at 608184ede
already gives the disjunction of a failed visit and a returned
offer from Paid and TopBank. To **strengthen** the witnesses
perform the following transformations inside that proof.

* In physicalLaunchGoal and launchSplit retain the prefix and
  the actual stages before forming the cut. At a zero keep the
  physical completed visit in addition to FailedAt. Its fields
  include Arrived, Back, the zero register, TopBank and the
  stage equation. The visit equation follows by launchVisit,
  compose_eval and started.result as in paidSplit. Given the
  failure classification for this completed visit, substituting
  an equal failed address proves mask exclusion. Keep Arrived u h T at PaymentsB. Use Past.retry
  there and Past.skip on the resulting later skips.
* At a ring cut use firstSeeksForward on that projection.
  Keep its front a,c as parameters of the success predicate.
  At the introduction of LinkedSelection retain AtPair x a c
  from the very chosen offer and its log. A retry maps the
  link by k.move with those endpoints fixed. Induction over
  the linked budget therefore preserves this strengthened
  success predicate through orderBudget.finish. PaidOrder x is an additional
  success conjunct in that proof. The retry branch stays
  unchanged. The shared AtPair argument can omit PaidOrder.
* The residual comparison at f.pre and headPrior now use
  those original stages and that front. Pair the resulting
  head and searches with the Held proof from this AtPair and
  the saved log. Carry the conjunction through the success
  injections of paidOrdered and loggedPaidCallback and through
  the equalities of loggedPaidHit. Rewriting a tuple transports
  all its projections along the same equality. In particular
  extracting another head from the weaker ReturnedOffer would
  lose the common witness.

These are conditional on the linked budget, physical comparison
on completed failures and headPrior as in the cited suppliers.
No separate induction over an arbitrary owner transition system
is used at this consumer.

## Agreement

In the notation of NoncePanelPrior2752 issue_advance assume
Match, selector none, Agree n, Active n, IsSign at n and its
displayed supply. Expose the sign node and specialize Active
there. It gives z, out and kept. Apply supply at these very
arguments to get op and packed. The proof of Match.selected
in ReaderInstalledEvidence2752 from trialNext through the
change to reply uses no selector equality. Use precisely this
part, including sign_step in the reverse direction and
composition with out.symm. With selector none the goal becomes

    (opening ... m).bind (fun key =>
      (r.rows key).bind (fun row => row.pack key)) = some z.

Rewrite by op. Reduction of the outer bind leaves packed,
proving Agree (n+1). Keep d explicit in r.digest d h. This
also explains why the priced panel must be formed before
the trial. An absent opening gives none regardless of a
successful row under another key. Switching to some f could
return that row on the very same message.

To instantiate op use Past.winner after the failure exclusions
above. At the winner kept implies acceptance by the mask inclusion.
Use from_offer at T for salt and the message frame equality at
this salt for the digest. These determine the two components
of issuedKey w m z. Use the actual active guard and the preserved
search and log bundle for the catalog comparison. Given Matches
and the record comparisons, project at this key, rewrite supply
by the catalog equation and use assemble_hit on that bundle.
Apply routed and Visit.result at the same terminal buffer.
This gives packed for z itself. When two such calls use the
same catalog and key, both packs are the value of the same
partial function. Transitivity and injectivity of some give
equality of their outputs. This last argument supplies no
equality of keys for arbitrary trials.

Only reached outputs use this implication. Coverage, construction
of the common catalog, classification of failures and the first
inactive charge remain separate obligations.

## Panel adaptation

The written Match.panel in ReaderInstalledPanel2752 uses the
original digest testing active. Its construction also works
for the revised definition. Replace the test in digest by
accepted, and use that same digest in issue and in PanelData.H.
Keep the guard in the routed row table. The room proof and
the calculation of line from Match.start do not inspect H.
For sign rewrite grid.service, gridServiceP, the live header
and row.layer. After unfolding reply and rewriting selector
to none, both sides unfold issue with identical opening, rows
and shell. Reflexivity closes this field. This requires Match
for the new service itself. No equality between the original
and revised digest functions is claimed.
