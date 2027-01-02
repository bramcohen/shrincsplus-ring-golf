# Local acceptance tests on the shared Reader draw

This implements the sufficient direction of the issued-evidence
criterion in ReaderDecoderPlaces2752 (PR #678). Use the new
sharedData of ReaderSharedCatalog2752, including its accepted
predicate. All trial and Match objects are for that data.

## The local opening theorem

For source s, trial w, message m, output y and A : P → Prop define
s.PrefixTests w m y A as the existence of i satisfying these clauses.

1. i < 2^25 and wire.salt y = saltAt (tailEntry w.sk m) w.h i.
2. picked w m s.pair i = some (w.place m y) and Earlier w m s.pair i.
3. A (w.place m y).
4. For every k < i and p, picked w m s.pair k = some p implies ¬ A p.

The first two clauses are supplied by winnerOf on an actual Reached
trial. The last two are the local comparisons with the installed
acceptance predicate. By keeping i existential, the interface does
not identify any independently chosen witnesses.

With the Match, selector and pair hypotheses of Reached.prefixOpening,
these tests at A = r.accepted imply

    opening (config r.game) (starts r.salt) (r.digest s.menu s.hash) m =
      some (issuedKey w m y).

Use the existing proof of Reached.prefixOpening from the point where
it has extracted i, salt and pick. Match.cells supplies the words
prior to and at i. For each earlier pick, rewrite the pair and use
clause 4 for held = false. The local mask's owner failure only
requires the same place, so this produces the failure for
Winner.lookup. At the winner use clauses 2 and 3. The key equality
uses the same panelSalt and frame equations as prefixOpening.

The original prefixOpening follows by winnerOf and PrefixMask:
the winner is in Wins by the Reached witness, and each earlier pick
is in Before via the same witness and i. Thus this refactor preserves
the old entry point.

## The shared draw interface

Use rs := directRows (sharedData input d f hb Q tag A) hb.
Define SharedTestsAtDraw by the same binders as OfferMaskAtDraw,
substituting these rs and asking for s.PrefixTests w m y r.accepted
at each supplied reached output. This is scoped to usable triples
and the in-range agreeing active sign events that IssuedEvidence
uses.

Under those local tests, SharedKeyBytes, and the usual message sites
hypothesis, prove IssuedEvidence rs Q sites back inside. The proof
takes scan, runMatch, fit and reach from rs, as in
issuedEvidence_of_prefixMask. Apply the local opening theorem to
that Match and use shared_pack_at for the pack result. No evidence
from the old draw is reused as a reached result of the new draw.

The conditional interface leaves the two actual acceptance
comparisons open. It requires no global inclusion between acceptedAt,
Wins and active.
