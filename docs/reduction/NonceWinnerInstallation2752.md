# Installing winners before the draw (R.13.4.3)

## Order of construction

Fix I,d,f,hb,Q and set g := offerInputs I f. Write

    s t := issuedSource (paidOrderedData d g hb Q) hb Q t.

Define winnerData I d f hb Q by changing only (d.row t).signing.accepted
to (s t).Wins D. Denote this new DirectData by e. Then

    issuedSource (paidOrderedData e g hb Q) hb Q t = s t
    (paidOrderedRows e g hb Q t).signing.accepted = (s t).Wins D.

Both equalities are definitional. In the first, the ordered table and
ordinary vector read only the seed from d.row. Pinning the menu, adding
scan reads and fixing the top pair, installing the cache and compiling
root cells do not read signing.accepted. The six projections used by
issuedSource are unchanged. Neither the selector nor the catalog enters
these projections. The second equality holds because the signing
updates replace only pair, selector and rows. Thus the construction has
no recursion through agreement. Fits can quantify over arbitrary
signing records without depending on which acceptance predicate will
be installed. The theorem below concerns the draw built from e. It
does not transport any earlier draw's agreement proofs.

## Conflict criterion and replay

For any s and D define ReachedReplay s D by

    ∀ w v m n y z, s.Reached D w m y → s.Reached D v n z →
      ∀ l : Receipt, l.At s v n (issuedKey v n z) z →
        evalWithAnswerFn w.h
          (visit w.sk m l.x.r l.x.a (v.place n z)) = Sum.inr ().

The target message m can differ from n. Use v's place and the word
and salt in its receipt. From a hypothetical conflict take the reached
output at v witnessing Wins and the earlier pick at w witnessing Before.
By receiptOf obtain l at v. Its picks theorem and ReachedReplay imply
notBlocked at w and that place. Applying Earlier to the earlier pick
gives exactly the contradictory Blocked witness. Hence ReachedReplay
implies PrefixMask s D (s.Wins D).

A sufficient premise ReachedShots s D is the following variant of
ShotTransfer. Under these same two Reached premises and receipt, for
every x and u with

    FirstTrial x v.sk n v.h s.pair l.x.a (v.place n z)
    FirstTrial u w.sk m w.h s.pair l.x.a (v.place n z),

every Shot x L yields some M with Shot u M. Use makeShot on the two
top equalities with l.At.picks, first with n and then with m.
Use normalizedShot in reverse at v with l.At.won, then ReachedShots,
then normalizedShot forward at w. This proves ReachedReplay without
identifying startup states or changing either oracle. When m = n the
existing Transfers hypothesis suffices directly by l.At.won. For the
other cases a proof of cross-message transfer is still required.

## Application

Given messages and ∀ t, (s t).ReachedReplay D, apply
issuedEvidence_of_prefixMask at e with the preceding two definitional
equalities. The conclusion is

    IssuedEvidence (paidOrderedRows e g hb Q) Q sites back inside.

The cross-message replay premise remains OPEN. This gives a sufficient
alternative to failure census assumptions for IssuedEvidence alone.
It makes no claim that the smaller acceptance predicate satisfies
separate conditions on fees, distributions or the rest of the reader.
