# A shared place predicate for reached messages (R.13.4.3)

Fix a source s and domain D. The source contains the menu, seed, hash,
raw table, salt and root pair. It does not contain the signing predicate
accepted. The following definitions therefore precede that choice.

* Wins p means there exist a trial w, message m and output y with
  s.Reached D w m y and w.place m y = p.
* Before p means there are w,m,y as above and i < 2^25 with
  IssueWire.wire.salt y = saltAt (tailEntry w.sk m) w.h i,
  picked w m s.pair i = some (w.place m y), Earlier w m s.pair i,
  and some k < i with picked w m s.pair k = some p.
* PrefixMask s D A means every winner is in A and every earlier
  pick is outside A. This specifies behavior only through each winning
  index. Later picks are unrestricted.

There exists a PrefixMask exactly when every p with Wins p satisfies
¬ Before p. Necessity follows by applying both halves of the predicate.
For sufficiency choose A := Wins. It is the least choice by the first
half of PrefixMask. Moreover Wins is contained in s.menu.active by
reach.kept and reach.fit.2.1.

For a fixed member the witnesses of Wins and Before can have different
messages. In an abstract scan with two places p and q, message one picks
p then wins at q, while message two wins immediately at p. Each message
separately admits a mask, and together they require both ¬ A p and A p.
This example concerns abstract scan data. It does not establish that
the two traces are realizable by a common installed source.

## Opening for a reached output

Given s.Reached D w m y, r.Match s.menu s.hash w B ω a b s.seed,
r.selector = none, r.pair = s.pair, and PrefixMask s D r.accepted,

    opening (config r.game) (starts r.salt) (r.digest s.menu s.hash) m
      = some (issuedKey w m y).

Use winnerOf reach.fit reach.out to obtain i, the salt equation, the
pick, and Earlier. Set c := (maskScan w m r.pair r.accepted).scan.
The winning index is below the panel capacity and Match.cells gives
the installed cells through i. The winner is accepted by Wins.
For k < i, any pick at k satisfies Before and hence is rejected.
For Scan.Missed use the owner stage of maskPlan. Its address equality
is equality of places, so rejection of the given pick proves rejection
of every place with that owner address. This is a statement about
maskPlan.failed, not a claim that the machine made a paid owner call
at k. The physical earlier failures are already recorded in Earlier.
Winner.lookup gives the opening pair. Trial.panelSalt and the panel
frame identify its two components with issuedKey, as in maskBank.

## Consequence for the paid catalog

For every installed member of the draw in NonceOfferIssuedEvidence2752,
require PrefixMask for its issuedSource and actual signing predicate.
This remains OPEN. At each signing step build Reached as in that note,
apply the opening result above and orderedCatalog.pack to obtain
IssuedEvidence. This alternate implication needs no catalog equality,
no classification of failures after the winner, and no requirement
that all active places be accepted. A minimal mask constructed from
Wins would still need a proof of disjointness across reached messages.
