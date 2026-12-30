# The recorded prefix suffices for the installed opening

Work in Alias29.U2752.SignerLog.CapIssue.Recorded. Fix sk, m, h and
tag, put z = tailEntry sk m, and let K : Place → Bool denote the
retention rule. For a ticket u abbreviate its raw pick by P u =
pick tag (answer z h u). The cell to install at the ticket is

```lean
(P u).bind fun q => if K q then some (answer z h u).toFin else none
```

Assume Trace z h tag (visit sk m) i j fs and a selection of p at i.
Require K p = true. For earlier tickets the local hypothesis is

```lean
∀ u < i, ∀ q, P u = some q → K q = true →
  evalWithAnswerFn h (visit sk m (saltAt z h u) (answer z h u) q) = Sum.inr ()
```

Only raw picks at actual earlier tickets are quantified here. This
must include filtered picks, not just callbacks actually made. In the
abstract case of an upper failure at one place followed by a filtered
pick of another place sharing its failing address, retaining only the
second of these would satisfy a condition tested only on charged
tickets but would put an earlier hit in the table.

## No earlier retained pick

Choose L with Ledger by Trace.ledger. Given u < i picking q retained
by K, use Ledger.cover to obtain b ∈ L with b.1 ≤ u and a matching
address. If the failure was at the owner, q equals b.2.1. Apply the
local hypothesis at b.1 using Ledger.source. Its success contradicts
the failure at b.1. In particular we need no assumption about replay
of an owner callback across two salts. At any upper stage apply
Reader.Replay.upperSharedFailure at u and use the local hypothesis
at u. This proves the contradiction in all cases.

## Opening at the same ticket

Suppose d : Dig, r : Starts and H : DigTab satisfy i < d.T,
d.line (r m) i = saltAt z h i, and H (d.line (r m) u,m) agrees with
the displayed cell for u ≤ i. Then

```lean
opening d r H m = some (saltAt z h i,(answer z h i).toFin)
```

Indeed Trace.writer supplies the singleton plan retaining the
selected p. By WriterPrefix this plan has absent cells before i and
the digest at i. These cells equal H through i by the first part
and selectPhys_some. Use Plan.Past.winner and Winner.lookup, and
rewrite the winning line and answer. This compares the two retention
rules only on the observed prefix. No condition on other places or
on later table cells is required.

## Relating the payload

Given a returned buffer buf, selectedOfResult supplies the top pair,
the arrival at a successful halt and a SelectionAt with this very
buffer. Unpack SelectionAt. Write n = 2^25 - (i+1). The activity
bound gives i < 2^25, so n = 2^25 - 1 - i and the offered salt equals
saltAt z h i. The SelectedAt witness supplies an accepted digest a,
an actual Offer g from s to y and its producer at packetKey h roots.
By Loop.nonce_index and the loaded input, the offered message query
is SaltWire.index z h i. Thus a.val = answer z h i.

Use Selected.witness at g to obtain the tail and typed output w equal
to the head attached to this tail. TypedSig.output at the arrival
of y and the given successful signing evaluation imply buf = Wire.pack w.
HaltResult and the actual readOutput equality supply Result at buf,
hence both its salt and verification at packetKey h roots. This
couples the opening to the same offer and bytes, without identifying
the service panel output with those bytes. That further equality
requires the panel fields or a separate payload proof.

## Retention alone

Equivalently for the application one can require K p and
`∀ q, K q = true → ¬ excluded fs q`. The latter is the map safety
hypothesis used by Ledger.plan. In that case apply Ledger.planPast
with K itself, then Plan.Past.winner with the cell agreement and
Winner.lookup. This avoids any assumption about success of retained
visits. The local version above is an alternative when the integration
provides ticket-specific success witnesses.

The first retained payment need not be the first payment. For example,
let a first ticket pick x with an owner failure, then a second ticket
pick a different y and succeed. Retain y alone. There are two payments
and the opening is the second one. Retaining x too would violate map
safety and move the opening to the first ticket. Consequently the
winning retention bit by itself cannot replace the safety condition.
