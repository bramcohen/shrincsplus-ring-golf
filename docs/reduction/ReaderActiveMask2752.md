# R.12.2 — a shared mask and catalog for issued evidence

Paper at f490388a8905af3ce8f8badea8637b0502dc5871, using #676.
Definitions and indices measured from the sources below. All
inclusions and comparisons are exact. This is an alternative
construction at DirectData and IssuedEvidence, not a definitional
equality to winnerOrdered. No signing program changes.

## The active mask itself satisfies PrefixMask

Fix input, d, f, hb : Bank.book ⊆ D and Q as in NoncePrefixIssued
(module names here omit Uniform2752). Set

    F = offerInputs input f
    d₁ = orderedData d F
    s = issuedSource d₁ hb Q t
    A = (orderedCache d F t).active = s.menu.active.

Then s.PrefixMask D A. The first half follows from wins_active.
For the second, take p with s.Before D p and A p. Unpack Before
in NoncePrefixMask. In particular there are

    reach : s.Reached D w m z
    hit : pick (mark s.pair) a = some p
    blocked : Blocked w m s.pair p

using a = answer (tailEntry w.sk m) w.h k at the earlier index k
and specializing Earlier at k,p,hit. Only these three facts are
needed in what follows.

By the success part of A p take e with orderedTable d F t p =
some e. Unfold orderedTable and Ordered.observed and apply checkedSome.
The second conjunct of Checked (after At zeroExit) is F.higher t p.
Unfold offerInputs to get x with x.p = p and EligiblePaid s.raw
s.hash x. This use of **higher** replaces any need for a Reached
winner at p.

Put top = reach.fit.2.2.2.1. Apply ReplayVisits.makeShot top hit m
to obtain u and trial : FirstTrial u w.sk m w.h s.pair a p.
Use directFixed d₁ hb Q t for fixed and rfl for the chainPacket
equation. Apply reach.firstBackground hb fixed rfl trial. Now
EligiblePaid.acrossBank in NonceOneSidedRing, using the eligible
x, x.p = p = u.p, this background and trial.bank, gives in
particular EligiblePaid s.raw s.hash u.

Build s.ActiveObservation u.p (Payment.result u .ht0).2.2 directly.
Transport activity and the table witness to u.p by trial.place.
Use offerCarry_eq on the eligible u. As in the reverse direction of
reachedStart_iff, ownerStartAt_spec at offerCarry t u.p supplies
LocalSeek and High, rewriting the carry by that equality. The
start is definitionally F.start t u.p. Take input, F.higher t u.p
and the transported e for the other witnesses. Use the table
equation for observed and orderedExamined d F hb Q t at u.p with
the transported activity and table equation for the last field.

Thus reach.activeFirst hb fixed trial eligible activeObservation
gives HasOffer u. Use (shot_iff trial.place).mp and then
(ReplayVisits.normalizedShot trial top hit sa).mp for any salt sa
to obtain a successful visit. ReplayVisits.notBlocked hit applied
to that success contradicts blocked. This proves the second half
and uses no second Reached trial. In particular the earlier place
can have no active ordered entry even when it was skipped because
a different place blocked its address.

## Share the mask and successful table across the tag

Now group the members by the refined tag of #667 under the common
input and pinned data of #668. For clarity use s_t for the source
above. The equality of orderedTable and ordinaryVector gives a
common A at the tag. Indeed Cache.active uses only success and
labels, which in Ordered.cache depend on just these two inputs.
Neither owner response function is needed.

For each tag b put

    W_b(p) iff some member t of b has s_t.Wins D p.

Every member's Wins is contained in W_b, and W_b is contained in
A by wins_active and common activity. Every mask B_b between W_b
and A therefore satisfies every member's PrefixMask. One can take
either endpoint.

At (b,q) consider the members t of b with some Reached witness
whose issuedKey is q. For an empty set use none. Otherwise choose
one such t together with a witness and use the entry at q from
its reachedTableBy D paidReceipt. Take this choice once at (b,q)
to define a single table C_b. By orderedCatalog.pack as in #672
the chosen entry binds to its witness output. By #676 every
other witness in the class has the same output. Thus for every
member, trial and message,

    s_t.Reached D w m z →
    (C_b (issuedKey w m z)).bind
      (fun row => row.pack (issuedKey w m z)) = some z.

In applying #676 one may use d instead of winnerData: the only
change is accepted, invisible to orderedTable, ordinaryVector
and issuedSource by winnerSource. This is a common table at the
level of packed results. It need not satisfy a demand that the
selected row came from the particular member using it.

## Interface and remaining comparison

Replace d₁.catalog and d₁.accepted by t ↦ C_(tag t) and
t ↦ B_(tag t). The resulting issuedSource is unchanged by
reduction, exactly the field erasures in issuedSource_unchangedBy
and winnerSource. The actual signing rows and accepted field
reduce to the new ones. Prove IssuedEvidence by the body of
issuedEvidence_of_prefixMask in NoncePrefixIssued with this data.
Use its directScan, runMatch, fitted and Reached construction on
the **new** draw, not the old one. Apply reach.prefixOpening with
the mask above and use the shared table equation for the final
pack goal. The usual sites, back, inside and messages arguments
of that theorem are still required. There is no claim of an
unchanged paid suffix path after changing the replies.

Write o for a member's ordinary installed opening at a sign and
L for the set of q with successful packed entry in C_b.
A sufficient sign and grant test at matching posterior keys is
equality of o filtered by L, i.e. replace some q by none for
q outside L. Indeed the resulting option determines the reply by
C_b. For a successful entry its salt is q.1 by the chosen witness
and issuedKey. Its ordinary message word is q.2 by Signing.digest
at the actual desk message. This determines both grant coordinates
as in #676. In particular there is **no longer a cross-member
presence transport premise at the same ordinary key**. Only the
filtered ordinary opening has to be compared.

That comparison against the posterior lookup is a gap. Agreement
of the two decoder tests on the whole line would suffice but is
not implied by PrefixMask. The new data must also be used consistently
in the population, mask, room and downstream supplier constructions.
An interface requiring literal winnerOrdered or a member-local
backedBy proof cannot simply be applied to this data.
