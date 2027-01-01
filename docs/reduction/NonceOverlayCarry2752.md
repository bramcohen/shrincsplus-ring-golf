# Overlay invariance for offerCarry and higher (R.14.1, layer 6)

The Keeps premise in Carbon3GoodAtNormalizedR54 §5.2, Corollary 5.4
does not follow from an overlay of MemberTab.tab. At a genuine salt
query in D, take the member word zero and signing salt one. The query
is outside freeP by Gen, so overlay retains zero. The installed table
reads one by installed_salt. Keeps would require zero = one.

## Direct and scheduled reads

Fix hb, Q, sites, a direct data record d, a member t, halves i,j and
G = (directPlan hb Q sites d).gate t i j. Put raw = t.val.2.1.1,
h = ordinaryHash t and A = (directPlan hb Q sites d).mask i j D t.
For arbitrary g : Hash suppose g q = h q whenever q ∈ D and
q ∉ freeP G.fams G.Δ G.sk. Then

    TopReplay.Scheduled raw h g ∧ ∀ q, DirectGate.Direct q → g q = h q.

Indeed form H q = if q ∈ freeP G.fams G.Δ G.sk then g q else G.T q.
This satisfies Keeps by definition. Use attached on prepare (compiled
(directRows d hb) Q) and apply TopReplay.scheduled and DirectGate.read
to H. Every scheduled chain query is in D by UpperWalk.bank, and
every direct query by Bank.included. On either kind of query, if free,
g q = H q = h q. Otherwise the hypothesis applies directly. In particular
take g = extend D ∅ (overlay A (MemberTab.tab t) z) for any z : Tables D.
This argument uses no formula for the installed salt or seed words.

## Eligibility and carry

Let h,g satisfy the two displayed conditions for raw. Then for every
x : Paid, EligiblePaid raw h x ↔ EligiblePaid raw g x. Indeed mixedOnList
gives agreement of mixed hashes on the scheduled query list, hence
UpperWalk.onList gives equality of the lists, and TopReplay.evalList
on the first tree gives equality of the evaluated leaves. For any H,
Scheduled raw h H ↔ Scheduled raw g H by the list equality and the
scheduled chain agreement. The last direct conjunct transports by the
second displayed condition. The launch, ring and coefficient clauses
do not mention the ordinary hash. Both directions thus use the same x.
This argument requires agreement on all Direct cells. Under agreement
only on SearchPublic use the existential result of NoncePublicClosure2752.

Define offerCarryOf raw h p using the same dependent conditional as
offerCarry at t, with raw and h explicit. Under the same conditions
offerCarryOf raw h p = offerCarryOf raw g p. If the existential test
fails it fails on both sides. Otherwise transport the chosen h witness
to g by the equivalence, retaining the place, and apply EligiblePaid.carry
against the g witness, then Fin.ext. Existence of a witness at p also
transports, so the higher test of offerInputs is invariant. This applies
to all members, without a usability or prior receipt premise. An
application to a fresh-row sampler must still identify its actual
replacement table and prove the other layers of the mask law.
