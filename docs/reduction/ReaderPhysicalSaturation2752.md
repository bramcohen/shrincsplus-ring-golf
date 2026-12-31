# Separate the support decision from the labels at 2.1.6

OnSupport in ReaderPhysicalSupport2752 includes the actual Paid.scan
and earlier payment history. Comparing two existing witnesses cannot
prove invariance of their existence under a change of that history.
Here is an alternative conditional selector. It requires a common
upper projection as specified below. It does not require any actual
payment to be reachable at a second secret, seed or assignment.
It changes the lookup, choice and answer functions together.

## Upper interface

For each p define a set C p of possible successful upper carries on
the exposed data. It is a predicate on natural numbers. Write carry x
for (Payment.result x .ht0).2.2. Require the following.

1. Every eligible launched paid record at p with RingCut has its
   carry in C p.
2. Given y in C p, any actual eligible right launch at p with
   arrival as in eligibleCut has a RingCut with carry y.
3. C p is fixed on the classes where success must be fixed, and
   agrees across the usable away comparison at p.

One construction is to quantify over *all* representatives with
the same exposed upper code, asking for an eligible launched record
with a cut and the stated carry in **some** representative. Item 1
uses the current representative. Item 2 then needs eligibleCut
across the code, using only its upper hypotheses, with no deep
equations or comparison of earlier scans. Item 3 is substitution.
Alternatively use the singleton of the exposed computed carry on
a passing upper test and the empty set otherwise. Proving the upper
interface across the required classes is an external obligation.
In particular the fixed-member eligibleCut alone does not establish
item 3 for arbitrary changes to raw data.

Use Pub p from the sufficient packet test in ReaderPhysicalPublic,
including permission, block count and the three residues. Keep H
on Pub p fixed on these same classes. Equivalently one can index
the upper code by these owner replies as well if they are exposed.
For the away comparison this follows as in ReaderPhysicalEligible.

## Selector

Use Count.Vectors notation with Shot from ReaderPhysicalTrial.
Take T = vectorAt p Z H with the ordinary zeros Z and ordinary
hash H. Define

~~~lean
def Anchor {p : P} (C : ℕ → Prop) (H : Hash) (T : LocalLabels p)
    (a : Reading p) : Prop :=
  (∃ x : Paid, Shot x a ∧ C (carry x) ∧
    ∀ Q, Pub p Q → x.h Q = H Q) ∧
  ∀ o t i, t.val < 2 → a.2.2.present o t i →
    vectorAt p (physicalZeros a.1 a.2.1 p) a.2.1 o t 7 i = T o t 7 i
~~~

The existential ranges over independent physical witnesses. Neither
their raw coefficients nor their deep array is tested. Step 7 in
the vector means physical degree zero. Define success by existence
and choose by Classical.choose on this predicate only. Keep present
and pick from the witness. All labels below are read from T.

If C, H on Pub and every half endpoint agree then the predicates
are equal by funext and propext. Thus success, chosen support and
indices agree by congruence and proof irrelevance, even when no
candidate is reachable under the new assignment. No test of
activity belongs here.

For a prescription only on a successful support, the same reading
remains a witness, though choice may change. The one-sided argument
below compares both choices through the new ordinary vector. Reverse
the argument if needed. This last step requires compatible carries.
For this purpose two Anchor witnesses themselves need not be
eligible. Require C to be subsingleton or restrict it to a single
chosen value. With the representative construction this follows by
applying the cross-code upper lemma to the two representative cuts
and using that carry is a function of the record. If the right
arrival is needed, retain that field in the representative definition
and in item 1. A returned payment supplies it via its launch path.

## Read interface

For a decoded column o,t,d enumerate the finite set of present
ranks in exactly the old toList order. Map i to wireLabel (T o t d i).
Use the same map at pick when present. Decode failure or no witness
gives the empty list and none. For a live half i define linkedPair
using its two ordinary child labels Width.tip T o t ht i b,
converted by wireLabel, in false,true order. The two child indices
are present by the actual linked slots of the witness. Read unary
and half packets directly with H at ringQuery. Never use the
witness hash for these reads.

This gives Extracts by the embedding sending a list index to the
corresponding element of the finite set's toList. Injectivity is
nodup of that list, independently of collisions of its mapped
labels. For an empty list use the empty embedding. The selected
rank still belongs by selectedRank. For the unary read use the
successor equation for trail at step d < 7. For a half use tipValue
twice and unfold pairRead and hValue at step zero. For a quarter
start use the packet of Z at cell. These identities give the
ordinary output projections on all requested indices. They do
not require the surrogate's own input packets to be requested.
Use these equations in place of readFill in ReplayLive. The
installed grant proof must retain the original hypotheses that
the corresponding requested answers are recorded and kept, and
the quarter tuple is attached. Activity still tests success and
Nodup of these ordinary lists. The mask for a different signing
test is a separate obligation.

## Comparison with distinct deep rows

Use ReaderEndpointReplay sections 1–4 and the two endpoint audits.
Keep the actual good paths and budgets of ReaderPhysicalTraversal.
For a left Anchor at x use its own launch and returned cut. For
the right use any front at the same place and carry, with its
own physical rows and right model b. Let Z' be the zeros of that
right front. Use a suffix hash g with the same Pub replies, and
vectorAt p Z' g agreeing with the left physical vector at all
present half endpoints of the left shot.

Replace MenuData.labels by two separate comparisons to the two
initial deep arrays. Preserve each by that side's KeptCopy.labels.
The right comparison initially comes from beforeOwner at its own
physical start followed by that front's pair.labels. Keep high
by ReaderPhysicalAcross and degrees as before. In MenuData.loads
apply the calculation at Row2.dst separately on each side to its
own array. In the quarter Arm use those two independent ordered
loads and the common nonce. At each side apply quarterRank with
its own zeros. At the half use the frozen operand construction in
AuditReaderEndpoint with that side's own quarterFill and halfRank.
Apply atRankValue separately to both halves at step 7. Their two
projected roots agree by hypothesis, hence the triples agree by
smallWalk and limbsUnique. No indexed separation is required for
this deterministic comparison because both sides already have
total answer functions.

The left Preview needs care. At a mixed state one cannot apply
the equal-root induction using the current right cache. Instead
run a diagonal continuation on the **left state twice** using the
left physical start twice for Held. Alternatively retain a shadow
model at x.h from x's own front, updated diagonally alongside
the mixed run. For precision use the latter construction. Start
the shadow at that front's model seek. At each boundary retain a
second ordinary Both, Held and Seeking or NewRow between the
identical left state and this shadow, with the same A,c,L,j,n
and paused indices. The original diagonal Preview applies to
this pair. Advance both comparisons using one shared left
execution. Choose the left test, Arm, chain and root witnesses
once, instantiate the two right calculations separately and keep
the same left Result. At scan the found index is determined by
the common left search. At join use the same left reply, link
and directory update. At offer use the same left Done, branch
and reload. Thus both inductions use the very same left
continuation and rank. At a tip the cache insertions depend only
on the left flags and bytes, hence give the identical enlarged
set. The shadow is never initialized from a weak paired cache.
This is a simultaneous induction on the traversal cases, not a
uniqueness claim for arbitrary proof witnesses.

Consequently obtain a typed right endpoint with the same control
observations as the left via the weakened book. Marks need only
their separate bounds. Use the two flags, common links and the
root row observations as in ReaderPhysicalPeer. The returned
left cut excludes retry as in Assembly.

## One common model for two anchors

There is a way to use a common right suffix even when its deep
array cannot be chosen. Let G be any comparison hash, Z its
desired ordinary or installed zeros, and Z' the zeros of the
chosen model front. Define g Q by the following override.

* If Q = ringQuery (packets p Z' j) for some j, return
  G (ringQuery (packets p Z j)).
* Otherwise return G Q.

The witness j is unique by Ring.unique, ringQuery_val and
injectivity of packets in ReaderPMQuarter2752. Pub packets
have low byte 0 or 4, disjoint from 231. On row zero and at
every degree below seven the override is absent by Ring.unique,
since the override uses row one and degree seven. Thus leafLabels
in Uniform2752NonceLeafVector applies to the two ring functions.
The tuple arguments agree by construction, giving exactly

    vectorAt p Z' g = vectorAt p Z G.

This is a comparison function only. It need not be installed or
realize the deep array. Choose a right front from the first Anchor,
whose carry is shared by the second. For two witnesses matching
the common vector on their respective half supports, run the
comparison twice to this same b,g. Use typedUnique and
controlOfReturn. This proves the support-only comparison above.
For usable draws use G the common installed comparison table
on the left with its installed zeros, exactly as in Assembly.
At inactive right use inactiveVector to introduce the left
Anchor on the right. At active right use ReplayLive separately.
At a real signing trial use its own front and actual hash directly,
without an override. Item 2 gives the upper cut and the remainder
of the winning argument is unchanged. For receipt lifting first
obtain SameControl at the actual model and only then transport
the full ReplayLive equations to the actual support. Thus equal
actual marks across receipts do not rely on surrogate marks.

This proposal leaves the upper exposure proof, revised grant
interfaces and their resource checks open. It does not identify
isolated success with active or require a real payment for every
assignment in a box.
