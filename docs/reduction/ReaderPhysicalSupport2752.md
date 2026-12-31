# Select a successful trace by the cells it used

This is a proposed replacement for the selector in census 2.1. It
changes the success predicate, so the legacy cache may differ. The
following reduction is conditional on a machine comparison and a
choice of public inputs, both specified below. It proves no uniqueness
claim about arbitrary realizations of a full vector.

## The precise change

Work at a single place p. Let E be a predicate on paid records fixed
from the ordinary member before installation. Write A(a) for
vectorAt p (physicalZeros a.1 a.2.1 p) a.2.1. Here is the new witness
predicate, using the notation of ReaderPhysicalTrial2752.

```lean
def OnSupport {p : P} (E : Paid → Prop) (T : Vectors.LocalLabels p)
    (a : Reading p) : Prop :=
  (∃ x : Paid, E x ∧ Shot x a) ∧
  ∀ o t i, a.2.2.present o t i → ∀ d,
    vectorAt p (physicalZeros a.1 a.2.1 p) a.2.1 o t d i = T o t d i
```

Use this predicate for the existential decision in success, observe,
chosen, answer, linkedPair and resultAt. Use one common choice function
throughout. In particular, do not reselect a different representative
using the additional membership proof for a slot. Call the new control
function F(E,T). A failed existence test gives none. A successful one
returns some of the chosen present and pick functions. Keep the
current active test, including Nodup at every variable slot.

The new success test need not exhibit a key and hash realizing all of
T. If a reader uses an arbitrary inactive trial's actual successful
payment, it can still introduce a witness. Specifically, assume E x
for this payment x. Use snapshotOfReturned for its Shot, and restrict
the equality given by inactiveVector to the present ranks. This is
the needed analogue of atOffer in ranksOfVector. The paid witness
must be retained when projecting the offer, since E may constrain
its carry.

## A comparison lemma

For predicates E and G, suppose that the following statement holds
for ordered pairs, including pairs with different keys and digests.

```lean
∀ (x y : Paid) (a b : Reading p), E x → G y → Shot x a → Shot y b →
  (∀ o t i, a.2.2.present o t i → b.2.2.present o t i → ∀ d,
    vectorAt p (physicalZeros a.1 a.2.1 p) a.2.1 o t d i =
    vectorAt p (physicalZeros b.1 b.2.1 p) b.2.1 o t d i) →
  Vectors.SameControl a b
```

If E = G and this comparison holds, F(E,T) is the same on every
completion matching the present cells of the chosen successful
reading a at T. Indeed a itself is still a witness on the completion
U, using transitivity of the stored equations on its support. For
the newly chosen b, both physical arrays agree with U at any common
present coordinate. Apply comparison. Function extensionality and
propositional extensionality convert SameControl into equality of the
two some values. This proves even the unrestricted completion version
of the plan in ReaderPhysicalCylinder2752 for the changed predicate.
There is no conflict with impossibleStep, which used realization of
every entry in U, including absent entries.

There is a weaker route that bypasses plans entirely. It suffices that
the comparison holds for E and G at two actual usable draws of equal
base with replies agreeing away from a different place. Require
E x → G x for any successful left witness x at p in this comparison.
Assume left activity, as in LiveData.control. At the two ordinary
tables L,M let the installed trial vectors be T,U.

1. The left choice a exists by activity. ReplayLive gives L = T on
   the support of a. Key equality and vectorAway give T = U.
2. If the right side is active, its choice b exists and ReplayLive
   gives M = U on its support. Thus A(a) = T = U = A(b) on the
   intersection, and comparison gives SameControl.
3. If the right side is inactive, inactiveVector gives M = U in
   full. The left witness qualifies for M by E x → G x and the
   equality A(a) = L = T = U = M on its support. This proves right
   success without invoking an actual right signature. Its chosen b
   satisfies A(b) = M on its own support, enough to repeat the
   intersection argument.

In both cases success holds on both sides, so proof irrelevance
extends this comparison to all proofs of the two existence tests.
These are precisely the two fields of Controls. With the external
hide comparison this supplies the control field of LiveData directly.
It avoids assuming that a menu for an arbitrary member has a realizable
completion. It also avoids inferring a priori that right activity is
preserved. The two cases prove control before comparing the label
lists and activity. If only the weaker route is used, change the
poolFields consumer to construct LiveData directly and retain the
separate base field and visit obligations.

## Why the label consumers still work

* In projectedLabel use the second field of OnSupport at the supplied
  membership proof. Obtain Realized from Shot.real. The remainder is
  atRankValue at the witness hash.
* In operandTips the equality needed at degree seven is at the child,
  not the half index. Apply Snapshot.presentBranch separately to both
  sides of the link. This gives precisely the two membership proofs.
  The child fills supplied by AtRank are evaluated with atRankValue
  at that same rank. This retains all operands of the half pair.
* In Vectors.extract avoid rewriting the entire vector. An undecoded
  slot has the empty list, for which the embedding has empty domain.
  Use the existing slotRanks empty branch to choose the dummy site.
  For a decoded column (o,t,d) take its filtered live finset I and the
  witness readFill. Apply indexDecoded I fill q d (L p o t d).
  For i in I, Finset.mem_filter gives presence. The required equation
  is projectedLabel. The resulting embedding has exactly the domain
  of the cache list by Block.observe. This argument preserves repeated
  labels at distinct ranks.
* The existing request arguments need the chosen read's own hash,
  membership of the presented values, child closure, and the pointer
  selected by that same snapshot. None needs numerical agreement at
  an absent rank. The remaining work is to thread E through the vector,
  cache, visit and menu constructors and verify the external premises
  with these changed constructors. In particular success with the old
  selector does not imply active success with this one.

## What E must encode

A candidate E is the conjunction of a fixed owner carry, a fixed
ordinary row-two array and agreement on the public non-menu queries
of this place. Quantify the latter only over the owner root, joins
and draws actually used, or a place-specific superset with known
away classification. For a full recorded row use the corresponding
ordinary member data. An interface defined through the installed
cache itself would be circular. The proof needs the following facts.

1. Ordinary data determine these restrictions before installation.
   An alternative to computing a total carry is the set of all
   carries of successful upper prefixes compatible with the ordinary
   data. Its elements must agree pairwise whenever compared. The
   empty set is legal at disabled places.
2. Actual successful paid records at inactive places qualify. This
   needs the upper and deep operand identifications, and the fixed
   and recorded hypotheses of DirectGate.read. The latter theorem
   alone does not supply those hypotheses.
3. The restrictions transport between ordinary members of equal
   base at an unchanged place. The required direction is left to
   right for a successful witness. Establish the carry condition,
   row-two condition and all non-menu answers separately. One
   cannot use this step to prove its own control hypothesis.
4. Compare successful searches with independent owners' digest paths
   using the common public input and only common present ranks.
   At the first differing cold demand both prefixes have the same
   next slot. Both complete histories contain the rank of this
   demand, so the stated intersection premise applies. A proof must
   establish this inclusion for discarded and failed probes as well.
   Warm hits need a previously matched record. The actual owner
   comparison must preserve the heap decisions and selected pointers
   under equality of projected labels. Equality of entire hash words
   does not follow from label equality.

These four items, and the compatibility of the changed menu with
other population requirements, remain open. In particular this
reduction does not assign all ranks to the examined set or choose
an arbitrary successful path in place of the signer.
