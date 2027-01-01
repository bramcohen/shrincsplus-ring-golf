# Grants on installed histories

Use ReaderInstalledGrant2752, ReaderInstalledPanel2752 with
selector none, and Uniform2752NonceGrantHide at faa71a361.
This specializes ReaderSuffixCharges2752 §4. There is a distinction
between the ticket inspected in order to answer a sign and the
one subsequently visible in the ordinary history.

## 1. A partial pack commits a grant exactly on success

The installed tickets set requires Event.issue m (some sig).
If a valid ticket q is decoded but the row is missing, appending
Event.issue m none to an empty ordinary history leaves this set
empty. A rule that stores every decoded q as a grant would have
a nonempty set. This counterexample concerns arbitrary histories
and does not require such a failure on an honest signature.
For the installed application keep an annotation of the input
ticket for observation if needed, but use **only successful
packs** in future deep and middle release tests. In particular
this is a change to the failed-issue convention in ReaderServiceRule2752.
A proof relying on an extra grant at a failed issue needs a new
argument. A sign still inspects the fields of its own ticket
while answering. It uses no grant based on a future issue.

In the opens of ReaderInstalledPanel2752, use the following
statement in the TicketRow namespace, with size as there.

```lean
theorem pack_salt_eq {r : TicketRow} {q : Key} {z : Signature size}
    (ok : r.pack q = some z) : Signer.IssueWire.wire.salt z = q.1
```

Unfold TicketRow.pack and PathWire.Selected.render. The false
branch contradicts ok. On the true branch eliminate the equality
of some. Apply ZMod.val_injective and Wire.pack_salt as in
SignLogCapIssuePacked2752.salt_of_field. The salt value of
Ranges.head.attach is entry zero of Reads.array by reduction.
That entry is q.1.val by TicketRow.reads.

For any successful issue unfold Signing.issue and opening of
Alias29ColumnSync. The bind on chosen returns a salt u and the
map on digest supplies a y with q = (u,y). Expanding Signing.digest
and splitting pick and held gives y = (H (msg u m)).toFin.
Consequently the new tickets set at p is exactly the old set
union the singleton b when Draw2754P.read point2752 q.2 = (p,b),
or just the old set when that place differs. Prove by Set.ext,
List.mem_cons, the preceding salt equality and the two projections
of equality of pairs. On an absent response or ask, eliminate
the new membership by constructor disjointness. This argument
uses no premise on how the prior history was generated. In
particular it does not require that an arbitrary old signature
was produced by this packer.

## 2. Common presence on a box

Let the context fix all values except the variable menu labels
and their selected lifts, as in ReaderMiddleProbe2752. Use the
fixed-key route of ReaderLookupSupport2752 with the following
totalization. Check the public route, retained status, index
bounds, path bound and required record shape before reading
variable marks. Reject a slot whose public cut is outside the
send set of this ticket. This is a check on indices. The proof
that it passes for a required issued row is the digest-to-send
identification, separate from stability here. Use one canonical
record by selected ancestry. Do not resolve conflicts by comparing
unreleased values. Unused bank entries may have constant defaults.

At adjacent assignments with the same retained ancestry, key,
digits, nonces and fixed entries the only possibly changing
numeric packer inputs from the middle are left and right, at
positions 2 and 3. At either position a fixed value stays fixed.
A variable value is in the C alphabet, strictly below 131·2^121.
Thus Ranges holds on one array iff it holds on the other. For
marks j : Fin 131 use the bound just given at j = 0,1 and
equality at all other indices. All other Ranges clauses are
equal, including lastTip at 133. The sibling predicate of
Pieces.parts uses just the ordinary path and is also common.
Thus both reads fail or both render. On failure both replies
are none, even if the failure was in a later range check. On
success every varying field read belongs to the current ticket's
primitive sends, so if a slot is still hidden after adding this
ticket, changing only that slot cannot change either input.
This reasoning does not claim equality of the entire stored table.

For comparison varying a deep label instead, use the guard bound
135·2^121 at position 1 and the ordinary bound at positions 4–47.
Indeed guard degree is in [13,35], with degree 35 a low half,
34 a W projection, and all lower degrees ordinary. The sibling
degree at row 45 is at most 13. Other siblings are ordinary.
For varying an upper label use the mark bound, also at position
133 since 262·2^120 = 131·2^121. A start is less than P_F
and an interior projection belongs to C. Each test is therefore
independent of the hidden value. This is how to use successful
packs alone in ReaderSuffixCharges2752 §§4,5,7,8. For the upper
case use the analogous release set on successful qualified issues.

## 3. The release state in the prefix comparison

Use the actual Grant recursion. If the ticket set grows, every
old Grant proof at depth n transports at the same n by induction.
At the two primitive alternatives send the ticket subtype through
inclusion. Its value is unchanged, so path, turn, mateDeg and
leafDeg are unchanged. Reapply the inductive hypothesis to old,
unary and both children of join. The old alternative also raises
any proof from depth n to n+1. Thus the existential over n is
closed under unary descent and under joins at A j, taking the
maximum of the two witness depths before joining. For a primitive
send use depth one.

Use grantHideAt at the physical slot. At a valid position and
site its negation is exactly this existential. Use ordinary
physical degree for both quarter and half. In particular hSlot
of Uniform2752NonceVisitSlots has degree 7−d.val for d.val < 7,
so its variable rows have degrees 1 through 7. Half output zero
is fixed. The degree of the half pair output is 7. Take cap 7
on rows 0 and 1 for both joins and the actual deep caps elsewhere.

For PublicRun in ReaderMenuPrefix2752 use a state containing
the actual tree, reverse history, release map and time index.
Set request to zero since menu_prefix does not inspect it. For
a chosen symbolic embedding a use grant at j equal to the truth
of release of a j from the history **after** the pending action.
It is computable from the old state: at a sign use opening and
the success bit from §2, adding the decoded ticket iff successful.
On an ask or stopped step keep the old set. On arbitrary states
use exactly the same rule with all invalid routes defaulted.
At fixed state this grant is equal across the adjacent assignments
because all message answers agree, by grantHideEq for past entries
and §§1–2 for the current one. No hidden output byte is required
to compute it. Set initial to the common empty-history state,
with empty release from grantTicket. At successor the merged mask
is exactly the new release by monotonicity, including cached asks,
failed signs and stopped steps. Thus by induction the state mask
equals release at every reached index. A hidden read on the
pre-answer history has mask false as required by stable_run.

For this construction p x may capture x. Define next from the
installed service evaluated on the stored state using x, ignoring
the separate visible argument. Its projection agrees with the
original run by the definitional Run recurrence. The substantive
hypothesis of menu_prefix is now equality of these two next states
when merge omits the varied label. This construction makes no
claim that a PublicRun with an arbitrary next satisfies that
hypothesis. The local comparisons below supply it.

## 4. The local step on a middle box

Use the following hypotheses of the physical comparison. Couple
each independent selected lift by fixing one representative for
each possible value at that slot, with the conditional fibre law
of ReaderPoolLaw2752 §6. Thus off the varied slot the *full*
scheduled replies agree at corresponding visits, even if an input
packet moved. Fix the same complement table pointwise outside
the union of prescribed packets of both executions. This can be
implemented by a full independent background restricted separately
to each complement. Each restriction is uniform and the unwanted
entries have total conditional weight one. A permutation between
the two complements that moved a visible free word would not do.

Assume the same active places, visits in the same order by index,
selected ancestry, no collisions between different visited indices
at a slot, identical other records and deep and upper data, and
the successful issue identification of §§1–2. These are hypotheses
on the box, not consequences of public replay. Use variables only
for selected entries at active places. For every selected half
top its two linked quarter entries are selected. For a selected
unary output its predecessor on the same visit is selected. The
row-zero degree-zero endpoint is fixed. At inactive places fix
all replies. These conditions also specify which operands may
move when the one slot a j changes.

Here is the concrete list goal for the two painted data M and N,
using the names of ReaderMenuScan2752.

```lean
List.Forall₂
  (fun (c d : List (Src V) × BitVec 256) =>
    c.1 = d.1 ∧ (¬ Skipped hid es c → c.2 = d.2))
  (M.cands r) (N.cands r)
```

Split on Physical.kind. For none use nil. For unary induct on
the common ordered indices of one (nextSlot r), for half on those
of pair (child r false) (child r true). Use cons at each visit.
Expanding Examined.singles or pairs, middleData and paint, the
source tags coincide by index, including fixed labels. A hidden
variable in the list supplies Skipped directly. Otherwise the
two mapped source lists agree by cases on each tag. In the
variable case the tag cannot be a j since merge was false and
the old history hides a j. Thus Match has the same truth value.
False gives two painted zeros. True identifies ringQuery r with
the scheduled packet on both sides. The nonce and padding are
fixed by isUnary or isHalf. At a repeated visit use the original
visit's cache index. Distinct matching entries cannot disagree
by packet separation on each side.

The only remaining way the two scheduled words could differ is
that their output slot is a j. In the unary case its selected
input at degree e+1 is released. In the half case both selected
quarter zeros are released. By §3 unary descent or join at row
zero with cap seven the output is released, contradicting the
hidden hypothesis. This proves the head implication and completes
the induction. Apply MData.ans_replay at a j, using the common
hidden function from §3, off-coordinate equality and common kind.

For QData.ans both zeros and their availability are unchanged.
If either is unavailable both answers skip. If Presc fails both
skip, since pnonce depends only on which indices were examined
at this ring. For a matching active quarter the two zeros at
locator are precisely the row-two children by childZero. Use
position_inj to identify their place witnesses in available.
Joining at row one gives release of degree seven. Consequently
even here the output cannot be the varied slot. A matching
inactive quarter has a fixed table word.

To see why the complement coupling suffices, enumerate the
symmetric difference of the prescriptions and the changed common
words. A changed quarter top is at a fitted row-one degree-seven
ring, so decodes Q. Moved or changed unary packets are at a
valid active place with degree below seven, nonce zero and y
zero. A half join has row zero, degree seven and nonce zero at
such a place. Both old and new packets therefore decode M. This
argument includes the moved *input* to a degree-zero endpoint.
The root reads the fixed endpoint. There are no other changed
prescriptions by the physical comparison. A malformed query
equal to one of these packets would have the very same decode
by substitution, so cannot bypass the gates. recordedCell
excludes both decodes. Upper and deep are disjoint by shape.
All four decode domains are common since they depend on shapes
and active places. Identify the chosen gate by gateAt_some and
family disjointness, without equating dependent choice proofs
from different family types. The R, upper, deep and background
branches now use identical words and tests.

## 5. Prefix and projected probe

On a reached state with merge false, signs agree by §2. On an
ask use §4 and the common tape at the common clock on a skip.
Any repeat answered from the stored history has the same entry
by equality of the state. Constant and stopped branches use the
same public transition. Thus the entire next state agrees,
including the tree continuation and updated history. Apply
menu_prefix at the pre-answer index using §3. Only the run up
to this index is compared.

For an active request on this prefix prove Request.Same on the
ambient V. Activity and ring follow from the same pending ask
and decode. Hidden follows from §3, kind from common active,
selU and sel by the selected indices at nextSlot and child,
and E by exclusion of the selected entry and equality of all
other labels at each slot. The default dummy is fixed too.
Apply Request.transport to the probe at (a j,guess) and project
by ReaderMiddleProbe2752 §3. No ambient slot outside the image
needs a coordinate of the smaller box. This proves the adjacent
comparison required by partial_eM conditional on the physical
hypotheses above.

## 6. From the accepted word to the two sends

Work in Uniform2752.Digest.Payment with the installed parameter
of R9aPaymentPlace2752. Open Alias29.U2752.Verifier and
Short2755.Primary.RootGame.Alias29. The following strengthens
the first projection used by read_pick.

```lean
theorem read_ticket (a : Accepted) :
    Draw2754P.read installed a.val.toFin =
      (RingDigits.positions a, RingDigits.routeOf a, RingDigits.rankOf a)

theorem first_cuts (a : Accepted) (j : ℕ) (hj : j < 2) :
    Event.digits (RingDigits.routeOf a, RingDigits.rankOf a) j =
      Forward.value a j
```

For read_ticket unfold read and use dif_pos with a.property,
as in picked. For the first projection use layout_eq a.val
a.property. Both remaining projections are definitional.
More explicitly, after parsing write the low fields as
(x,y,b,c,r), top fields as (d,e,u,v,z), split field as
(h,i), and remaining fields as j,s,t. Both permutations retain
r and send (u,v,s,t,z) through ranks.symm. DigestP.order and
the installed packet have different dependent labels on the
rectangle, but neither alters r or these ranks. Prod.ext twice
therefore suffices, with reflexivity on route and rank separately.
The point in grantHide is installed by extensionality on h and T
as in read_pick. Given the concrete pick of §1, its acceptance
proof gives this same a by Subtype.ext on the 256-bit word.
The first projection is the picked p by read_pick.

For first_cuts split j into zero and one by hj. Expand digits,
Paths.ordinary, Paths.splitRanks and Paths.digitAt. In both
cases the vector uses index zero, so by Paths.vector and lookup
the left side is Alphabet.digit of Alphabet.word Alphabet.top
(Alphabet.decode (RingDigits.rankOf a)).1.val at j. Unfold
Forward.value and RingDigits.digit. The branch j = 46 is false
and symbol at zero gives the identical expression. These are
two reflexivity checks after substituting j. No assertion about
the guard alphabet is needed.

Let b be the ticket in read_ticket and k = Census.tier p.
Then (Event.owner k b).val = Forward.seed a. To see this,
split at 960 and 312 in the two coordinates of positions a.
By multiplicity, rawMass, Census.label the four cases give
745,820,820,828 and hence tiers 0,1,1,2. Event.width is
16,32,32,64 respectively, precisely two to the power of
Forward.depth by Fields.height. Both seeds reduce to the
same remainder of b.1.1.val. Retained.rowSeed thus identifies
the actual row o. Also Event.turn b j is decide of
Forward.direction (Forward.route a) j = 1 by definition.
At j = 0,1 apply the two byte equations from Retained.menuTurns
or its restricted copy proof in NonceOwnerMenu2752 f6c10d262.
BitVec.toNat_injective and the unchanged tip bytes give exactly
the Row.side booleans u,v. Apply Retained.menuDegrees and
first_cuts for the degrees.

After successful packing the new ticket subtype contains b by
§1. Use that subtype element in the primitive mate alternative
of Grant at depth one. Unfold tapes, path and step. At j = 0
the site value is 2*o+(!u).toNat. At j = 1 it is
4*o+2*u.toNat+(!v).toNat. The reductions modulo 2049 are
identities because o < 64 and each bit is below two. The degrees
are Forward.value a 0 and Forward.value a 1 by mateDeg and
first_cuts. These sites index precisely the opposite half and
the opposite quarter of the chosen half in the common-rank
calculation of NonceOwnerMenu2752. In particular the first
turn in the second expression is **not** complemented. Supply
the site itself for the Fin 2049 witness in grantHide. A half
cut of zero uses the fixed endpoint and needs no variable.
Every other such cut is released by this witness, including
a quarter cut of zero. This proves the two middle send tests
for a required receipt. For a defaulted route retain the index
test of §2 before ever reading either mark.
