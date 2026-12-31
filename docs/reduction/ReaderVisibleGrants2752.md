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
