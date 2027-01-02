# Successful tickets agree on a common reached desk history

The ordinary tables of two copies of a seeded tag can differ
on message coordinates. A common visible history still fixes
the ticket values used for the grant test. This follows from
the actual installed signing digest, without comparing
the tables on every message.

## Recover the opening of a successful issue

For any TicketRow.pack q = some z, the salt extracted from z
by IssueWire.wire equals q.1. Expand pack and Selected.render.
An unsuccessful range test contradicts the some result. In
the successful case the salt of the attached typed signature
is entry zero of the Reads array, exactly q.1.val. Apply
Wire.pack_salt and ZMod.val_injective.

For an actual Signing.issue m = some z, choose the ticket q
from the opening bind, then the stored row from the next bind.
The remaining equation is the pack equality above. An
opening (config r.game) (starts r.salt) (r.digest menu h) m
of some q implies that its digest entry at (q.1,m) is
some q.2. To see this, split on chosen and the digest option
in the definition of opening and invert equality of some.
By the definition of Signing.digest, any some answer is exactly
(h (msg q.1 m)).toFin. Thus a successful issue supplies

    opening ... m = some q
    IssueWire.wire.salt z = q.1
    (h (msg q.1 m)).toFin = q.2.

For the seeded copied service the published lookup equals
this opening by seeded_shared_lookup. The statement is about
the full installed row, including the original shared catalog.

## Transport of the ticket set

Suppose the copy is reached at ordinary index j and a
successful issue event of m and z occurs in its ordinary
history. Induct on j: the initial history is empty. At the
next ordinary step a read prepends a read, a sign prepends
an issue with the actual ordinary sign response, and done
preserves the history. In the sign case that introduces
the event, the view has type Empty × Coord, so it is empty
by Copy.view_eq. Apply the installed payload computation to
that successful issue. Membership inherited from an older
history uses the induction hypothesis. This gives the three
displayed fields for any successful issue in the reached
history, with the copy lookup in the first field.

Now compare two reached histories with equal annotated
entries. Erasing the annotations gives equal ordinary
histories by ordinary_history_of_same_entries. For each
successful issue of m and z in that history, map the event
to its annotated entry on the left. Its membership transfers
to the right entries list. Pull back via List.mem_map.
The constructors of annotate show the corresponding event
is the same successful issue, and its lookup value is the
same. Applying the three fields to both copies gives the
same ticket q and hence equality of the two actual hash
words at (wire.salt z, m). Equality of the toFin values
gives equality of the BitVec words. Unfold tickets, use
this equality only under the successful issue witness,
and conclude equality of tickets at every place.

The equal ticket sets give equal available and grantHide
on those histories by their definitions, with the same
profile, cap and point. The statement uses successful
events only. A failed pack contributes no ticket, even
when its lookup was some q.
