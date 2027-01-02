# The reader balance is a function of the visible history

This is the Lean interface for the balance in ReaderSixRows2752
(#685). It applies to any row function. The restriction to the six
rows is needed only when evaluating the update into the table in
that note.

For a fixed tag, let r have type MarkCapacity.IndexAt size → Fin 14.
Define seenRead q on annotated entries recursively. It is false
on []; on read s w :: E it is (q = s) or seenRead q E, and on an
issue it recurses unchanged. The ordinary rule for an annotated
read q with older entries E has route:

    if (frame q).isSome then inl 0
    else if q = padding then inl 6
    else if seenRead q E then inl 0
    else if Form q then inl 6
    else inr (E,q).

An issue has route inl 0. Let offer denote MarkCapacity.offer
r with all targets false. Define visibleBalance r [] = 0. On
e :: E, with E older, put n = visibleBalance r E. The new value is

    n + 1 - (MarkCapacity.charged n (offer (eventRoute e E))).rate.k.

This fold uses the actual silent fallback and the cap on spending
at each step. It uses the route from the older entries. The
payload and current tape word do not enter the update.

## Snapshot route and the history induction

For an ordinary list es and annotated list E = es.map (annotate o),
induction on es, splitting on issue/read and on whether its query
is q, proves seenRead q E iff (cached q es).isSome = true.
In an ask snapshot lifted by session o back, the ordinary query
is unchanged. For a nonpadding query use cache_short. The key
which route returns is (E,q), by Panel.strip_history and
unpack_record. The frame and padding tests precede the cache
test, so no cache equality at padding is required. The route of
a lifted sign is inl 0. These are exactly the routes used in the
fold for the event appended at the next ordinary step.

Use the matched panel and copy of ReaderFreeSnapshot2752 and
write v for the Fin (q−4) stream of panel walkViews. For any
suffix tape d of type Tape (q−4), the intended intermediate
statement is

    ∀ j ≤ q−4, live (c.path j) →
      balance padding (proposal leaf.desk r (fun _ _ => False))
        v Desk.labels d j =
        visibleBalance r (c.entries (c.path j).1.2).

Induct on j. The initial history is empty and balance is zero.
If the state at j+1 is live, the state at j is live because
step_done preserves a done state. Decompose the path at j.
The done branch contradicts liveness. In the sign branch the
new history prepends an issue of the same message. In the ask
branch it prepends a read of the same query, including on cache
hits. This follows by the defining step equations, regardless
of the chosen word. Apply List.map_cons. Use matched_walkView
at j, the route statement above, SixBids.next_balance, and
MarkCapacity.act_eq. Guarding preserves the rate. Substitution
of the induction hypothesis now yields the recurrence on e :: E.

## Initial reset and the physical full stream

For the row-installed leaf with empty targets, the response
panel and physical tree are the original ones. Its PhysicalTag
has the same walkViews and proposal MarkCapacity.proposal.
Apply PhysicalTag.calm and ServiceTag.reset at the first four
steps, then Suffix.state_tail. The suffix view is walkViews
by PhysicalTag.views_eq. Project the second component. With
d = Suffix.tailTape u.2.2, the full funds at Suffix.idx j are
therefore visibleBalance r (c.entries (c.path j.val).1.2) at
any live suffix index j. For other targets use
MarkCapacity.funds_eq on the same stream.

For a free key (E,q), MarkCapacity.Available thus tests exactly
(actionTable2752 (r (E,q))).k ≤ visibleBalance r E + 1.
Affordability is shared across copies at the same tag and
annotated key. Rejected expensive bids cost the silent
row-zero tick. Using the six literal row tick rates converts
the fold into the table of #685. A stopped position cannot be
used as an induction step leading to a live ask.
