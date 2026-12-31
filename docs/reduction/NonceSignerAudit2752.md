# Owner continuations and the active menu

I independently checked SignerHypotheses at 1192cab73 for rows
7.7.3.3.2.7.1–4 and 7.7.3.3.2.9.4 including its children 3 and 4.
They pass as paper implications with the physical cuts, prefix bounds
and production activity retained. I used the Walk declarations at
df3dfa691 and active menu declarations at 7861ba0a8. No build claim.

## Progress and continuation

Fix fs,p,s,t,Source,Start *before* defining Live in walk_of_edges.
A witness for live a u is a finite chain from t with current pending
cut at u, including the invariant of that cut. Index extensions by
the postcondition of a window contract, not actual execution of the
window. In particular every admissible Done with the specified hash
reply and Resume can extend such a prefix. Keep the original Source
and Start as parameters, even when the cache reference changes.

Let B be budget at the installed height. Keep the four equations

    used.pairs + a.pairs = B.pairs
    used.menus + a.menus = B.menus
    used.offers + a.offers = B.offers
    used.ordinary + a.ordinary = B.ordinary.

At the empty prefix take zero used and the installation facts. Before
taking a window, bound used plus **its whole quoted fee** by B in each
coordinate, even for an unfinished request. Subtract the fee to obtain
b. Cancellation gives Spend with equality and restores the four equations
for a continuing extension. The bound must be uniform over possible
postconditions because Edge.step fixes b outside FixedSegment. Fold
costless bookkeeping into a positive window. Budget.blocks counts
pairs + 49 menus + offers, so any ticket other than plain has positive
fuel even with zero ordinary charge. A plain continuing window needs
positive ordinary charge. A terminal postcondition gives the left
disjunct directly. Thus follow applies without an infinite-run or
fairness premise. The actual estimates on every contract prefix and
the cut-by-cut physical progress lemmas remain indispensable.

For selection instantiate Slots.stored on AtDepth at the current
occupancies using x17 and x18 at top (owner k). For j+1 the links
field gives both children at j. Stored.pointers descends either choice
to zero, where Slots.menu applies to **every** eligible x. Instantiate
Stored.selected with the same k, owner tree, row at 4368, path at
0x1908 and Header before the call. Done and Back at one suffice for
the remaining arguments. No claim about occurrence of selection enters.

For a resume put C = offerCost s (h (query s)) at the call state s.
The premises of paid_edge give a.offers = (count t).toNat + 1 and
a.ordinary ≥ C + 56 + credit t. Hence afterOffer has the returned
count and ordinary balance at least 56 + credit t. Keep u=t pending
orientation and charge that orientation or empty advance exactly once
out of 56. No pair or menu ticket is lost. Even if count t is zero
the arithmetic holds. The separate exit branch needs no extension.
This argument uses the continuation hypotheses directly. Assuming a
witness to the callback execution inside the continuation would
strengthen its premises.

## Preserving the depth word

For old slots the new argument is t.getMem 4376 = s.getMem 4376.
At depth zero use LiveTip.move with Retained, this word equality and
the x+16 equality in that order. Positive depth only needs the latter
equality and inclusion of the old positions. Thus move and append
pass the argument to moveOne. In bumpAt use AtDepth.split to separate
the fresh proof at t from this transport. For a new tip establish
activity at t via the returned Frozen. Two Frozen equalities to one
reference compose, a cursor write is disjoint from 4376 and Done.frame
covers this word. Retained on cache slots alone allows changing 4376.

For a callback, BucketRun.resumed is exactly the pair Done and Resume
supplied here. Apply callbackMenu and frozen_iff at the current reference
e. We obtain Frozen (rebase e t) t. Since the patch is at 0x18f8,
4376 agrees across the patch, including on repeated rebases. PAD itself
may change from zero to one. Done.frame on [0x80000,0x100000) supplies
Silent.outside. Apply Silent.cache and then (MenuSame.patch e t).transport
in that order, keeping hash and returned state fixed. This uses the
active transport, which rewrites the activity test at 4376.

In Slots.menu unpack LiveTip including act between bounds and links.
Rewrite act by the current Frozen equality at 4376. Setting x17 does
not change memory. In physicalLinks replace the old cache lookup by

    ok (.halfKey o i (index i)) act (ready i)

where i is the selected half, index comes from bounds and ready from
ptr_half and the stored flags. Its second projection gives both the
links and the nonce bounds needed by MenuLinks.of_links. Stop at that
conclusion as in the first part of ChildOpening. Opening's extra Choices
assumption would be gratuitous. This repair changes no machine step.

## Call floor sensitivity

ReaderWriterFloor.count_pad uses 3115008 inserted positions and one
issue position. Keeping these fixed, raising the floor from 3217187
to 3219371 raises the surplus per issue from 102178 to 104362.
For zero issues the improvement is zero. The existing width calculation
64·8·(2·105 + 4·6) = 119808 and 26·119808 = 3115008 remain unchanged.
The 2184 extra positions could accommodate 84 more per sector for 26
sectors, but increasing the allowance would also enlarge the inactive
term. The current comparison uses the surplus for length and gives
no automatic reduction of the nonce price.
