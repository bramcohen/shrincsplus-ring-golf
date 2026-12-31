# Focused port and callback audit

Conditional pass for FocusedOrders2752 at db9123ef9. I checked
the adapter against the Orders sources at 230eb322a. The physical
step supplier remains a premise. The following details reduce
the port proof and isolate what has to be carried into that step.

## A predicate on the range of the embedding

Work in OwnerModel. For an atom define Z to be true except
on .ring 1 j 7 n x y, where it requires x = 0 ∧ y = 0.
For arbitrary port types A and B and embeddings a,b into Atom,
the property ∀ i, Z (a i) is closed under either when it holds
for both inputs. The proof is Sum.elim. Consequently Named.glue
preserves this property and Named.addSite needs just the property
for the added embedding. Each next in Named.finish adds degree
6−j with j < 7, so none of these additions needs an operand
condition. The initial embedding in quarterAt satisfies Z by
the two components of zeroLoad. The other additions are a
row-zero pair, a tip and merges. Induct over subtreeAt and use
the same glue proof at numberAt. When rewriting the arithmetic
parameters of Named, carry the property together with the
structure, or eliminate each length equality by cases. No
induction about query responses is necessary.

The interval invariant is already **Named.span**. In the body
of numberAt keep the glued record before projecting run. Apply
its span to the input port. The start is siteBlock k 0 = 0
and the width is 2^(k+2) + 2^(k+2). For k = 3,4,5 this is
64,128,256 respectively. For a row-one ring Atom.start reduces
to j.val. Thus j.val < 4*w. Using the count equality with
owners p, take this very value as the site of the genuine nonce
index and n as its Fin 5 component. Fin.ext gives the siteIndex
equation. Now Z and the position equality identify packets p Z₀
there. This handles the only case where the low ring test fails.

For tip and merge, Atom.fields is a disjunction with no atom
index. To obtain the specific residue without an inversion
assumption, rewrite by Atom.first and reproduce the tag subgoal
of tipFields or mergeFields. In the former unfold Root.packet
and in the latter upper, header and second. Reduce the low
16 bits as there, then reduce modulo 4096. Use Atom.row for
the exact leaf. Header.member's second projection gives the row
at the draw, where the low byte is four. Hence atom_read only
needs the port image and draw_response is unchanged. The
column with .ring 1 0 7 0 1 0 and the all-one replacement
does refute the universal focused atom_read: Ring.unique
would force the first operand to be zero.

## Return and order

Use the imports and opens of SignLogOwnerOrdered2752 with Back
and lost in scope. For return_of_order one may reuse the shape
of Ordered.run. In the cons case after step, name the pad and
slot equalities ep and es. Obtain the transported win by
unfolding Wins and rewriting ep. Use Ready.execute and then
winning on the same Done, with ep.trans_lt small and size
transported by es. In the one arm even selected_iff is optional:
split done.exit. Back.2 gives 4,0,0 for stop,last,veto and
Resume.src gives 0x2000 for resume, each incompatible with one.
The select arm already has Back l t 1. In the other arm use
the continuation of step on this exact Done and Resume. The
induction argument is the remaining list, not the pad or the
number of instructions. Prefix.trans composes the two prefixes
and the returned tail. No reserve for packing or Typed is used.

ReaderOwnerIssue2752.ownerOfOrders passes run the full order.
Its internal failed_take argument has already handled the
shorter priced prefix. Bound the full length by length_take
and the initial slots by FreshCounters. The empty order cannot
satisfy Wins. Keep both raw children when checking ovfFromRaw
since rootFromRaw cuts them using stopStep. A bound on the
filtered counts after that cut would not suffice for the stated
overflow implication. At the physical handoff retain all seven
Ready fields, in particular the link word at 0x100000 and
OfferZero.Table. Positive size of the outstanding list implies
nonzero count via the slot inequality. Neither the focused port
argument nor the order induction constructs the physical
prefixes, resumes, no-veto proof or the root enumeration.
