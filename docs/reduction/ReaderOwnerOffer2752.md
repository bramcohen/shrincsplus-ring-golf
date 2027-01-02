# Recover the actual offer tree

W21.180 at f5fb98c94 transcribes the end of the first comparison
in AuditReaderTicket2752 at bbab84d69. Write D x for
OwnerPath.top (PathWire.owner (PathWire.profile x.p)).

~~~lean
theorem Live.PairedHit.ownerTrees (hit : Live.PairedHit x a b i j) :
    InTree (D x) i ∧ TreeEq (D x) i j
theorem ReturnedOffer.ownerTrees (out : ReturnedOffer x v i) :
    TreeEq (D x) v i ∧ InTree (D x) i ∧
      ∃ j, ModelRun x j ∧ TreeEq (D x) i j
~~~

Use the height equality of the hit and routeHeight_eq, routeFacts
to obtain h.count = 2^(D x+1). Apply inside and after on the
left and across on the right with the PeerView built from the same
hit. Copy the bounds to i and compose the reversed left equality
with the right. For out use out.pairedHit and Reached.exactReturn
to specialize this to i. On the original receipt unpack the selected
callback as in ReturnedOffer.queryEq and apply before with the
bounds on i. No equality between the two initial states is needed.
