# Transfer the actual cache to the physical snapshot

W21.182 at f645e9dff uses the physical witnesses of NonceOwnerMenu2752
and NonceOwnerBank2752. Refine snapshotOfReturned by keeping its
CallbackAt and OwnerView at the original return i. Reached.exactReturn
identifies the left endpoint with i before packing the snapshot.
Keep the actual Reached x a i i separately for its prefix.
Using the height equation and routeFacts as in ownerTrees obtain
InTree (D x) R.after and TreeEq (D x) R.after i. Hence

~~~lean
TreeEq (D x) v R.after ∧ InTree (D x) v ∧
  ∀ z : Slot R.height, Unchanged v R.after z
~~~

Compose through i using out.ownerTrees and copy the entry bounds.
For each z apply Keep.offer on its singleton to both Done frames
(the actual one is obtained by unpacking out). Compose the body
equalities at i on every offset below 64. At offset 48 apply
quarter_word32 for either side to get equality of Row.quarter.child
and at false to get equality of getWord32 at +48. Unchanged.mark
already supplies the three words at +24.
