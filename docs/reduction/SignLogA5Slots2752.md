# Store the physical path prefix before owner search

The label used to form the next target is the sibling at depth zero.
The packed path uses siblings at strictly positive depths. For instance,
in an otherwise unconstrained pair of sibling records put zero at depth
zero and the high word 2^64-1 at depth one. The target bound holds
and the second value exceeds 131*2^120. Thus the local label premise alone is insufficient.
Keep sourceBounds unchanged. Attach a separate bound to the selected
product and its handedStep on the same pairs, for every q below
PathWire.count, on the value of PathWire.lowerNode p l pairs s q.
The selected heap producer must establish these bounds from its labels.
Raise TopBounds.sibling to bound every source index from 2 through 823.
The existing sourceAt proof already gives Original.label for every one.
At launch save the positive-depth bounds for topNode via sibling_bounds,
top_count and the same saved.low and saved.high equalities.

In PathWire define

    StoredPrefix k n s :=
      ∀ j < n, ∃ x : Fin (2^104 * Verifier.pathRadix (Wire.pathMod k (slot j))),
        words s (addr (slot j)) = (low x.val,high x.val)

Span transports this by keeps. At top exit take n = topCount k.
For each j combine top_strip with encoded_field and use Wire.pathField
at the bounded input sibling. For a Stage p l s t let n = start k l,
m = count k l and k = profile p. Given StoredPrefix k n s and bounded
siblings at stage.first, conclude StoredPrefix k (n+m) t. Transport
through stage.body, split j at n, use lower_keeps with room below n,
and otherwise write j = n+q and combine lower_strip with encoded_field.
Transport through stage.reveal. The three ends are definitionally
the following starts, ending at ownerStart k. Apply this at the three
actual stages in history, obtaining Stored k at the ring.

For SavedSlots read number at 0x1900 and index at 4368 by Ring.fields.
For the index apply owner_words at the legacy decoder on the same
Paying state with reply word zero from LogCap.call. Rewrite both
decoder endpoints by Stores.attached_eq and attached_eq' as in
paid_inputs_guard. Use owner_cursor on Ring.cursor and Ring.extra on
all path pad addresses with Launch.pads. Move SavedSlots through
SearchStart.storage on the span, SearchStart.ready.saved on profile
and cursor, and ready.fields on the index. HeadTrail, Inputs and
the three mark bounds transfer on that same seek via the head and
span parts of InputStorage. Use earlier_of_bounds on the guard and
44 ring sibling fields there. After an OwnerInputs frame the same
data, together with the three opening bounds and the bank choices,
give HeadTrail.sources on the physical offer. SavedSlots.typed applies
at the selected Done. On the model side Prepared.typed uses its own
bank and the matching guard and ring fields.
