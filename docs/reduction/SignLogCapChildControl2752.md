# Owner control through a completed child insertion

## Approach

At the insertion call the current frame is the child, so the control
predicate for the root cannot yet hold. Carry the fields of that
predicate other than the current frame in a separate assertion.
Only require equality on the memory used by those fields, the prepared
input, the refusal counter and the remaining offer count.

## Estimate

For 0 ≤ k ≤ 11 and 0 ≤ j ≤ 435 the largest table address
0x28200 + 8192 k + 8 j is 0x3ef98, below 0x40000.
The protected addresses form four regions.

* The words below 0x1928 include the position, four digits, carry,
  refusal counter, and low part of the prepared input.
* The interval [0x28200,0x40000) contains the table.
* The interval [0x70000,0x80000) contains the menus.
* The interval starting at 0xff6000 contains the loaded tables.

Also protect the two words at 0x100000 and 0x100010 for the saved
link and offer count. These regions concern the two stores at the end
of the child operation. An earlier child computation needs only the
listed fields and the narrower OwnerInputs predicate. In particular
it need not freeze temporary words throughout its execution.

## Proof

The insertion helper changes only the aligned word containing the
terminal slot, in [0x104000,0x800000). The child return changes only
the word containing END at the selected frame, either 0x101080 or
0x1010c0. Both addresses are outside every protected region. Raising
the parent changes no memory. Hence both counters, the position,
digits, carry, table and saved link are unchanged. The prepared
context transports by OwnerInputs. Neither the helper nor the final
register updates write x2, x3, x6, x7 or x26.

The same reasoning protects the root's LEFT and STEP/CUR words and
both children's PARENT words, which lie in the frame interval below
0x104000 but differ from either possible END word. The child's
PARENT field at offset 20 therefore still contains x6. The lifted
state has x4 equal to x6, which was the root address. With zero mode,
the preserved root fields give Pick at the original half-step.
These facts also restore Control in the lifted state.

START needs a narrower argument. Its low half shares a word with END.
At the high store the entire child frame survives. At the END store
use preservation of an aligned 32-bit read at a different address.
The offsets 0 and 4 are both aligned modulo four and distinct.
Thus the pre-insertion pointer START + 32 j is still the value of
itemPtr after lifting. Combined with the new tag and the two planted
directories this is enough to apply TwoBanks.arrival.

## Lean cost

Split the two-store memory transport, reconstruction of control, and
the low-half START argument. Compute the envelope of the table by
linear arithmetic using ptr_nat. Do not enumerate its 5232 cells.
Reduce frame arithmetic to two fixed addresses. Use the existing
aligned-word store lemma instead of expanding a 64-bit mask. Keep
j and the label symbolic and reuse the given child result.
