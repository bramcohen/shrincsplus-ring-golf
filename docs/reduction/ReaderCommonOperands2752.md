# Binding the 41 quotient fields at shared operands

In the signed case use one profile k and two signatures w and v.
Assume that the two paths recover the same opposite *word* at each
slot. Allow different current nodes. Require Sibling.Good on both
sides at those nodes. For each leaf assume two successful screens
with equal opposite words from combined. At the top take two
in-range candidates with the same 128-bit word. These are the
operands identified by common visits. Then all path, leaf and top
fields are equal. No quotient equality is an input.

## Path

Put m = pathMod k i, q = the field and u = the current value.
For the masked branch, the table gives m times the field range
at most 2^128. Thus m*q + u%m is below 2^128. Dividing by positive
m recovers q. In the split branch let b = m*(q/131) + u%2^120%m.
Good implies b < 2^120. Hence b + (q%131)*2^120 is below
131*2^120, in particular below 2^128. Its low part divided by m
is q/131, and its high part q%131. Thus pathQuotient applied to
the recovered word's toNat gives q by div_add_mod. Do this on both
sides and rewrite by word equality. This also covers the owner and
the order-only handoffs, using the split guard for the latter.

## Tip and top

From screen_some and Draw.readback the carry is below newCT.
The combined value is below LayerCheck.radix and hence below 2^128
by LayerCheck.room. The word's toNat divided by newCT gives the
stored leaf field. At the top divide the word's toNat successively
by 2^19, 5 and 75723. The low residue, key digit and token disappear
in order by their strict bounds, leaving field 139. Use word equality
at each of these five positions.

Combining these equalities with the signed literal equations gives
Fields. Those literals are the salt, guard, the first 46 and remaining
85 marks, last tip, four leaf nonces and ring nonce. This argument
is independent of whether the same path or digest was used to
compute each current child.
