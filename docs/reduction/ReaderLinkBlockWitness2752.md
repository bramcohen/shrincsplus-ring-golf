# A block witness for lower_order

Let R be a Records value, p a place, l a layer, t a triple,
c the carry and (r,b) a successful paid record. Define Stores R
p l t r to assert that for any first atom F(f,n) occupying k with
r k = some x, its slot (layerNumber l, upperDigits p, f,n)
equals some k.val.val and R.W k.val.val = x.

For either HT2 or HT1 the corresponding tag, success and matching
hypotheses imply Stores for a record whose first field is
paidLeafFirst and whose W extends the member table. Apply stored_top
or stored_suffix. The tree digits reduce by definition. The
extension is evaluated only at the domain element k.val.

A verifier packet P whose first query occupies a cell of this
record with answer v satisfies R.slot P = some P.query and
v = R.W P.query. Apply decode_first, substitute the four obtained
coordinates, and use Stores at the cell itself. For a repeat
query P.repeatQuery a occupying the record, decode_repeat supplies
the same four coordinates together with a predecessor cell k,
its answer x, and step k.val.val x = some (P.repeatQuery a).
Apply Stores there to obtain the second signed alternative of
lower_order. In particular the predecessor need not be P.query.

At a selected leaf i, a PaidTerminalNode witness on the matching
record gives the corresponding paidLeafNode projection by
nodeAt_of_terminal after rewriting the tag. In the suffix case
invert the tree coordinate by the same quotient and remainder
calculation as stored_suffix. The terminal and the occupied first
query need not be the same nonce.

This factors the issue of physical origin from the packet algebra.
The remaining physical premise is to supply these matching cells
and tags from the release on the relevant row.
