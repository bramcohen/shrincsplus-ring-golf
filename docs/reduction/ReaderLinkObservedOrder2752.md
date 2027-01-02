# Leaf order on the two issued rows

Use exactly the hypotheses of issued_order through node. The
two final implications first and second follow from signer_called
and require no extra information about the signer messages.

For layer 2 the tree number is the final coordinate d of x.p.
Its bound d < 412 gives treeAddr 2 d = some (.top d).
For layer 1 the tree number is c + 512*d with c < 512.
This is below 512*412. Remainder and quotient by 512 recover
c and d, so treeAddr returns some (.suffix (c,d)).

By leaf_input and leaf_repeat the kind of either packet has
this same tree address. Since htOfKind succeeds, kindRow uses
it directly. The first and repeat low twelve bits are 256 and
2304 respectively, so neither first word is 3. Apply signer_called
to both queries with the issued payment's hash and key equations.
Substitution in issued_order gives a paid slot with the actual
first answer or two exterior reads in strictly increasing order.
The equality of the proposed node to the recorded node is still
a separate premise.
