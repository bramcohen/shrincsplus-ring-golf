# Usable witnesses for the installed record

Use S.readout and wholeRead. For each complete setup frame choose one
usable point (w,i,j) with that frame if any, and use its paidAt record.
Use a dummy record on an empty fibre. This choice depends only on the
frame. It need not recover the original paid member. In particular we
do not require usability to be constant on the fibre.

Two points with equal frames have equal public keys. Their basis
secret keys are equal, and their masked tables are equal. For each
point all_key identifies the actual key with evaluation on the masked
table. Thus the actual public keys coincide. At any usable point,
paid_draw_key on the chosen witness gives the equality of the public
key with pkRootOf of the witness pair and witness final word.

Define L at a usable point by the disjunction below, using wholeRead
on the real session. Let L be false on unusable points.

* A single full-word hit against a prescription of the point's own
  paidAt, if that prescription at this query is constant across all
  usable points of the frame.
* A double inversion for the point's own selected leaf node, if that
  node at these indices is constant across all usable points of the
  frame.
* A triple inversion matching the actual public key at this point.

The witness has the requested prescription or node by the local
constancy test. For the triple substitute the public key equality.
These give the three disjuncts of the witness Records.Exception.
Consequently whole_population bounds L with the original coefficient.
There is no constancy premise on either key pair or intermediate key
word for the triple. In particular a matching triple of exterior
first reads off L is in strictly increasing order.

No claim here covers reads in the setup footprint. The first two
tests are local to the particular prescription or node. Agreement
of public keys alone does not imply those tests.
