# From an occupied paid atom to the stored slot

For a top row d : Fin 412 use place (0,0,0,d), layer ht2.
For a suffix row s : Tail use place (0,0,s), layer ht1.
In each case fix a tag (row,t,c) and a successful paid hit
(r,b) for that place and layer, matching the member table on
its block. Step.chosenRecord_of_success makes the chosen record
exactly (t,r,b) by the definition of paidBase and paidLayer.

Let f : Fin 1024, n : Fin 8. Suppose r has a present entry at
a cell whose query is F(f,n), the first atom on the loaded t.
In firstAt the two bounds are automatic, and the same cell
witnesses the existence test. Hence the result is some F(f,n).

For ht2, upperDigits is d.val and selects the original top row.
For ht1, upperDigits is s.1.val + 512*s.2.val. This is below
512*412. Its remainder and quotient by 512 are s.1.val and
s.2.val by the Fin bounds, so suffixAt selects precisely s.
Thus paidLeafFirst at these coordinates stores this first query.

Consequently, on a verifier first or repeat query at an occupied
coordinate, decode_first or decode_repeat identifies the slot.
Matching gives the observed answer at the occupied first cell
by evaluation of extend on its domain. In the repeat case the
stored answer produces the verifier repeat by step. These are
statements about a specified matching block. They do not imply
that every signing trace belongs to such a block.
