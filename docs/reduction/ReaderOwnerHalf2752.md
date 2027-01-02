# Identify each actual half address and its outgoing links

W21.183 at 8cf1b9a51 follows NonceOwnerMenu2752 on actual addresses.
For u : Bool use side u : Fin 2 with value 1 for true and 0 for
false. For a : r.AtOffer x v i, o : Owner p with o.val = x.rowIndex
and tip the OwnerCodec.tip at v show

~~~lean
Row.half.child tip (tip.getReg .x17) u = r.pointer o (side u)
Row.quarter.child tip (r.pointer o (side u)) b =
  Row.quarter.child r.after (r.pointer o (side u)) b
~~~

Such o exists by snapshotSize, routeHeight_eq, routeFacts and
owner_bound since height is top+1. For the first equality use
observedList with the chosen bit at index zero and a.safe to get
Entry at the chosen address. Use TopSeek.word_eq_getWord32 at
16 and 20 and alignment from Entry. Reassociate the second address
as p+(4+16). The two TopSeek.word terms reduce to the projections
of Lower.children. The tip changes x17 only, so a.tree.tip
identifies those projections with ownerHalf at r.after.
For the second equality rewrite the pointer with pointerLive
from a.real and use (a.cache _).links. The side b is unrestricted.
