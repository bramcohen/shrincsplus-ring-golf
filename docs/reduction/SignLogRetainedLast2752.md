# The selected HT3 endpoint

    theorem Retained.last (r : Retained x d w z s i) (launch : Launch x d w) :
        r.nodes 4 (repeats (profileIndex r.a) 4) = x.along.setWidth 128

The four profiles have repeats at group 4 equal to topCount. Adding
the leaf step gives HT3.top by top_count and positivity. Write u for
the HT3 row. For u below 312 the endpoint index is (u+512)/256,
hence 2 below 256 and 3 otherwise. For 312 through 411 the endpoint
index is (u+100)/128, always 3.

The scan carry has a saved copy from x.tree. The attachment keeps this
copy through the state d. For index 2 its source is the address in x17
of x.tree and for index 3 it is the address in x18. Apply both saved
word equations and erase the source PC change. The resulting 128 bits
are the corresponding component of chosenPair x.tree truncated to 128
since TopTokens.child zero-extends that concatenation to 129 bits.
The boot return identifies that exact pair with x.roots. Thus both
branches give the stated along component, independently of any leaf or
parent creation argument.
