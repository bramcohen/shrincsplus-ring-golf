# From live endpoints to offered alternatives (6.2.2.13)

Write j=c.2.2 and b=j/4. Suppose the flag list is nonempty on
blocks below eleven. For each H i ≠ 0 at i < 6, assume

* i+1 ≤ 2 if c.1 is true, otherwise i+1 ≤ 6,
* j+i+1 < 44,
* every flag in a.flags ((j+i+1)/4) has a forced operation at
  position (j+i+1)%4.

Then for every flag fi in (matrixBlock c a b).flags, the changes
returned by alternatives (inputs k q c a) b fi satisfy Offered H.

First treat any requested day t in the active window j<t≤j+w.
At block t/4, position t%4, the formula for emit inserts t−j
and additionally t−j+6 when the forced operation is present.
The flag's flatMap contains this position, and the map constructing
the matrix preserves these keys. If the day is in the current
block, apply this to fi. Otherwise each block from b+1 to t/4
is nonfirst and has a flag, so offerBack gives the key at the
next state. Thus offers gives it in either case. Apply with forced
day j+i+1 and free days j+r+1 for r≤i. The triple check restricts
both the endpoint and its entire prefix. Code zero is always
offered. The forced-operation premise is needed only at the live
endpoint, not on its prefix.
