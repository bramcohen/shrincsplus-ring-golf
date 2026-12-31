# The arrival coordinate (6.2.2.11)

Fix a target path and a physical arrival at s. For a ≤ s ≤ a+9
write its target prefix at s as 2^(s−a) X + p modulo 2049,
X the target site at a and 0 ≤ p < 2^(s−a). The arriving
label's site is the same expression plus 1024 and the target
bit b at s. Thus its alternate coordinate v = p+b lies in
[0,2^(s−a)]. Taking a = s−9 gives ordinaryInterval and hence
ExtraAt for any arrival in the block. This includes s < 9.

If the earlier alternate request at s has coordinate in
[0,2^(s−a)] about this same origin, and the arrival is at a
later u ≤ a+9, its coordinate at u is in [0,512]. The
earlier bound is at most 2^(9−(u−s)), giving Framed with
left false, origin X and index s−a.

A direct request at t has alternate coordinate 1−b about
the target at t. An outer request at t+1 has coordinate
2*(1−b) about that same origin, by the sibling and otherPar
formulas. Both fit. At t the arrival coordinate is b, distinct
from 1−b. At t+1 it is b+c where c is the next target bit.
For b=0 this is at most one while the outer coordinate is two.
For b=1 this is at least one while the outer coordinate is zero.
All differences are strictly smaller than 2049. Therefore
afterExclusion for these two roles needs no frame or tie
assumption when t belongs to the indicated block.
