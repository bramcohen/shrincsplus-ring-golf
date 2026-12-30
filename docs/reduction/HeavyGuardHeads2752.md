# Guard destinations at offsets nine and ten

Use the lifted intervals of InteriorBandDirectSet and the orientation
of [DeepMiddle §2](DeepMiddle.md). The following arguments supply the
two extra direct columns of [RetainedContact §6](RetainedContact2752.md).

At nine the target coordinate t is in [256,511] and the destination
is congruent to t+j for j in {±512,±513,±1024}. For 0≤i≤7 and
1≤x≤2^i the lifted interval [(2x−1)2^(7−i),(2x+1)2^(7−i))
is contained in [1,384). Subtracting t leaves [−510,127], disjoint
from the six offsets modulo 2049. Age eight gives no positive-lag
edge and its same-date coordinates 1024+x for 1≤x≤255 give
differences [514,1023]. The only direct hits are therefore far
endpoints. Minimality allows one. At i≤1 its raw cost is at most
15. At i=0,…,5 cross-multiply raw times base times 15 against 403
times divisor. The maximum is attained at i=2.

At ten no destination constraint is needed. Double a lifted witness
z for destination r. Both endpoints double, so 2z is a witness at
eleven for 2r, with lag still admissible for every age. Now apply
InteriorBandEleven.at_most_two and one_old. Each discounted price
at ten is at most 7 plus 8 if age ≥2, by direct cross multiplication
on the sixteen donors. This gives 22. For a triple each price is
at most 3 plus 4 if age one. Two distinct age-one donors cannot
both hit by InteriorBandTripleCaps.no_pair at eleven. This gives 10.

At the same offset ten, fix an interior age i=3,…,8. The intervals
of positive interior coordinates are disjoint and contained in
[0,512), hence at most one lifts to the specified residue. Its
numerator 2^(i+2)−1 is at most 31/15 times 2^(i+1)−1 since 2^(i+1)≥16.
After extracting the 26 factor the added allowance above 13 is
22+26·31/15−13 ≤63, and that above 7 on triples is 10−7=3.
